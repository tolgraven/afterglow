#include <assert.h>
#include <poll.h>
#include <pthread.h>
#include <time.h>
#include <CoreMIDI/CoreMIDI.h>

static OSStatus test_property(MIDIObjectRef object, CFStringRef property, SInt32 *value);
static int test_lock(pthread_mutex_t *mutex);

#define MIDIObjectGetIntegerProperty test_property
#define pthread_mutex_lock test_lock
#define main bridge_main
#include "main.c"
#undef main
#undef pthread_mutex_lock
#undef MIDIObjectGetIntegerProperty

static const MIDIEntityRef test_entity = 0x7ffffff0;
static const MIDIDeviceRef test_device = 0x7ffffff1;
static _Atomic MIDIObjectRef offline_parent;
static _Atomic bool watch_lease_lock;
static pthread_mutex_t stage_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t stage_changed = PTHREAD_COND_INITIALIZER;
static bool waiting_for_lease_lock;
static unsigned failures;

static OSStatus test_property(MIDIObjectRef object, CFStringRef property, SInt32 *value) {
    if ((object == test_entity || object == test_device) && CFEqual(property, kMIDIPropertyOffline)) {
        *value = object == atomic_load(&offline_parent);
        return noErr;
    }
    return MIDIObjectGetIntegerProperty(object, property, value);
}

static int test_lock(pthread_mutex_t *mutex) {
    if (mutex == &lease_mutex && atomic_load(&watch_lease_lock)) {
        assert(!pthread_mutex_lock(&stage_mutex));
        waiting_for_lease_lock = true;
        assert(!pthread_cond_signal(&stage_changed));
        assert(!pthread_mutex_unlock(&stage_mutex));
    }
    return pthread_mutex_lock(mutex);
}

static void expect(bool pass, const char *description) {
    if (pass) return;
    fprintf(stderr, "FAIL: %s\n", description);
    ++failures;
}

static MIDIEndpointRef source(CFStringRef name) {
    MIDIEndpointRef endpoint;
    assert(MIDISourceCreateWithProtocol(client, name, kMIDIProtocol_1_0, &endpoint) == noErr);
    return endpoint;
}

static SInt32 unique_id(MIDIEndpointRef endpoint) {
    SInt32 uid;
    assert(endpoint_uid(endpoint, &uid));
    return uid;
}

static void subscribe(unsigned long lease, MIDIEndpointRef endpoint) {
    char id[16];
    snprintf(id, sizeof id, "%u", (uint32_t)unique_id(endpoint));
    assert(open_lease(lease, id, "0") == NULL);
}

static void close_subscriptions(void) {
    for (size_t i = 0; i < MAX_LEASES; ++i) retire(&leases[i]);
}

static void new_pipe(void) {
    assert(!pipe(pipefd));
    assert(fcntl(pipefd[1], F_SETFL, O_NONBLOCK) != -1);
}

static void force_overflow(const MIDINotification *lost) {
    new_pipe();
    const struct Event inert = {.kind = OBJECT_REMOVED};
    ssize_t written;
    do { written = write(pipefd[1], &inert, sizeof inert); } while (written == sizeof inert);
    assert(written < 0 && (errno == EAGAIN || errno == EWOULDBLOCK));
    assert(!atomic_load(&topology_pending));
    queue_topology_change(lost);
    assert(atomic_load(&topology_pending));
    pthread_t writer;
    assert(!pthread_create(&writer, NULL, write_events, NULL));
    assert(!close(pipefd[1]));
    assert(!pthread_join(writer, NULL));
    assert(!close(pipefd[0]));
    assert(!atomic_load(&topology_pending));
    assert(atomic_load(&drops) == 0);
}

static bool delivers_note(MIDIEndpointRef endpoint, unsigned long lease) {
    UInt32 message = 0x20903c64;
    MIDIEventList list;
    MIDIEventPacket *start = MIDIEventListInit(&list, kMIDIProtocol_1_0);
    assert(MIDIEventListAdd(&list, sizeof list, start, 0, 1, &message));
    assert(MIDIReceivedEventList(endpoint, &list) == noErr);
    struct pollfd read_end = {.fd = pipefd[0], .events = POLLIN};
    struct Event event;
    return poll(&read_end, 1, 1000) == 1 && read_event(&event) && event.kind == MIDI_BYTES &&
           event.lease == lease && event.count == 3 && memcmp(event.data, "\x90\x3c\x64", 3) == 0;
}

static void changed_uid_and_removed_source(void) {
    MIDIEndpointRef renamed = source(CFSTR("Afterglow topology test: renamed"));
    MIDIEndpointRef marker = source(CFSTR("Afterglow topology test: independent"));
    MIDIEndpointRef removed = source(CFSTR("Afterglow topology test: removed"));
    subscribe(1, renamed);
    subscribe(2, marker);
    subscribe(3, removed);
    SInt32 old_uid = unique_id(renamed);
    SInt32 new_uid = (SInt32)((uint32_t)old_uid ^ 0x40000000u);
    if (!new_uid) new_uid = 1;
    assert(MIDIObjectSetIntegerProperty(renamed, kMIDIPropertyUniqueID, new_uid) == noErr);
    assert(unique_id(renamed) == new_uid);
    assert(MIDIEndpointDispose(removed) == noErr);
    MIDIObjectAddRemoveNotification lost = {.messageID = kMIDIMsgObjectRemoved, .messageSize = sizeof lost,
                                            .child = removed, .childType = kMIDIObjectType_Source};
    force_overflow((const MIDINotification *)&lost);
    expect(!find_lease(3), "lost removal still retires the disposed source");
    new_pipe();
    expect(find_lease(1) && delivers_note(renamed, 1), "UID change preserves the attached source and its notes");
    expect(find_lease(2) && delivers_note(marker, 2), "unrelated subscriber still receives notes");
    close_subscriptions();
    assert(!close(pipefd[1]));
    assert(!close(pipefd[0]));
    assert(MIDIEndpointDispose(renamed) == noErr);
    assert(MIDIEndpointDispose(marker) == noErr);
}

static void lost_parent_offline_notification(MIDIObjectRef parent) {
    MIDIEndpointRef child = source(CFSTR("Afterglow topology test: online child"));
    MIDIEndpointRef marker = source(CFSTR("Afterglow topology test: independent"));
    subscribe(4, child);
    subscribe(5, marker);
    find_lease(4)->source.entity = test_entity;
    find_lease(4)->source.device = test_device;
    atomic_store(&offline_parent, parent);
    MIDIObjectPropertyChangeNotification lost = {.messageID = kMIDIMsgPropertyChanged, .messageSize = sizeof lost,
                                                  .object = parent, .propertyName = kMIDIPropertyOffline};
    force_overflow((const MIDINotification *)&lost);
    assert(select_endpoint((uint32_t)unique_id(child), true) == child);
    expect(!find_lease(4), "offline parent retires the lease of an enumerated child");
    new_pipe();
    expect(find_lease(5) && delivers_note(marker, 5), "independent lease survives a lost parent notification");
    close_subscriptions();
    assert(!close(pipefd[1]));
    assert(!close(pipefd[0]));
    assert(MIDIEndpointDispose(child) == noErr);
    assert(MIDIEndpointDispose(marker) == noErr);
    atomic_store(&offline_parent, 0);
}

static void *process_notification(void *event) {
    retire_missing_endpoints(event, false);
    return NULL;
}

static void offline_event_races_reopen(void) {
    MIDIEndpointRef child = source(CFSTR("Afterglow topology test: reconnected child"));
    subscribe(6, child);
    find_lease(6)->source.device = test_device;
    struct Event offline = {.kind = OFFLINE_CHANGED, .object = test_device};
    atomic_store(&offline_parent, test_device);
    atomic_store(&watch_lease_lock, true);
    assert(!pthread_mutex_lock(&lease_mutex));
    pthread_t reader;
    assert(!pthread_create(&reader, NULL, process_notification, &offline));
    assert(!pthread_mutex_lock(&stage_mutex));
    struct timespec deadline;
    assert(!clock_gettime(CLOCK_REALTIME, &deadline));
    deadline.tv_sec += 5;
    while (!waiting_for_lease_lock)
        assert(!pthread_cond_timedwait(&stage_changed, &stage_mutex, &deadline));
    assert(!pthread_mutex_unlock(&stage_mutex));
    retire(find_lease(6));
    atomic_store(&offline_parent, 0);
    subscribe(7, child);
    find_lease(7)->source.device = test_device;
    assert(!pthread_mutex_unlock(&lease_mutex));
    assert(!pthread_join(reader, NULL));
    atomic_store(&watch_lease_lock, false);
    new_pipe();
    expect(find_lease(7) && delivers_note(child, 7), "a delayed offline notification preserves the reopened input");
    close_subscriptions();
    assert(!close(pipefd[1]));
    assert(!close(pipefd[0]));
    assert(MIDIEndpointDispose(child) == noErr);
}

int main(void) {
    assert(MIDIClientCreateWithBlock(CFSTR("Afterglow CoreMIDI topology test"), &client, NULL) == noErr);
    changed_uid_and_removed_source();
    lost_parent_offline_notification(test_device);
    lost_parent_offline_notification(test_entity);
    offline_event_races_reopen();
    assert(MIDIClientDispose(client) == noErr);
    if (failures) fprintf(stderr, "%u topology checks failed\n", failures);
    else puts("CoreMIDI topology checks passed");
    return failures ? 1 : 0;
}
