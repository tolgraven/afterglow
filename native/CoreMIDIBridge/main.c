#include <CoreFoundation/CoreFoundation.h>
#include <CoreMIDI/CoreMIDI.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <mach/mig_errors.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define MAX_LEASES 32
#define MAX_MESSAGE 4096
#define PACKET_CHUNK 256
#define MAX_NAME 1024
#define MAX_COMMAND (2 * MAX_MESSAGE + 128)

struct Lease {
    unsigned long id;
    MIDIEndpointRef source, destination;
    MIDIPortRef input, output;
};

struct Event {
    unsigned long lease;
    size_t count;
    Byte data[PACKET_CHUNK];
};

static MIDIClientRef client;
static struct Lease leases[MAX_LEASES];
static int pipefd[2];
static _Atomic unsigned drops;

static void print_hex(const Byte *bytes, size_t count) {
    for (size_t i = 0; i < count; ++i) printf("%02x", bytes[i]);
}

static void respond(unsigned long id, const char *status, const char *value) {
    flockfile(stdout);
    printf("%lu %s%s%s\n", id, status, value ? " " : "", value ? value : "");
    fflush(stdout);
    funlockfile(stdout);
}

static bool read_event(struct Event *event) {
    size_t offset = 0;
    while (offset < sizeof *event) {
        ssize_t count = read(pipefd[0], (char *)event + offset, sizeof *event - offset);
        if (count < 0 && errno == EINTR) continue;
        if (count <= 0) return false;
        offset += (size_t)count;
    }
    return true;
}

static void *write_events(void *unused) {
    (void)unused;
    struct Event event;
    unsigned announced = 0;
    while (read_event(&event)) {
        flockfile(stdout);
        unsigned dropped = atomic_load_explicit(&drops, memory_order_relaxed);
        if (dropped != announced) { printf("loss %u\n", dropped); announced = dropped; }
        printf("event %lu ", event.lease);
        print_hex(event.data, event.count);
        putchar('\n');
        fflush(stdout);
        funlockfile(stdout);
    }
    return NULL;
}

static bool endpoint_uid(MIDIEndpointRef endpoint, SInt32 *uid) {
    SInt32 offline = 0;
    if (!endpoint) return false;
    MIDIObjectGetIntegerProperty(endpoint, kMIDIPropertyOffline, &offline);
    return !offline && MIDIObjectGetIntegerProperty(endpoint, kMIDIPropertyUniqueID, uid) == noErr && *uid != 0;
}

static const char *ensure_client(void) {
    if (client) return NULL;
    OSStatus status = MIDIClientCreateWithBlock(CFSTR("Afterglow CoreMIDI Bridge"), &client, NULL);
    if (status == noErr) return NULL;
    return status == MIG_BAD_ARGUMENTS ? "client-registration-rejected" : "client-failed";
}

static void list_endpoints(unsigned long id, bool source, ItemCount count, size_t base) {
    for (ItemCount i = 0; i < count; ++i) {
        MIDIEndpointRef endpoint = source ? MIDIGetSource(i) : MIDIGetDestination(i);
        SInt32 uid;
        CFStringRef label = NULL;
        if (!endpoint_uid(endpoint, &uid) ||
            MIDIObjectGetStringProperty(endpoint, kMIDIPropertyDisplayName, &label) != noErr || !label) continue;
        char name[MAX_NAME];
        bool named = CFStringGetCString(label, name, sizeof name, kCFStringEncodingUTF8) && name[0];
        CFRelease(label);
        if (!named) continue;
        printf("%lu port %zu %s %u ", id, base + i, source ? "input" : "output", (uint32_t)uid);
        print_hex((const Byte *)name, strlen(name));
        putchar('\n');
    }
}

static void list_ports(unsigned long id) {
    const char *failure = ensure_client();
    if (failure) {
        respond(id, "error", failure);
        return;
    }
    ItemCount sources = MIDIGetNumberOfSources(), destinations = MIDIGetNumberOfDestinations();
    flockfile(stdout);
    list_endpoints(id, true, sources, 0);
    list_endpoints(id, false, destinations, sources);
    printf("%lu ok\n", id);
    fflush(stdout);
    funlockfile(stdout);
}

static bool number(const char *text, unsigned long *value) {
    if (!text || text[0] < '0' || text[0] > '9') return false;
    char *end;
    errno = 0;
    *value = strtoul(text, &end, 10);
    return errno == 0 && *end == '\0';
}

static MIDIEndpointRef select_endpoint(unsigned long value, bool source) {
    if (!value || value > UINT32_MAX) return 0;
    MIDIObjectRef endpoint = 0;
    MIDIObjectType type;
    SInt32 uid;
    if (MIDIObjectFindByUniqueID((SInt32)(uint32_t)value, &endpoint, &type) != noErr) return 0;
    if (source ? (type != kMIDIObjectType_Source && type != kMIDIObjectType_ExternalSource) :
                 (type != kMIDIObjectType_Destination && type != kMIDIObjectType_ExternalDestination)) return 0;
    return endpoint_uid(endpoint, &uid) && (uint32_t)uid == value ? endpoint : 0;
}

static int digit(char value) {
    if (value >= '0' && value <= '9') return value - '0';
    if (value >= 'a' && value <= 'f') return value - 'a' + 10;
    return -1;
}

static size_t read_hex(const char *text, Byte *bytes, size_t limit) {
    size_t length = text ? strlen(text) : 0;
    if (!length || length % 2 || length / 2 > limit) return 0;
    for (size_t i = 0; i < length / 2; ++i) {
        int a = digit(text[2 * i]), b = digit(text[2 * i + 1]);
        if (a < 0 || b < 0) return 0;
        bytes[i] = (Byte)((a << 4) + b);
    }
    return length / 2;
}

static struct Lease *find_lease(unsigned long id) {
    for (size_t i = 0; i < MAX_LEASES; ++i) if (leases[i].id == id) return &leases[i];
    return NULL;
}

static void retire(struct Lease *lease) {
    if (lease->input) {
        MIDIPortDisconnectSource(lease->input, lease->source);
        MIDIPortDispose(lease->input);
    }
    if (lease->output) MIDIPortDispose(lease->output);
    *lease = (struct Lease){0};
}

static void queue_packet(unsigned long id, const MIDIPacket *packet) {
    for (size_t offset = 0; offset < packet->length;) {
        size_t remaining = packet->length - offset;
        size_t count = remaining > PACKET_CHUNK ? PACKET_CHUNK : remaining;
        struct Event event = {.lease = id, .count = count};
        const Byte *data = (const Byte *)packet + offsetof(MIDIPacket, data);
        memcpy(event.data, data + offset, count);
        if (write(pipefd[1], &event, sizeof event) != sizeof event) {
            atomic_fetch_add_explicit(&drops, 1, memory_order_relaxed);
            return;
        }
        offset += count;
    }
}

// The device profiles consume MIDI 1.0 bytes and SysEx. Keep the compatibility
// callback here at the OS boundary instead of converting device traffic to UMP.
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
static const char *open_lease(unsigned long id, const char *input, const char *output) {
    unsigned long in, out;
    if (!number(input, &in) || !number(output, &out) || !(in || out)) return "invalid-selection";
    const char *failure = ensure_client();
    if (failure) return failure;
    MIDIEndpointRef source = in ? select_endpoint(in, true) : 0;
    MIDIEndpointRef destination = out ? select_endpoint(out, false) : 0;
    if ((in && !source) || (out && !destination)) return "endpoint-changed";
    struct Lease *lease = find_lease(0);
    if (!lease) return "too-many-leases";
    *lease = (struct Lease){.id = id, .source = source, .destination = destination};
    OSStatus status = noErr;
    if (destination) status = MIDIOutputPortCreate(client, CFSTR("Afterglow MIDI output"), &lease->output);
    if (status == noErr && source) {
        status = MIDIInputPortCreateWithBlock(client, CFSTR("Afterglow MIDI input"), &lease->input,
            ^(const MIDIPacketList *list, void *unused) {
                (void)unused;
                const MIDIPacket *packet = &list->packet[0];
                for (UInt32 i = 0; i < list->numPackets; ++i, packet = MIDIPacketNext(packet)) queue_packet(id, packet);
            });
        if (status == noErr) status = MIDIPortConnectSource(lease->input, source, NULL);
    }
    if (status == noErr) return NULL;
    retire(lease);
    return "port-open-failed";
}

static const char *send_message(struct Lease *lease, const char *encoded) {
    if (!lease->output) return "no-output";
    Byte bytes[MAX_MESSAGE];
    size_t size = read_hex(encoded, bytes, sizeof bytes);
    if (!size || bytes[0] < 0x80) return "invalid-message";
    _Alignas(MIDIPacketList) Byte space[sizeof(MIDIPacketList) + MAX_MESSAGE];
    MIDIPacketList *list = (MIDIPacketList *)space;
    MIDIPacket *first = MIDIPacketListInit(list);
    if (!MIDIPacketListAdd(list, sizeof space, first, 0, size, bytes)) return "invalid-message";
    return MIDISend(lease->output, lease->destination, list) == noErr ? NULL : "send-failed";
}
#pragma clang diagnostic pop

static bool handle(char *line) {
    char *cursor = NULL;
    const char *request = strtok_r(line, " \r\n", &cursor);
    const char *operation = strtok_r(NULL, " \r\n", &cursor);
    unsigned long id;
    if (!number(request, &id) || !id || !operation) return false;
    if (!strcmp(operation, "hello")) {
        // Register during startup so ordinary commands only wait for the requested work.
        const char *failure = ensure_client();
        respond(id, failure ? "error" : "ok", failure ? failure : "1");
    }
    else if (!strcmp(operation, "list")) list_ports(id);
    else if (!strcmp(operation, "stats")) {
        char message[48];
        size_t active = 0;
        for (size_t i = 0; i < MAX_LEASES; ++i) if (leases[i].id) ++active;
        snprintf(message, sizeof message, "%zu %u", active, atomic_load_explicit(&drops, memory_order_relaxed));
        respond(id, "ok", message);
    } else if (!strcmp(operation, "open")) {
        const char *input = strtok_r(NULL, " \r\n", &cursor);
        const char *output = strtok_r(NULL, " \r\n", &cursor);
        const char *failure = open_lease(id, input, output);
        respond(id, failure ? "error" : "ok", failure);
    } else {
        unsigned long lease_id;
        struct Lease *lease = number(strtok_r(NULL, " \r\n", &cursor), &lease_id) && lease_id ? find_lease(lease_id) : NULL;
        if (!lease) respond(id, "error", "closed-lease");
        else if (!strcmp(operation, "close")) {
            retire(lease);
            respond(id, "ok", NULL);
        } else if (!strcmp(operation, "send")) {
            const char *failure = send_message(lease, strtok_r(NULL, " \r\n", &cursor));
            respond(id, failure ? "error" : "ok", failure);
        } else respond(id, "error", "unknown-operation");
    }
    return true;
}

int main(void) {
    signal(SIGPIPE, SIG_IGN);
    if (!atomic_is_lock_free(&drops) || pipe(pipefd) || sizeof(struct Event) > PIPE_BUF ||
        fcntl(pipefd[1], F_SETFL, O_NONBLOCK) == -1) return 2;
    pthread_t writer;
    if (pthread_create(&writer, NULL, write_events, NULL)) return 3;
    char line[MAX_COMMAND];
    int result = 0;
    while (fgets(line, sizeof line, stdin)) {
        if (!strchr(line, '\n') || !handle(line)) { result = 4; break; }
    }
    for (size_t i = 0; i < MAX_LEASES; ++i) retire(&leases[i]);
    if (client) MIDIClientDispose(client);
    close(pipefd[1]);
    pthread_join(writer, NULL);
    close(pipefd[0]);
    return result;
}
