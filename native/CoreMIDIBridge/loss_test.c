#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#include <CoreMIDI/CoreMIDI.h>

static ssize_t staged_read(int fd, void *buffer, size_t size);
static ssize_t staged_write(int fd, const void *buffer, size_t size);

#define read staged_read
#define write staged_write
#define main bridge_main
#include "main.c"
#undef main
#undef write
#undef read

static pthread_mutex_t gate = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t changed = PTHREAD_COND_INITIALIZER;
static size_t queued, consumed;
static bool stage_overflow, full, drained, wake_processed;

static ssize_t staged_write(int fd, const void *buffer, size_t size) {
    ssize_t count = write(fd, buffer, size);
    if (count < 0 && errno == EAGAIN && stage_overflow && !full) {
        assert(!pthread_mutex_lock(&gate));
        full = true;
        assert(!pthread_cond_broadcast(&changed));
        while (!drained) assert(!pthread_cond_wait(&changed, &gate));
        assert(!pthread_mutex_unlock(&gate));
        errno = EAGAIN;
    }
    return count;
}

static ssize_t staged_read(int fd, void *buffer, size_t size) {
    assert(!pthread_mutex_lock(&gate));
    if (consumed >= queued) {
        drained = true;
        wake_processed = consumed > queued;
        assert(!pthread_cond_broadcast(&changed));
    }
    assert(!pthread_mutex_unlock(&gate));
    ssize_t count = read(fd, buffer, size);
    if (count > 0) consumed += (size_t)count;
    return count;
}

static void *send_final_packet(void *unused) {
    (void)unused;
    MIDIPacket release = {.length = 3, .data = {0x80, 60, 0}};
    queue_packet(2, &release);
    return NULL;
}

int main(int argc, char **argv) {
    bool burst = argc == 2 && !strcmp(argv[1], "--burst");
    assert(argc == 1 || burst);
    assert(!pipe(pipefd));
    assert(fcntl(pipefd[1], F_SETFL, O_NONBLOCK) != -1);
    struct Event sample = {.lease = 1, .count = 1, .data = {0xf8}};
    while (write(pipefd[1], &sample, sizeof sample) == sizeof sample) queued += sizeof sample;
    assert(queued && errno == EAGAIN);

    FILE *protocol = tmpfile();
    assert(protocol && dup2(fileno(protocol), STDOUT_FILENO) >= 0);
    if (burst) {
        send_final_packet(NULL);
        send_final_packet(NULL);
        assert(atomic_load(&drops) == 2);
    }
    stage_overflow = true;
    pthread_t sender, writer;
    assert(!pthread_create(&sender, NULL, send_final_packet, NULL));
    assert(!pthread_mutex_lock(&gate));
    while (!full) assert(!pthread_cond_wait(&changed, &gate));
    assert(!pthread_create(&writer, NULL, write_events, NULL));
    assert(!pthread_mutex_unlock(&gate));
    assert(!pthread_join(sender, NULL));

    // The writer must announce loss while the input is still open and idle.
    struct timespec deadline;
    assert(!clock_gettime(CLOCK_REALTIME, &deadline));
    deadline.tv_sec += 2;
    assert(!pthread_mutex_lock(&gate));
    while (!wake_processed) {
        int result = pthread_cond_timedwait(&changed, &gate, &deadline);
        if (result == ETIMEDOUT) break;
        assert(!result);
    }
    assert(!pthread_mutex_unlock(&gate));
    char line[80];
    rewind(protocol);
    size_t events = 0, losses = 0;
    unsigned last_loss = 0;
    while (fgets(line, sizeof line, protocol)) {
        if (!strcmp(line, "event 1 f8\n")) ++events;
        else if (!strcmp(line, "loss 1\n") || !strcmp(line, "loss 2\n") || !strcmp(line, "loss 3\n")) {
            unsigned reported = (unsigned)(line[5] - '0');
            assert(reported > last_loss);
            last_loss = reported;
            ++losses;
        } else {
            fprintf(stderr, "Unexpected protocol line: %s", line);
            return 1;
        }
    }
    assert(!close(pipefd[1]));
    assert(!pthread_join(writer, NULL));
    assert(!close(pipefd[0]));
    assert(!fclose(protocol));
    fprintf(stderr, "%zu queued events. Last reported loss count before EOF: %u (actual %u).\n",
            events, last_loss, atomic_load(&drops));
    unsigned expected = burst ? 3 : 1;
    return !(events == queued / sizeof sample && losses == (burst ? 2u : 1u) &&
             last_loss == expected && atomic_load(&drops) == expected);
}
