"""Run the native loss regression on POSIX with only Apple's endpoint API stubbed."""
from pathlib import Path
import tempfile, subprocess, sys
source = Path(sys.argv[1]).read_text()
test = Path(sys.argv[2]).read_text()
def part(start,end):
    return source[source.index(start):source.index(end)]
preamble = """
#define _POSIX_C_SOURCE 200809L
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdatomic.h>
#include <stddef.h>
#include <fcntl.h>
typedef uint8_t Byte;
typedef uint32_t MIDIObjectRef;
typedef struct { uint16_t length; Byte data[256]; } MIDIPacket;
"""
stub = """static void retire_missing_endpoints(const struct Event *event, bool sweep) {
    (void)event;
    (void)sweep;
    abort();
}
"""
portable = (part('#define PACKET_CHUNK', '#define MAX_NAME')
    + part('enum EventKind', 'static MIDIClientRef client;')
    + part('static int pipefd', 'static void retire_missing_endpoints')
    + stub
    + part('static void print_hex', 'static void respond')
    + part('static bool read_event', 'static bool endpoint_uid')
    + part('static void queue_packet', '// The device profiles'))
with tempfile.TemporaryDirectory() as d:
    code=Path(d)/'replay.c'; exe=Path(d)/'replay'
    code.write_text(preamble+test.replace('#include <CoreMIDI/CoreMIDI.h>','').replace('#include "main.c"',portable))
    subprocess.run(['cc','-std=c17','-Wall','-Wextra','-Werror','-O2','-pthread',str(code),'-o',str(exe)],check=True)
    sys.exit(subprocess.run([str(exe),*sys.argv[3:]], timeout=8).returncode)
