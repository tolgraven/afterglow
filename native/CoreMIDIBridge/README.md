# CoreMIDI bridge

Build the MIDI 1.0 helper with the macOS SDK. The helper is an ordinary child
process with no dependency beyond CoreMIDI and Core Foundation.

```sh
native/CoreMIDIBridge/build
```

The producer boundary is `afterglow.control.devices.core-midi/provider`. Create
a provider with the executable path, list it through `:list-ports!`, and pass a
transport built by `:transport` to the normal device session. `:input-port-id`
and `:output-port-id` select exact entries from the inventory. An old index and
matching name resolves only when the name identifies one port in that direction.
Either side can be omitted for a one-way session or clock subscription. After a
clock connection opens, the synchronization manager saves the resolved port IDs.
Restoring that configuration resolves the same port after a display name change.

Keep one provider for the lifetime of the host and close it with `:close!`.
The helper registers its CoreMIDI client at startup, with a separate bounded
wait from regular commands. If macOS rejects the registration request with
`MIG_BAD_ARGUMENTS`, the provider tries once with a fresh child before any
controller lease has opened. Inventory acquires no controller lease.
A child failure or loss reported by the native helper invalidates that child's
leases. A later explicit list or open can start a fresh child. Retire affected
host sessions before reconnecting them. A lease belongs to the child that
created it, even when a later child opens the same port.

Each lease has its own bounded receive queue. If an input consumer falls behind
and fills its queue, the provider closes that lease and reports
`:midi/input-overloaded` through its connection status. The active sync run
notifies status readers when its own input retires. The other leases and the
helper keep running. Explicitly reopen the affected input to resume.

The helper keeps the CoreMIDI run loop active while a separate thread reads
commands. Removal and offline notifications retire leases bound to the affected
endpoint, entity, or device. The native helper reports the retired lease ID,
and the host publishes its loss as `:midi/endpoint-removed`. A source that
returns under the same stable ID is available for an explicit reopen.

The bridge accepts up to 32 simultaneous leases and complete messages up to
4,096 bytes. MIDI 1.0 system realtime bytes preserve their order within running
status or fragmented SysEx. Native callbacks enqueue data without blocking.
