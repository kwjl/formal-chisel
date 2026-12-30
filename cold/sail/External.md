# From accepted AXI transfers to the BOOM refill value

Run `make verify-sail`. The proofs use the mixed product's translated
`NativeMemory`, platform, manager and response scheduler definitions.
The module [ExternalRead](ExternalRead.lean) proves
`SailBridge.External.slave`, the successful read contract used by
[BoomRefillBus](BoomRefillBus.lean). The replacement premise `Wired`
connects the R pins to an executable memory model. It supplies no
predicted read data, pairing of responses, issue time or service bound.

## Two views of memory

The manager's serialized reference image updates when the system accepts
a sector write. The physical memory in [External](External.lean)
starts with the same arbitrary image. It updates a sector when the AXI
controller accepts its B acknowledgement. No later reference image
feeds this physical memory. At each sector, `balanced` proves that
either the images agree, or applying the single outstanding masked
update to physical memory produces the serialized image. The
`noninterference` theorem on the translated manager excludes conflicting
commands while the slot is live, including on its release edge.

[ExternalWrite](ExternalWrite.lean) justifies using the controller's
held sector, mask and payload to implement the update. `busWrite`
recovers the earlier accepted AW and both W transfers for each accepted
B from their live ID epoch. AW and W can arrive in either order. The
actual write-ring head identifies the W owner across stalls. `written`
expresses every physical sector change as a masked merge of the two
observed W payloads and strobes at the observed AW address. The AW ID
agrees with the B ID. No data or address equality is assumed.

## Reads and observation

Each AR handshake snapshots the addressed physical sector into the
selected one of eight response slots. An arbitrary schedule can choose
any ID each cycle or idle. The R engine returns a low 64-bit beat
followed by a high beat with RLAST, advancing only when accepted.
`readEpoch` tracks both the actual controller and the engine through
arbitrary interleavings. At ID release the controller's done bit rules
out an incomplete pair. Their concatenation equals the serialized
sector at allocation, even if address acceptance ran late. The
`install` theorem uses that result to derive the Sail byte and
last-writer properties of [the BOOM refill](BoomRefill.md).

This is a closed, fault-free RAM model. Every recognized B commits
regardless of response status. Integrations that drop failed writes
need a different model. The proof allows arbitrary external stalls,
does not assert progress and does not verify a separately implemented
RAM, a second writer outside the fabric or an MMIO device. The original
request routing, manager coupling, D-to-MSHR association and private
residency obligations remain. These results address command serialization
at the manager. The relation to architectural retirement order across
arbitrary harts remains open.
