# Checking atomic instructions across BOOM and Rocket tiles

`make verify-rvfi` runs the [32-word image](../../examples/rvfi/atom.hex)
on four pairs of generated tiles. `make verify-sail` also checks the Lean
proofs. The [regression](../../tests/rvfi_regression.py) reuses the same
`ChipyardSystem` archive and the unmodified simulation modules used by
the single-hart runs. Each pair negotiates its own fabric with eight
transaction slots. The two mixed cases use the linker's Rocket module
namespace to avoid collisions with BOOM.

| Directory under `build/rvfi/regression` | Hart 0 | Hart 1 | Retirements | Memory instructions | Clocks after reset |
| --- | --- | --- | ---: | ---: | ---: |
| `boom` | Large BOOM v4 | Large BOOM v4 | 146 | 63 | 701 |
| `rocket` | Big Rocket | Big Rocket | 54 | 17 | 350 |
| `mixed` | Large BOOM v4 | Big Rocket | 136 | 58 | 609 |
| `reverse` | Big Rocket | Large BOOM v4 | 74 | 27 | 482 |

In total the four simulations record 410 retirements with 165 memory
instructions and 4,284 private cache clock samples. Poll counts differ
between the implementations. These are additional to the single-hart
programs and the two-BOOM dirty-store test.

## Program and fabric

Both harts boot through the same reset trampoline, read `mhartid` and
branch into different sections of the image. Two 64-byte lines start at
zero. Register x5 points to the tested word at `0x80002000` and x6 to a
flag at `0x80002040`. Atomic instructions use x12 for their result and
x11 for a supplied operand. Both `aq` and `rl` are clear.

1. Hart 0 adds 1 with AMOADD.D and gets 0. LR.D reads 1. SC.D stores 5
   and returns 0. After a fence, a second LR.D reads 5.
2. Hart 0 stores 1 to the flag and waits for 2. Hart 1 polls until it
   reads 1, executes a fence, and adds 2 to the tested word using
   AMOADD.D. It gets 5. It fences before storing 2 to the flag.
3. Once hart 0 reads the flag value 2, it tries SC.D with operand 9.
   This time the instruction returns 1. After a fence, LD reads 7.

The [testbench](../../tests/atomic_handoff.sv) stalls the memory port and
returns the tagged response one cycle after acceptance. It observes
all four 128-bit dirty C beats of each line transfer and separately
checks the accepted memory writes, including producer, line, mask,
sector order and payload as applicable. Across one run the four dirty
bursts publish flag 1, primary 5, flag 2 and primary 7. This bench checks
the command RAM path. It does not simulate an external AXI device.

## Connecting observations to instructions

The [retirement tap](../rvfi/pair.svh) writes `atom0.rvfi` and
`atom1.rvfi` through the first terminal JAL on each hart. Each row
contains decimal clock, rank, PC, instruction, destination, result,
memory result flag, memory operand flag, address, size code and
operand. LR and LD carry only a result. SD carries only an operand.
AMO and SC have both flags, including a failed SC. A failed SC's
operand records an attempted write. The [order proof](AtomOrder.lean)
excludes this attempt from actual writes.

[BOOM](../rvfi/boom.svh) checks the live LDQ entry for LR and the
live STQ entry for AMO and SC, plus physical destination writeback
at retirement. [Rocket](../rvfi/rocket.svh) checks the WB retirement
and actual integer register write and samples the S1 operand one
cycle before WB. The [Lean program checker](AtomTrace.lean) reads
both retirement streams, matches the instructions to the image, and
checks the register operands and addresses. The shared memory order
can differ from retirement time.

## Private reservations

The [reservation tap](../rvfi/reservation.svh) writes `atom0.pins` and
`atom1.pins` on every rising edge after reset, including idle and
stalled clocks. Both logs continue until both harts have stopped.
Each row gives clock, seven-bit count, 34-bit reserved line, 40-bit
request address, eight single-bit signals and the observed SC failure
bit. The [CIRCT binding](../../tests/sail_atom_counter.py) lists the
same inputs in order. It extracts the counter and address register
drivers and the SC failure comparator from each generated DCache in
the mixed product. The simulation export names BOOM's acceptance wire
`_GEN_13`. The proof export names it `_GEN_6`. This mapping between
exports is part of the observer contract.

[AtomCounter](AtomCounter.lean) proves these properties of the
translated functions.

* Reset clears the count. Suppressing BOOM's undefined idle tag
  comparison is irrelevant to the full transition and SC decision.
* In both controllers SC fails if the count is below four or the line
  does not match. A live reservation that survives a clock retains its
  line and decrements its count. Acquiring a new live reservation needs
  an accepted LR, loads count 79 and selects the addressed line. The
  Rocket proof checks joint validity of the hit, miss and request cuts.
* On any accepted history, induction from the initial state recovers
  the counter and line at every prefix. `duration` and `success` recover
  an earlier LR on the same line for every successful SC decision,
  with at most 75 intervening clocks and no consuming access.
* For these runs the checker matches LR and SC decisions in order with
  the retirement stream. The observed decision-to-retirement interval
  is three clocks for BOOM and zero for Rocket. It checks both the
  successful SC and the failed SC against the actual result register.
  The simulated reset initializes the otherwise unspecified line bits
  to zero. The reset theorem constrains the count alone.

[The global witness](AtomOrder.md) combines the two retirement streams.
[AtomAgreement](AtomAgreement.lean) connects the reservation at each
SC in that order to the cache's live line, countdown and failure pin.

The second LR loses its reservation on access to the flag line.
BOOM clears the count at that access. Rocket leaves a count of three,
which already fails its validity test. The later competing AMO also
precludes successful SC in the [architectural history](AtomPair.lean).
This workload does not isolate a probe as the cause of the hardware
counter change.

The proofs use the selected controller cuts, native decision procedures,
simulation and the stated observation mapping. They do not establish
that every whole-core execution supplies those pins or that every
possible reservation, store and probe schedule meets the architectural
rules. In particular this finite test establishes no LR/SC progress
guarantee.
