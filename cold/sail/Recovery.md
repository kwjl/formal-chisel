# Rocket retirement after a redirect or retry

[Recovery.lean](Recovery.lean) extends the [clocked pipeline proof](Reach.md)
to speculation in the integer projection. Run `make verify-sail` from
the checkout. [The view generator](../../tests/sail_recovery.py) derives
two more circuits from the linked mixed product's Rocket tile using the
same CIRCT translator as the pipeline.

| View | What it reads | Effect on the next state |
| --- | --- | --- |
| `memReplay` | WB redirect, MEM redirect, EX retry and current replay register | Drives the next cycle's MEM replay input. A redirect cancels the pending replay. |
| `resolve` | MEM PC and instruction, target controls and data, EX presence and PC, instruction buffer and fetch response | Computes the halfword target and MEM redirect. A present EX token takes priority over the fetch PC comparison. |

`drive` closes both paths and uses the translated operand network for
the ALU input to the next clock. `stateAgree`, `redirectWire` and `wiring`
relate these connections to the 29 simultaneous pipeline updates in
`Reach.tick`. Initial physical storage and old operand latch values remain
symbolic. The initial MEM replay bit is also arbitrary.

## Which instructions affect the register file

* `quiet` and `stutter` prove no physical register change on a cycle
  without retirement when other register writers are excluded.
* `squash` proves that a MEM or WB redirect at clock t kills decode and
  prevents both younger retirements at t+2 and t+3. Older retirements
  may proceed. `recovery` derives this redirect and the PC+4 halfword
  target when a valid, aligned, ordinary full-width instruction in MEM
  observes a valid EX token at an incorrect successor PC.
* `olderM` and `olderX` rule out loss of an older producer while a
  younger instruction survives. This argument uses the replay feedback.
  A retry can clear EX's transfer while decode still captures a younger
  instruction. The pending replay then prevents that younger instruction
  from reaching retirement.
* `operands` proves that, for a decode at t which retires at t+3, the
  source selection for any register equals the physical architectural
  read just before the WB edge at t+3. This includes simultaneous
  matches and x0. The proof reasons only about producers that survive.
  A discarded instruction may have computed arbitrary data.
* `refines` executes the generated Sail decoder and dispatcher once for
  each observed CSR retirement. After n+3 edges all 32 register reads
  agree with the Sail image for that prefix. `agree` compares two
  executions at equal retirement counts, even with different speculation,
  timing, latch inputs and response streams.

## Concrete wrong prediction

`Witness.redirect` and `Witness.two` start with the same symbolic
physical file. Two `ADDI x1, x1, 1` operations survive. The wrong-path
words are universally quantified and need not be valid instructions.

| Clock | Decode | Observation |
| --- | --- | --- |
| 0 | Producer at 0x80000000 | Accepted |
| 1 | Wrong-path word at 0x80001000 | Accepted into EX |
| 2 | Wrong-path word at 0x80001004 | The MEM comparator computes 0x80000004 and rejects both younger words |
| 3 | Consumer at 0x80000004 | Producer retires |
| 4, 5 | Bubbles | Neither wrong-path instruction retires |
| 6 | Bubble | Consumer retires |

The two retirements and the register equality after seven edges are
conclusions. No retirement mask or result value is supplied to this
witness.

## Conditions and limits

The initial pipeline must have no live instruction. `Reach.drain`
establishes this condition from three empty decode inputs. Start with
the register file after the drain. `isolated` excludes competing integer
memory responses and long-latency writes. `imageOK` requires the
surviving decode words to satisfy `Mixed.legal` and match the program
image and sequential PC. It imposes no condition on discarded words.
There is no assumption on the number or timing of stalls, nacks, replay
requests or redirects, and no eventual-progress guarantee.

The general result concerns the selected integer paths. Fetch correctness
and target delivery remain obligations. The witness explicitly supplies
the right word on the resumed fetch. Internal inputs such as the fault,
branch, retry and compressed-instruction controls remain cuts. The proof
does not establish full tile equivalence, memory or CSR side effects,
Sail trap semantics, or absence of speculative side channels.
