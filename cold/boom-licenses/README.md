# Large BOOM port attribution

The native 64-hart design adapts the Berkeley Out-of-Order Machine v4, Rocket Chip and Berkeley HardFloat. The reference generator uses Diplomacy, CDE and Chisel. The [source lock](../sources.lock) records the exact revisions and archive checksums. The [dependency lock](../maven.lock) pins the reference Chisel library and Scala compiler plugin.

The port specializes the upstream hardware to the Large BOOM v4 tile configuration. It expresses the resulting module definitions, types and wiring in this project's native language and uses a separate 64-instance cluster wrapper. The [migration tool](../port/Extract.scala) obtains module and operation records from the upstream generator during a one-time Scala elaboration. The resulting port contains modifications to the upstream design representation. The original projects retain their respective notices.

| Upstream component and revision | Included license texts and notices |
| --- | --- |
| [Berkeley BOOM v4 at cf8e6d7](https://github.com/riscv-boom/riscv-boom/tree/cf8e6d7ac36bd252ccc2a41767588634228da73b) | [LICENSE](LICENSE), [LICENSE.SiFive](LICENSE.SiFive), [source file notices](BOOM-notices.txt). Some modules also refer to Rocket Chip's [LICENSE.Berkeley](LICENSE.Berkeley). |
| [Rocket Chip at 8f1e33b](https://github.com/chipsalliance/rocket-chip/tree/8f1e33b253e3bce741861c0a2e3ba8b7ff85b292) | [LICENSE.Berkeley](LICENSE.Berkeley), [LICENSE.SiFive](LICENSE.SiFive), [LICENSE.jtag](LICENSE.jtag). The [plusarg reader](https://github.com/chipsalliance/rocket-chip/blob/8f1e33b253e3bce741861c0a2e3ba8b7ff85b292/src/main/resources/vsrc/plusarg_reader.v) references LICENSE.SiFive. |
| [Berkeley HardFloat at 4225367](https://github.com/ucb-bar/berkeley-hardfloat/tree/4225367ed282aadd70f4cbd131f6959f4d00c502) | [Project license](HardFloat.LICENSE) and [source file notices](HardFloat-notices.txt), including separate Regents and SiFive notices. |
| [Diplomacy at 6590276](https://github.com/chipsalliance/diplomacy/tree/6590276fa4dac315ae7c7c01371b954c5687a473) | [The upstream build](https://github.com/chipsalliance/diplomacy/blob/6590276fa4dac315ae7c7c01371b954c5687a473/build.sc#L73) specifies Apache-2.0. The source headers reference [LICENSE.SiFive](LICENSE.SiFive). |
| [CDE at 2bcaeae](https://github.com/chipsalliance/cde/tree/2bcaeae2b9914bd25497ce3c6fa62dc5ca80e09f) | [Apache-2.0](LICENSE.SiFive). The configuration source carries the notice “Copyright 2016-2019 SiFive, Inc.” |
| [Chisel 6.7.0](https://github.com/chipsalliance/chisel/tree/v6.7.0) | [Chisel license](Chisel.LICENSE) |

The BOOM and Rocket Chip copies of LICENSE.SiFive and CDE's LICENSE are byte-identical in the pinned archives. This directory includes one copy. The grouped BOOM and HardFloat notices retain the source-specific copyright years and identify the files to which the headers apply.
