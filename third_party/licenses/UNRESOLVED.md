# Missing license references

These are source notices, not grants. Do not redistribute affected material
until its terms are confirmed. Public GitHub visibility, a parent project's
license and a similarly named file in another repository are insufficient
evidence of the terms of an entire independent repository.

## Shuttle cb9313d03637ca52d0ccf27ac8e986a0d454befb

[Source](https://github.com/ucb-bar/shuttle/tree/cb9313d03637ca52d0ccf27ac8e986a0d454befb/src/main/scala/dmem)
DCache.scala, Bundles.scala and TLB.scala each begin with

    // See LICENSE.Berkeley for license details.

The pinned archive lacks this file. The [path history](https://github.com/ucb-bar/shuttle/commits/HEAD/LICENSE.Berkeley)
also returned no commits. Rocket Chip's Berkeley text is retained for Rocket
Chip. Confirm the applicable revision and coverage of the other Shuttle files
with the rights holders, including both two- and three-lane ports.

## CVA6 wrapper 187ed3cd126c68659f446c963599525c2bf58420

[Source](https://github.com/ucb-bar/cva6-wrapper/tree/187ed3cd126c68659f446c963599525c2bf58420/src/main/scala/cva6)
ConfigMixins.scala contains

    // Copyright (c) 2015 - 2018, The Regents of the University of California (Regents).
    // All Rights Reserved. See LICENSE and LICENSE.SiFive for license details.

CVA6Tile.scala and CVA6CoreBlackbox.scala contain

    // Copyright (c) 2019 - 2019, The Regents of the University of California (Regents).
    // All Rights Reserved. See LICENSE and LICENSE.SiFive for license details.

Neither file appears in the archive or in default-branch path history for
[LICENSE](https://github.com/ucb-bar/cva6-wrapper/commits/HEAD/LICENSE) or
[LICENSE.SiFive](https://github.com/ucb-bar/cva6-wrapper/commits/HEAD/LICENSE.SiFive).
The [initial import](https://github.com/ucb-bar/cva6-wrapper/commit/02dd8608)
also lacks these texts. Confirm which texts apply to which files and whether
the wrapper's other sources are covered independently of the CVA6 CPU.

## Closing a finding

Obtain upstream license files or written confirmation covering the pinned
revision, modifications and distribution. Record the evidence here, add the
verified texts and hashes to index.tsv and update the packaging checks.
Rebuild affected products. A later license change needs a scope check.
