FC := target/release/fc
CORES ?= 64
ROB ?= 256
ISSUE ?= 8
LEAN ?= $(if $(wildcard .tools/lean/bin/lean),.tools/lean/bin/lean,lean)

.PHONY: all bootstrap compiler verify large boom check-boom harness example bench bench-boom

all: compiler
	$(FC) build

bootstrap:
	./scripts/bootstrap.sh

compiler:
	cargo build --release --locked

verify: compiler
	cargo test --locked -- --include-ignored
	$(FC) build --cores 2 --rob 16 --issue 2 --verify
	python3 tests/sim.py
	$(FC) build --cores 1 --rob 4 --issue 1 --out build/small --verify
	python3 tests/sim.py --cores 1 --issue 1 --sv build/small/Cluster.sv
	$(FC) build --cores 2 --rob 32 --issue 8 --out build/wide --verify
	python3 tests/sim.py --cores 2 --issue 8 --sv build/wide/Cluster.sv

large: compiler
	$(FC) build --cores $(CORES) --rob $(ROB) --issue $(ISSUE) --out build/large --verify

# This optional target downloads a pinned public benchmark on first use.
build/inputs/LargeBoomTile.fir build/inputs/LargeBoomV4Config.fir: scripts/prepare_boom.py
	python3 scripts/prepare_boom.py

boom: compiler build/inputs/LargeBoomTile.fir
	$(FC) boom --cores $(CORES) --verify

check-boom: boom
	python3 tests/boom.py --cores $(CORES)

harness: compiler build/inputs/LargeBoomV4Config.fir
	$(FC) lower build/inputs/LargeBoomV4Config.fir --chipyard

example: compiler
	cargo run --locked --release --example counter
	$(LEAN) -DwarningAsError=true build/example/Counter.lean
	$(FC) lower build/example/Counter.fir --out build/example/rtl

bench: compiler
	python3 scripts/bench.py native --cores $(CORES) --issue $(ISSUE) --rob $(ROB) --json build/timings/native.json

bench-boom: compiler build/inputs/LargeBoomTile.fir
	python3 scripts/bench.py boom --cores $(CORES) --json build/timings/boom.json
	python3 scripts/bench.py harness --json build/timings/harness.json

IVERILOG ?= iverilog
VVP ?= vvp
.PHONY: boot-boom
boot-boom: compiler build/inputs/LargeBoomTile.fir
	$(FC) boom --cores $(CORES) --icarus --out build/boom-sim
	$(IVERILOG) -g2012 -s boot -DRANDOMIZE_REG_INIT -DRANDOMIZE_MEM_INIT "-DRANDOM=32'h0" -o build/boom-sim/boot build/boom-sim/BoomCluster.sv tests/boot.sv
	$(VVP) build/boom-sim/boot +id=0
	$(VVP) build/boom-sim/boot +id=63
	$(VVP) build/boom-sim/boot +id=1023
