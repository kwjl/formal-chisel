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

# The fixed 64-tile source benchmark never depends on the snapshot targets.
.PHONY: direct-tools native-tools cold-tools scala-tools cold check-cold verify-direct boot-cold bench-cold bench-cold-source verify-native verify-scala check-jvm-free
direct-tools: .tools/cold/direct

.tools/cold/direct: cold/direct/main.cpp cold/direct/ir.h cold/direct/pipeline.h cold/direct/build.sh cold/sdk.sh
	cold/sdk.sh
	cold/direct/build.sh

native-tools: .tools/cold/chisel

.tools/cold/chisel: cold/native/main.cpp cold/native/program.h cold/native/pla.h cold/native/scala.cpp cold/native/scala.h cold/native/build.sh
	cold/native/build.sh

cold-tools: compiler direct-tools native-tools

scala-tools:
	python3 cold/prepare.py

cold: cold-tools
	$(FC) cold

check-cold: cold
	python3 tests/boom.py --cores 64 --sv build/cold64/BoomCluster.sv

check-jvm-free: compiler direct-tools
	python3 tests/jvm_free.py

verify-native: cold-tools
	mkdir -p build/native
	$(CXX) -std=c++20 -O2 -Wall -Wextra -Werror -I cold/native tests/scala.cpp cold/native/scala.cpp -o build/native/test-scala
	build/native/test-scala
	python3 tests/source.py

verify-scala: cold-tools scala-tools
	$(FC) cold --frontend jvm --ir firrtl --profile icarus --out build/scala-sim
	$(FC) cold --profile icarus --out build/cold-sim
	python3 tests/native.py --oracle build/scala-sim/BoomCluster.sv --native build/cold-sim/BoomCluster.sv $(if $(filter 1,$(PROVE)),--prove)

verify-direct: cold-tools scala-tools
	python3 tests/direct.py

bench-cold: cold-tools scala-tools
	python3 cold/bench.py

bench-cold-source: cold-tools
	python3 cold/bench.py --from-source --runs 1 --json build/cold/source.json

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
define run_boot
	$(IVERILOG) -g2012 -s boot -DRANDOMIZE_REG_INIT -DRANDOMIZE_MEM_INIT "-DRANDOM=32'h0" -o $(1)/boot $(1)/BoomCluster.sv tests/boot.sv
	$(VVP) $(1)/boot +id=0
	$(VVP) $(1)/boot +id=63
	$(VVP) $(1)/boot +id=1023
endef

.PHONY: boot-boom
boot-boom: compiler build/inputs/LargeBoomTile.fir
	$(FC) boom --cores $(CORES) --icarus --out build/boom-sim
	$(call run_boot,build/boom-sim)

boot-cold: cold-tools
	$(FC) cold --profile icarus --out build/cold-sim
	$(call run_boot,build/cold-sim)
