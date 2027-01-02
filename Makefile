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
direct-tools: .tools/cold/direct .tools/cold/gatecuts

.tools/cold/gatecuts: cold/direct/gatecuts.cpp
	mkdir -p .tools/cold
	$(CXX) -std=c++20 -O3 $< -o $@.tmp
	mv $@.tmp $@

.tools/cold/direct: cold/direct/main.cpp cold/direct/check-sv.cpp cold/direct/circt-lean.cpp $(wildcard cold/direct/*.h) cold/direct/build.sh cold/sdk.sh
	cold/sdk.sh
	cold/direct/build.sh

native-tools: .tools/cold/chisel

.tools/cold/chisel: $(wildcard cold/native/*.cpp cold/native/*.h cold/meta/*.cpp cold/meta/*.h cold/meta/*.inc) cold/native/build.sh
	cold/native/build.sh

cold-tools: compiler direct-tools native-tools

.PHONY: upstream-sources hybrid-tools hybrid check-hybrid verify-meta bench-hybrid verify-config verify-datapath boot-hybrid verify-hybrid-scala
upstream-sources: .tools/upstream/.inputs

.tools/upstream/.inputs: cold/sources.lock cold/chisel-sources.lock cold/prepare.py
	python3 cold/prepare.py --native-sources

hybrid-tools: cold-tools upstream-sources

.PHONY: generators generator-products verify-generators boot-generators bench-generators bench-cold-matrix
generators: hybrid-tools
	$(FC) compile-generator --top RotatingXor --sources examples/RotatingXor.scala examples/Lane.scala --output build/generators/rotate.fcgen
	$(FC) compile-generator --top BoomRAS --sources .tools/upstream/boom/src/main/scala/v4/ifu/bpd/ras.scala --output build/generators/ras.fcgen
	$(FC) compile-generator --top ProductRegister --sources examples/ProductRegister.scala --output build/generators/device.fcgen
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --output build/generators/chipyard.fcgen
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --peripheral build/generators/device.fcgen --output build/generators/board.fcgen

generator-products: generators
	$(FC) elaborate build/generators/rotate.fcgen --spec examples/products/xor-small.yaml
	$(FC) elaborate build/generators/rotate.fcgen --spec examples/products/xor-wide.json
	$(FC) elaborate build/generators/ras.fcgen --spec examples/products/ras16.yaml
	$(FC) elaborate build/generators/ras.fcgen --spec examples/products/ras32.yaml
	$(FC) elaborate build/generators/chipyard.fcgen --spec examples/products/rocket.json
	$(FC) elaborate build/generators/chipyard.fcgen --spec examples/products/mixed.yaml
	$(FC) elaborate build/generators/chipyard.fcgen --spec examples/products/boom64.yaml
	$(FC) elaborate build/generators/board.fcgen --spec examples/products/peripheral.yaml

verify-generators: hybrid-tools
	python3 tests/library_ir.py
	python3 tests/generators.py

.PHONY: verify-native-hw verify-native-private verify-native-reset
verify-native-reset: hybrid-tools
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --output build/generators/boom64-reset.fcgen
	$(FC) elaborate build/generators/boom64-reset.fcgen --backend hw-only --spec examples/products/boom64-reset.yaml --out build/products/boom64-hw-reset

verify-native-private: hybrid-tools
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --output build/generators/boom64-full.fcgen
	$(FC) elaborate build/generators/boom64-full.fcgen --backend hw-only --spec examples/products/boom64.yaml --out build/products/boom64-hw-only
	python3 tests/native_buffer_proof.py build/products/boom64-hw-only

verify-native-hw: hybrid-tools
	python3 tests/test_hw_equiv.py
	python3 tests/test_state_layout.py
	python3 tests/test_closed_trace.py
	python3 tests/test_bounded_trace.py
	python3 tests/test_boom_trace.py
	python3 tests/test_boom_upstream.py
	python3 tests/test_reset_trace.py
	python3 tests/test_rob_trace.py
	python3 tests/test_boom_ops.py
	python3 tests/test_boom_whens.py
	python3 tests/test_instance_view.py
	python3 tests/native_hw.py --proofs build/native-hw
	python3 tests/native_boom_ram.py --proofs build/native-hw

.PHONY: verify-boom-reset-trace verify-boom-inference verify-boom-soc verify-boom-axioms
verify-boom-inference: hybrid-tools
	python3 tests/boom_memory_inference.py $(if $(YOSYS),--yosys "$(YOSYS)") --report build/chipyard/boom64-sram-inference.json

verify-boom-reset-trace: hybrid-tools
	python3 tests/test_boom_sram.py
	python3 tests/test_sram_commands.py
	python3 tests/test_boom_reset.py
	FC_LEAN_MODULES=1 FC_BOOM_AXIOMS=1 python3 tests/verify_boom_reset.py

.PHONY: check-boom-source
check-boom-source:
	python3 tests/original_boom.py
	python3 tests/test_boom_source.py

.PHONY: check-boom-images
check-boom-images:
	python3 tests/flat_graphs.py
	python3 tests/test_graph_files.py
	python3 tests/test_sv_module.py

verify-boom-soc: verify-native-reset verify-boom-reset-trace
	python3 tests/test_replay.py
	python3 tests/verify_boom_soc.py
	python3 tests/test_boom_source.py
	python3 tests/test_boom_soc.py
	python3 tests/test_fabric_certificate.py
	python3 tests/test_private_certificate.py
	python3 tests/test_circt_memory.py
	python3 tests/test_circt_packets.py
	python3 tests/test_private_rows.py
	python3 tests/test_private_deep.py
	python3 tests/test_graph_files.py
	python3 tests/test_sv_module.py

verify-boom-axioms: verify-boom-soc
	python3 tests/test_gate_proof.py
	python3 tests/test_boom_axioms.py
	python3 tests/boom_axioms.py --soc build/native-hw/soc --require-kernel \
	  --baseline benchmarks/boom64-soc-axioms.json --out build/native-hw/soc/BoomAxioms.json


.PHONY: verify-boom-power
verify-boom-power: hybrid-tools
	python3 tests/test_replay.py
	python3 tests/boom_power_boot.py

.PHONY: verify-core-skills
verify-core-skills: verify-generators
	python3 tests/core_skills.py

.PHONY: protocol-products verify-protocol-adapters boot-protocol-adapters
protocol-products: hybrid-tools
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --cpu-adapter ibex-tlc --cpu-adapter cva6 --cpu-adapter ibex --output build/generators/protocols.fcgen
	$(FC) elaborate build/generators/protocols.fcgen --spec examples/products/ibex-tlc.yaml
	$(FC) elaborate build/generators/protocols.fcgen --spec examples/products/cva6-axi.yaml
	$(FC) elaborate build/generators/protocols.fcgen --spec examples/products/cva6-smp.yaml
	$(FC) elaborate build/generators/protocols.fcgen --spec examples/products/tlc-axi.yaml
	$(FC) elaborate build/generators/protocols.fcgen --spec examples/products/protocols64.yaml

.PHONY: sail-tools verify-rvfi verify-sail
sail-tools:
	cold/sail/setup.sh

verify-rvfi: hybrid-tools sail-tools
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --output build/generators/rvfi.fcgen
	python3 tests/rvfi_regression.py --generator build/generators/rvfi.fcgen
	python3 tests/rvfi_contract.py

verify-sail: verify-rvfi
	python3 tests/test_sail_schedule.py
	$(FC) elaborate build/generators/rvfi.fcgen --spec examples/products/mixed.yaml
	python3 tests/sail_refinement.py

# All mutation suites use their own temporary workspaces and read the
# same freshly verified product. Use make -j to run independent checks.
PRIVATE_TESTS := wiring replay hazard refill data permission probe tag reply reply_manager load
PRIVATE_CHECKS := $(addprefix verify-private-,$(PRIVATE_TESTS))
.PHONY: verify-private-cache private-cache-product $(PRIVATE_CHECKS)
verify-private-cache: $(PRIVATE_CHECKS)

private-cache-product: hybrid-tools
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --output build/generators/chipyard.fcgen
	$(FC) elaborate build/generators/chipyard.fcgen --spec examples/products/boom64.yaml

$(PRIVATE_CHECKS): verify-private-%: private-cache-product
	python3 tests/$*_proof.py

.PHONY: verify-fabric-proofs
verify-fabric-proofs: direct-tools native-tools
	python3 tests/comb_lean.py
	python3 tests/test_fabric_verification.py
	python3 tests/test_product_checker.py
	python3 tests/test_bench_system.py
	python3 tests/test_bench_matrix.py
	python3 tests/test_build_usage.py
	python3 tests/atomic_proof.py
	python3 tests/axi_proof_rtl.py
	python3 tests/axi_live.py
	python3 tests/bridge_proof.py
	python3 tests/cache_proof.py
	python3 tests/scheduler_proof.py
	python3 tests/port_proof.py
	python3 tests/fabric_proof_rtl.py

verify-protocol-adapters: protocol-products verify-fabric-proofs
	python3 tests/axi4_tl.py
	python3 tests/memory_nb.py
	python3 tests/fabric_nb.py
	python3 tests/generator_protocols.py
	python3 tests/private_protocols.py

boot-protocol-adapters: protocol-products
	python3 tests/cva6_snoop.py
	python3 tests/smp_boot.py build/products/cva6_smp
	python3 tests/axi4_boot.py build/products/cva6_axi
	python3 tests/tlc_boot.py build/products/ibex_tlc
	python3 tests/tlc_boot.py build/products/tlc_axi

.PHONY: adapter-products verify-cpu-adapters boot-cpu-adapters
adapter-products: hybrid-tools
	$(FC) compile-generator --top ChipyardSystem --sources .tools/upstream --cpu-adapter ibex --output build/generators/adapters.fcgen
	$(FC) elaborate build/generators/adapters.fcgen --spec examples/products/ibex-pair.yaml
	$(FC) elaborate build/generators/adapters.fcgen --spec examples/products/ibex-rocket.yaml
	$(FC) elaborate build/generators/adapters.fcgen --spec examples/products/ibex-rocket-boom.yaml

verify-cpu-adapters: hybrid-tools build/meta/test-config build/meta/test-diplomacy
	build/meta/test-config .tools/upstream
	build/meta/test-diplomacy .tools/upstream
	python3 tests/word_tl.py
	python3 tests/adapter_devices.py
	python3 tests/generator_adapters.py

boot-cpu-adapters: adapter-products
	python3 tests/word_tl.py --boot
	python3 tests/adapter_boot.py build/products/ibex_rocket
	python3 tests/generator_adapters.py --boot-local

boot-generators: hybrid-tools
	python3 tests/generators.py --boot

.PHONY: bench-hw-synthesis bench-hw-full bench-hw-reset
bench-hw-reset: hybrid-tools
	FC_BACKEND=hw-only python3 cold/chipyard/bench_system.py --generator --deterministic-reset --runs 3 --out build/chipyard/bench-hw-reset.json

bench-hw-full: hybrid-tools
	FC_BACKEND=hw-only python3 cold/chipyard/bench_system.py --generator --runs 3 --out build/chipyard/bench-hw-full.json

bench-hw-synthesis: hybrid-tools
	FC_BACKEND=hw-synth python3 cold/chipyard/bench_system.py --generator --runs 3 --out build/chipyard/bench-hw-synthesis.json

bench-generators: hybrid-tools
	python3 cold/chipyard/bench_system.py --generator --runs 3 --out build/chipyard/bench-generators.json

bench-cold-matrix: hybrid-tools
	python3 cold/prepare.py --fetch-only
	FC_LEAN_JOBS="$${FC_LEAN_JOBS:-8}" LEAN_NUM_THREADS="$${LEAN_NUM_THREADS:-2}" \
	    uv run --script cold/chipyard/bench_matrix.py --rounds 4 --out build/chipyard/bench-matrix.json

hybrid: hybrid-tools
	$(FC) cold --frontend hybrid --out build/hybrid64

check-hybrid: hybrid
	python3 tests/boom.py --cores 64 --sv build/hybrid64/BoomCluster.sv

bench-hybrid: hybrid-tools
	python3 cold/bench.py --hybrid --from-source --match-backend --runs 3 --json build/cold/hybrid-source.json

.PHONY: rocket check-rocket verify-rocket-scala
rocket: hybrid-tools
	$(FC) cold --frontend hybrid --design examples/RocketBoundary.scala --out build/rocket64

check-rocket: rocket
	python3 tests/boom.py --tile rocket --cores 64 --sv build/rocket64/RocketCluster.sv

verify-rocket-scala: hybrid-tools scala-tools
	python3 tests/verify_rocket.py $(if $(filter 1,$(PROVE)),--prove)

verify-config: hybrid-tools scala-tools
	python3 tests/config_oracle.py

verify-datapath: hybrid-tools scala-tools
	python3 tests/datapath_oracle.py

METAFLAGS := -std=c++20 -O2 -Wall -Wextra -Werror -I cold/native -I cold/meta
build/meta/test-config: tests/config.cpp cold/meta/config.cpp cold/meta/config.h cold/meta/diplomacy.h cold/native/library_ir.h
	mkdir -p build/meta
	$(CXX) $(METAFLAGS) tests/config.cpp cold/meta/config.cpp -o $@

build/meta/test-diplomacy: tests/diplomacy.cpp cold/meta/diplomacy.cpp cold/meta/diplomacy.h
	mkdir -p build/meta
	$(CXX) $(METAFLAGS) tests/diplomacy.cpp cold/meta/diplomacy.cpp -o $@

build/meta/test-rocket: tests/rocket.cpp cold/native/scala.cpp cold/native/generic.cpp $(wildcard cold/native/*.h cold/meta/*.h)
	mkdir -p build/meta
	$(CXX) $(METAFLAGS) tests/rocket.cpp cold/native/generic.cpp cold/native/scala.cpp -o $@

build/meta/test-scala: tests/scala.cpp cold/native/scala.cpp cold/native/scala.h cold/native/library_ir.h
	mkdir -p build/meta
	$(CXX) -std=c++20 -O2 -Wall -Wextra -Werror -I cold/native tests/scala.cpp cold/native/scala.cpp -o $@

# Share compiled objects across generator unit tests.
META_HEADERS := $(wildcard cold/meta/*.h cold/meta/*.inc cold/native/*.h)
build/meta/%.o: cold/meta/%.cpp $(META_HEADERS)
	mkdir -p build/meta
	$(CXX) $(METAFLAGS) -c $< -o $@

build/meta/scala.o: cold/native/scala.cpp cold/native/scala.h cold/native/library_ir.h
	mkdir -p build/meta
	$(CXX) $(METAFLAGS) -c $< -o $@

build/meta/test-network: build/meta/network.o build/meta/buffer.o build/meta/queue.o build/meta/diplomacy.o
build/meta/test-library: build/meta/library.o build/meta/queue.o build/meta/diplomacy.o
build/meta/test-regfile: build/meta/regfile.o build/meta/issue.o build/meta/records.o build/meta/boom_types.o build/meta/interface_types.o build/meta/diplomacy.o
build/meta/test-branch: build/meta/branch.o
build/meta/test-multiply: build/meta/multiply.o build/meta/branch.o
build/meta/test-collapsing: build/meta/collapsing.o build/meta/regfile.o
build/meta/test-arrays: build/meta/arrays.o build/meta/diplomacy.o

build/meta/test-prediction: build/meta/prediction.o build/meta/predictor.o build/meta/diplomacy.o build/meta/cache_units.o build/meta/regfile.o
EXECUTION_OBJECTS := build/meta/execution.o build/meta/divider.o build/meta/ptw.o build/meta/nbdtlb.o build/meta/icache.o build/meta/diplomacy.o
RENAME_OBJECTS := $(EXECUTION_OBJECTS) build/meta/cache_units.o build/meta/regfile.o build/meta/rename.o build/meta/rename_decode.o
build/meta/test-rename: $(RENAME_OBJECTS)
build/meta/generic.o: cold/native/generic.cpp $(META_HEADERS)
	mkdir -p build/meta
	$(CXX) $(METAFLAGS) -c $< -o $@

build/meta/test-decoder: tests/decoder.cpp build/meta/rocket_decode.o build/meta/rocket.o build/meta/generic.o build/meta/library.o build/meta/queue.o build/meta/csr.o build/meta/csr_decode.o $(RENAME_OBJECTS) build/meta/config.o build/meta/scala.o
	$(CXX) $(METAFLAGS) $^ -o $@
build/meta/test-execution: $(EXECUTION_OBJECTS)
build/meta/test-csr: build/meta/csr.o build/meta/csr_decode.o build/meta/rename_decode.o build/meta/diplomacy.o

build/meta/test-interface_types: build/meta/interface_types.o build/meta/diplomacy.o
build/meta/test-bundle_eval: build/meta/boom_types.o build/meta/records.o build/meta/interface_types.o build/meta/diplomacy.o
INTERPRETER_OBJECTS := build/meta/interpreter.o build/meta/rocket_decode.o build/meta/csr_decode.o build/meta/rename_decode.o
INTERPRETER_OBJECTS += build/meta/tile.o build/meta/cache_units.o build/meta/diplomacy.o
build/meta/test-arrays build/meta/test-regfile build/meta/test-collapsing build/meta/test-rename build/meta/test-prediction build/meta/test-interpreter build/meta/test-network build/meta/test-library build/meta/test-rocket_cache build/meta/test-execution build/meta/test-decoder: $(INTERPRETER_OBJECTS)
build/meta/test-rocket_cache: build/meta/records.o build/meta/boom_types.o build/meta/interface_types.o $(RENAME_OBJECTS) build/meta/rocket_cache.o build/meta/rocket_tile.o build/meta/buffer.o build/meta/queue.o build/meta/library.o build/meta/tile.o build/meta/network.o
GENERATOR_TESTS := $(addprefix build/meta/test-,interface_types bundle_eval rocket_cache interpreter network library regfile branch multiply collapsing arrays prediction rename execution csr)
build/meta/test-rename build/meta/test-execution: tests/ready_valid.h
$(GENERATOR_TESTS): build/meta/test-%: tests/%.cpp build/meta/config.o build/meta/scala.o
	$(CXX) $(METAFLAGS) $(filter-out %.h,$^) -o $@

verify-meta: hybrid-tools $(GENERATOR_TESTS) build/meta/test-decoder build/meta/test-config build/meta/test-diplomacy build/meta/test-rocket build/meta/test-scala
	build/meta/test-config .tools/upstream
	build/meta/test-diplomacy .tools/upstream
	build/meta/test-rocket .tools/upstream
	build/meta/test-scala .tools/upstream
	for test in $(GENERATOR_TESTS); do $$test .tools/upstream || exit 1; done
	python3 tests/arbiter.py --lean "$(LEAN)"
	python3 tests/feedback.py --lean "$(LEAN)"
	python3 tests/regfile.py --lean "$(LEAN)"
	python3 tests/decoder.py --lean "$(LEAN)"
	python3 tests/meta.py
	python3 tests/modules.py

scala-tools:
	python3 cold/prepare.py

cold: cold-tools
	$(FC) cold

check-cold: cold
	python3 tests/boom.py --cores 64 --sv build/cold64/BoomCluster.sv

check-jvm-free: compiler direct-tools upstream-sources
	python3 tests/jvm_free.py

verify-native: cold-tools build/meta/test-scala
	build/meta/test-scala
	python3 tests/source.py

verify-scala: cold-tools scala-tools
	$(FC) cold --frontend jvm --ir firrtl --profile icarus --out build/scala-sim
	$(FC) cold --profile icarus --out build/cold-sim
	python3 tests/native.py --oracle build/scala-sim/BoomCluster.sv --native build/cold-sim/BoomCluster.sv $(if $(filter 1,$(PROVE)),--prove)

verify-hybrid-scala: hybrid-tools scala-tools
	$(FC) cold --frontend jvm --ir firrtl --profile icarus --out build/scala-sim
	$(FC) cold --frontend hybrid --profile icarus --out build/hybrid-sim
	python3 tests/native.py --oracle build/scala-sim/BoomCluster.sv --native build/hybrid-sim/BoomCluster.sv $(if $(filter 1,$(PROVE)),--prove)

verify-direct: hybrid-tools scala-tools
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

boot-hybrid: hybrid-tools
	$(FC) cold --frontend hybrid --profile icarus --out build/hybrid-sim
	$(call run_boot,build/hybrid-sim)

# Only explicit reference targets invoke Scala ChipyardSystem.
CHIPYARD := python3 cold/chipyard/build.py
CY_SELECT = $(if $(strip $(CY_CORES)),--cores $(CY_CORES))

.PHONY: chipyard-cores check-chipyard chipyard-soc-reference chipyard-boom64 chipyard-all check-chipyard-systems
chipyard-cores: hybrid-tools
	$(CHIPYARD) $(CY_SELECT)

check-chipyard: hybrid-tools
	python3 tests/chipyard.py
	python3 tests/chipyard_ibex.py
	python3 tests/chipyard_sodor.py

chipyard-soc-reference: scala-tools
	$(CHIPYARD) --system-reference $(CY_SELECT) $(if $(CY_HARTS),--harts $(CY_HARTS))

chipyard-boom64: scala-tools
	$(CHIPYARD) --system-reference --cores boom --harts 64

chipyard-all: hybrid-tools scala-tools
	$(CHIPYARD)
	$(CHIPYARD) --native-system --include-boom64
	$(CHIPYARD) --system-reference --include-boom64

check-chipyard-systems: scala-tools
	$(CHIPYARD) --system-reference --include-boom64
	python3 tests/chipyard_systems.py
	python3 tests/chipyard_vexii.py

# Native CPU+fabric integrations. No dependency on Scala reference artifacts.
.PHONY: chipyard-native-systems chipyard-native-boom64 check-chipyard-native-systems boot-chipyard-native bench-chipyard-native
chipyard-native-systems: hybrid-tools
	$(CHIPYARD) --native-system $(CY_SELECT) $(if $(CY_HARTS),--harts $(CY_HARTS)) $(if $(strip $(CY_CORES)$(CY_HARTS)),,--include-boom64)

chipyard-native-boom64: hybrid-tools
	$(CHIPYARD) --native-system --cores boom --harts 64

check-chipyard-native-systems: hybrid-tools
	python3 tests/chipyard_boom3.py
	python3 tests/chipyard_vexii_native.py
	python3 tests/chipyard_native.py
	python3 tests/chipyard_sodor_system.py
	python3 tests/chipyard_native_adapters.py
	python3 tests/chipyard_coherence.py --boot

boot-chipyard-native: hybrid-tools
	python3 tests/chipyard_native.py --boot

# This explicitly enables the JVM for the Scala half of the comparison.
bench-chipyard-native: hybrid-tools
	python3 cold/chipyard/bench_system.py --runs 3

.PHONY: check-release release-source check-external-shuttle check-external-cva6
check-release:
	python3 tests/license_bundles.py
	python3 tests/release_licenses.py
	python3 scripts/release_licenses.py

release-source: check-release
	python3 scripts/release_licenses.py --output build/formal-chisel-public.tar.gz

check-external-shuttle: hybrid-tools
	cold/native/build.sh --with-shuttle
	python3 tests/chipyard_shuttle.py

check-external-cva6: hybrid-tools
	python3 tests/chipyard_cva6.py
