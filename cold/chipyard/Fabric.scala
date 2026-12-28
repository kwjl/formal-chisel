// Native Diplomacy inputs are the per-hart master nodes and the platform
// manager. Evaluate the same graph for homogeneous and heterogeneous tiles.
val systemBus = LazyModule(new TLXbar)
clients.foreach { port => systemBus.node := port }
manager := systemBus.node
