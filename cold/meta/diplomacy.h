#pragma once

#include <bit>
#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <vector>

namespace native::diplomacy {

// Byte ranges are inclusive, source and sink IDs are half-open.
struct Transfer {
  unsigned min = 0, max = 0;
  bool contains(Transfer other) const;
  bool operator==(const Transfer &) const = default;
};
struct Region {
  uint64_t base = 0, mask = 0;
  std::string kind;
  bool executable = false;
  Transfer acquireT, acquireB, get, putFull, putPartial;
  int fifoId = -1;
  bool operator==(const Region &) const = default;
};
// A reusable CPU adapter's local interface, before conversion to TileLink.
// A source limit describes a half-open interval, independent of probe support.
enum class Protocol { Native, TLC, AXI4, AXI4WT };
constexpr bool validTLC(unsigned sources, unsigned probeSource) {
  return sources <= 16 && probeSource < sources;
}
constexpr bool validAXI4(unsigned depth, unsigned idBits) {
  return depth >= 2 && depth <= 16 && std::has_single_bit(depth) &&
         idBits >= 1 && idBits <= 8;
}
struct Client {
  unsigned endSourceId, probeBytes = 0, minLatency = 0;
  // Nonzero for a single-beat master requiring Get and masked writes of
  // this size. The word can occupy a subset of the negotiated data lanes.
  unsigned wordBytes = 0;
  Protocol protocol = Protocol::Native;
  unsigned probeSource = 0, idBits = 0;
};
struct Manager {
  std::vector<Region> regions;
  unsigned beatBytes, endSinkId = 0, minLatency = 0;
};
struct Bundle {
  unsigned beatBytes = 0, addressBits = 0, dataBits = 0, sourceBits = 0;
  unsigned sinkBits = 0, sizeBits = 0, endSourceId = 0, endSinkId = 0;
  unsigned maxTransfer = 0, minLatency = 0;
  bool hasBCE = false;
  std::string shortName() const;
};
struct Edge : Bundle {
  std::string source, sink;
  unsigned sourcePort = 0, sinkPort = 0, clientLatency = 0, probeBytes = 0;
  unsigned wordBytes = 0;
  unsigned sourceOffset = 0, sinkOffset = 0; // remapping at an adjacent xbar
  Protocol protocol = Protocol::Native;
  unsigned probeSource = 0, idBits = 0;
};

// First bind the graph. Only after every connection exists can we solve port
// cardinalities, propagate parameters both ways and materialize typed edges.
class Graph {
public:
  void client(std::string name, std::vector<Client> ports);
  void manager(std::string name, std::vector<Manager> ports);
  void adapter(std::string name, unsigned innerBeatBytes = 0,
               unsigned latency = 0);
  void crossbar(std::string name);
  void bind(std::string sink, std::string_view op, std::string source);
  bool contains(const std::string &name) const { return nodes.contains(name); }
  std::vector<Edge> resolve() const;

private:
  enum class Kind { Client, Manager, Adapter, Crossbar };
  struct Node {
    Kind kind;
    std::vector<Client> clients;
    std::vector<Manager> managers;
    unsigned width = 0, latency = 0;
    std::vector<size_t> inputs, outputs;
    explicit Node(Kind k) : kind(k) {}
  };
  struct Binding {
    std::string source, sink;
    enum { Once, SourceStar, SinkStar } mode;
  };
  std::map<std::string, Node> nodes;
  std::vector<Binding> bindings;
  void add(std::string name, Node node);
};

// External values in scope when evaluating a Scala graph. Nodes already
// registered with the graph are visible by their own (possibly dotted) name.
struct Environment {
  std::map<std::string, uint64_t> parameters;
  std::map<std::string, bool> conditions;
  std::map<std::string, std::string> aliases;
};
void elaborate(Graph &, std::string_view scala, const Environment & = {});

struct Parameters {
  std::vector<unsigned> tileIds;
  unsigned hartIdBits = 10, beatBytes = 16, blockBytes = 64, nMSHRs = 4,
           nMMIOs = 1;
  bool prefetch = false, rocket = false;
  unsigned dcacheRowBits = 128, fetchBytes = 16;
  std::string_view icacheScala, dcacheScala, tileScala;
  std::string_view
      frontendScala; // Rocket separates front-end bindings into its own trait
  unsigned icacheRowBits = 128;
  std::string_view hierarchyScala;
  bool useVM = true, scratch = false;
};
struct Boundary : Bundle {
  unsigned hartIdBits = 0, resetVectorBits = 0, interruptBits = 0;
  std::vector<unsigned> interrupts;
  std::vector<Region> regions;
  std::vector<Edge> edges;
  const Edge &from(std::string_view source) const;
  std::string json() const;
  // Check compatibility before connecting to the fixed, ported downstream RTL.
  void requireManagers() const;
  void requireLargeBoom(bool buffered = true) const;
};

// Evaluate the selected Scala cache classes into a caller-owned graph.
void addCacheClients(Graph &, const Parameters &, std::string_view icache,
                     std::string_view dcache);
Boundary negotiate(std::string_view scala, const Parameters &params);
} // namespace native::diplomacy
