// A large clocked process can survive LLHD lowering when it contains a
// verification assertion. Recognize a single direct rising-edge event,
// then follow only the incoming operands needed by this drive. No state
// beyond declared register cuts can cross the wait.
struct ClockedCFG {
  Block *start = nullptr;
  Block *suspend = nullptr;
};
llvm::DenseMap<Operation *, ClockedCFG> processes;

// Every path from the active entry either reaches the requested block or
// bypasses it. Select the corresponding incoming operand on reaching
// paths. The caller only uses a phi where the target dominates its use.
Value mergeArgument(Scope *s, BlockArgument arg) {
  Block *target = arg.getOwner();
  auto cfg = processes.lookup(target->getParentOp());
  if (!cfg.start || target == cfg.start)
    fail("unsupported process block argument");
  llvm::DenseMap<Block *, Value> memo;
  auto visit = [&](auto &self, Block *cur) -> Value {
    if (auto it = memo.find(cur); it != memo.end())
      return it->second;
    auto *op = cur->getTerminator();
    auto next = [&](Block *dest, ValueRange values) -> Value {
      if (dest == target)
        return copy(s, values[arg.getArgNumber()]);
      if (dest == cfg.suspend)
        return {};
      return self(self, dest);
    };
    Value result;
    if (auto br = dyn_cast<cf::BranchOp>(op))
      result = next(br.getDest(), br.getDestOperands());
    else {
      auto cond = cast<cf::CondBranchOp>(op);
      auto t = next(cond.getTrueDest(), cond.getTrueDestOperands());
      auto f = next(cond.getFalseDest(), cond.getFalseDestOperands());
      if (t && f && t != f)
        result = comb::MuxOp::create(b, op->getLoc(), copy(s, cond.getCondition()), t, f);
      else
        result = t ? t : f;
    }
    return memo[cur] = result;
  };
  auto result = visit(visit, cfg.start);
  if (!result)
    fail("unreachable process operand");
  return result;
}

static bool bitConstant(Value value, bool one) {
  auto c = value.getDefiningOp<hw::ConstantOp>();
  return c && value.getType().isInteger(1) && c.getValue().isOne() == one;
}

Value clockedNext(Scope *s, llhd::ProbeOp probe) {
  auto signal = probe->getOperand(0).getDefiningOp<llhd::SignalOp>();
  if (!signal || signal.getInit())
    fail("expected an uninitialized LLHD register");
  llhd::DriveOp drive;
  if (probe->getBlock() != s->mod.getBodyBlock())
    fail("expected a module-level LLHD register probe");
  for (auto *user : signal.getResult().getUsers()) {
    if (user == probe.getOperation())
      continue;
    if (drive || !(drive = dyn_cast<llhd::DriveOp>(user)) ||
        drive.getSignal() != signal.getResult())
      fail("expected one direct LLHD register drive");
  }
  if (!drive || !drive.getEnable() || drive->getBlock() != s->mod.getBodyBlock())
    fail("expected a conditional LLHD register drive");
  auto delay = drive.getTime().getDefiningOp<llhd::ConstantTimeOp>();
  if (!delay || delay.getValue().getTime() || delay.getValue().getDelta() != 1)
    fail("expected a single nonblocking delta");
  auto proc = drive.getValue().getDefiningOp<llhd::ProcessOp>();
  if (!proc || drive.getEnable().getDefiningOp() != proc ||
      proc->getBlock() != s->mod.getBodyBlock())
    fail("expected one process driving data and enable");
  if (proc.getBody().empty())
    fail("empty LLHD register process");
  auto *entry = &proc.getBody().front();
  auto init = dyn_cast<cf::BranchOp>(entry->getTerminator());
  if (!init)
    fail("expected an initial branch to a clock wait");
  auto *suspend = init.getDest();
  auto wait = dyn_cast<llhd::WaitOp>(suspend->getTerminator());
  if (!wait || wait.getDelay() || wait.getObserved().size() != 1 ||
      wait.getDestOperands().size() != 1 ||
      wait.getDestOperands()[0] != wait.getObserved()[0])
    fail("expected an isolated clock wait");
  // An operand of the wait is sampled before the event. Do not
  // accidentally recompute a prior delta's temporary as current logic.
  if (&suspend->front() != wait.getOperation() || &entry->front() != init.getOperation())
    fail("unexpected saved process state");
  for (auto arg : suspend->getArguments())
    for (auto *op : arg.getUsers())
      if (op != wait.getOperation())
        fail("process retains state across wait");
  Value now = wait.getObserved()[0];
  auto from = now.getDefiningOp<seq::FromClockOp>();
  if (!from)
    fail("expected a direct clock at LLHD wait");
  checkClock(s, from->getOperand(0));
  auto *test = wait.getDest();
  auto edge = dyn_cast<cf::CondBranchOp>(test->getTerminator());
  if (!edge || edge.getFalseDest() != suspend || !edge.getTrueDestOperands().empty())
    fail("expected clock event branch");
  auto both = edge.getCondition().getDefiningOp<comb::AndOp>();
  if (!both || both->getNumOperands() != 2 || both->getOperand(1) != now)
    fail("expected rising clock event");
  auto neg = both->getOperand(0).getDefiningOp<comb::XorOp>();
  if (!neg || neg->getNumOperands() != 2 || neg->getOperand(0) != test->getArgument(0) ||
      !bitConstant(neg->getOperand(1), true))
    fail("expected inverted previous clock");
  if (!test->getArgument(0).hasOneUse() || !neg->getResult(0).hasOneUse() ||
      !both->getResult(0).hasOneUse())
    fail("clock history used as process data");
  auto yielded = [&](Value pin) {
    unsigned index = cast<OpResult>(pin).getResultNumber();
    if (index >= wait.getYieldOperands().size())
      fail("incomplete process output");
    auto arg = dyn_cast<BlockArgument>(wait.getYieldOperands()[index]);
    if (!arg || arg.getOwner() != suspend)
      fail("expected direct process output from clock wait");
    return arg;
  };
  auto en = yielded(drive.getEnable());
  auto data = yielded(drive.getValue());
  if (!bitConstant(init.getDestOperands()[en.getArgNumber()], false) ||
      !bitConstant(edge.getFalseDestOperands()[en.getArgNumber()], false))
    fail("LLHD register writes outside rising edge");

  auto *start = edge.getTrueDest();
  if (!processes.contains(proc)) {
    llvm::DenseSet<Block *> active, done;
    auto validate = [&](auto &self, Block *cur) -> void {
      if (cur == suspend || done.contains(cur))
        return;
      if (cur == entry || cur == test || !active.insert(cur).second || active.size() > 1024)
        fail("cyclic or excessively deep clocked process");
      auto *op = cur->getTerminator();
      if (!isa<cf::BranchOp, cf::CondBranchOp>(op))
        fail("unsupported clocked process terminator");
      for (auto *child : op->getSuccessors())
        self(self, child);
      active.erase(cur);
      done.insert(cur);
    };
    validate(validate, start);
    if (done.size() + 3 != proc.getBody().getBlocks().size())
      fail("unreachable clocked process blocks");
    for (auto &block : proc.getBody())
      for (auto &op : block.without_terminator())
        if (op.getNumRegions() ||
            (op.getName().getDialectNamespace() != "comb" &&
             op.getName().getStringRef() != "verif.assert" && !isa<hw::ConstantOp, hw::BitcastOp, hw::ArrayGetOp, hw::ArrayInjectOp>(op)))
          fail("unsupported process operation " + op.getName().getStringRef());
    processes[proc] = {start, suspend};
  }
  auto hold = s->copies.lookup(probe.getResult());
  if (!hold)
    fail("missing current value for enabled LLHD register");
  return comb::MuxOp::create(b, drive.getLoc(), copy(s, en), copy(s, data), hold);
}
