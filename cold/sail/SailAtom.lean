import MemoryAddress

/-! Executable write values for RV64 Zaamo word and doubleword operations.
The generated execute_AMO bridge uses the same function. -/
namespace SailBridge.SailAtom
open LeanRV64D

def modify {n : Nat} (op : amoop) (operand old : BitVec n) : BitVec n :=
  match op with
  | .AMOSWAP => operand
  | .AMOADD => operand + old
  | .AMOXOR => operand ^^^ old
  | .AMOAND => operand &&& old
  | .AMOOR => operand ||| old
  | .AMOMIN => if operand.toInt < old.toInt then operand else old
  | .AMOMAX => if operand.toInt > old.toInt then operand else old
  | .AMOMINU => if operand.toNat < old.toNat then operand else old
  | .AMOMAXU => if operand.toNat > old.toNat then operand else old
  | .AMOCAS => operand -- excluded by the Zaamo opcode guard

def result (op : amoop) (sz : BitVec 2) (operand old : BitVec 64) : BitVec 64 :=
  if sz == 2 then (modify op (operand.extractLsb' 0 32) (old.extractLsb' 0 32)).zeroExtend 64
  else modify op operand old

def operation (f5 : BitVec 5) : amoop :=
  match f5 with
  | 0 => .AMOADD
  | 1 => .AMOSWAP
  | 4 => .AMOXOR
  | 8 => .AMOOR
  | 12 => .AMOAND
  | 16 => .AMOMIN
  | 20 => .AMOMAX
  | 24 => .AMOMINU
  | 28 => .AMOMAXU
  | _ => .AMOCAS

def amo (f5 : BitVec 5) (sz : BitVec 2) (old operand : BitVec 64) : BitVec 64 :=
  result (operation f5) sz operand old

end SailBridge.SailAtom
