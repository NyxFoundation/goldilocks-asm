/-! # A hand-written x86-64 semantics (only the instructions `TimeGrid.slotOf` needs)

This file defines, inside this layer, how x86-64 instructions change the registers, the flag,
memory and the program counter. It is not generated from Sail or any other model, and it imports
no semantics from another package (this file depends only on the Lean standard library).

Scope of the model:

- The 16 general-purpose 64-bit registers.
- The only flag is the sign flag SF. It is `none` when its value is undefined (after `idiv`).
- Memory is byte-addressed. Code is a separate, immutable table (address → instruction).
- The instructions are `mov` / `cqo` / `idiv` / `xor` / `test` / `cmovs` (all between 64-bit
  registers) and `ret`.
- A divide error (division by zero or quotient overflow), a read of an undefined flag, and execution
  at an address with no instruction are modelled as having no next state (`step` is `none`). -/

namespace GoldilocksAsm

/-- A 64-bit word. -/
abbrev Word := BitVec 64

/-- The general-purpose 64-bit registers. -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Instructions. Every operand is a 64-bit register. `dst` comes first (Intel syntax order). -/
inductive Instr where
  /-- `mov dst, src` -/
  | movRR (dst src : Reg)
  /-- `cqo`: sign-extend `rax` into `rdx:rax`. -/
  | cqo
  /-- `idiv src`: signed division of `rdx:rax` by `src`; quotient in `rax`, remainder in `rdx`. -/
  | idivR (src : Reg)
  /-- `xor dst, src` -/
  | xorRR (dst src : Reg)
  /-- `test a, b`: set the flag from `a AND b` only. -/
  | testRR (a b : Reg)
  /-- `cmovs dst, src`: `dst := src` if SF is set. -/
  | cmovsRR (dst src : Reg)
  /-- `ret`: pop the top 8 bytes of the stack as the return address and jump there. -/
  | ret
  deriving DecidableEq, Repr

/-- Length of the instruction's machine code in bytes. Instructions between 64-bit registers always
carry a REX.W prefix, so the length does not depend on the choice of registers. -/
def Instr.size : Instr → Word
  | .movRR _ _ => 3
  | .cqo => 2
  | .idivR _ => 3
  | .xorRR _ _ => 3
  | .testRR _ _ => 3
  | .cmovsRR _ _ => 4
  | .ret => 1

/-- The machine state. -/
structure State where
  /-- General-purpose registers. -/
  regs : Reg → Word
  /-- The sign flag SF. `none` means undefined. -/
  sf : Option Bool
  /-- Byte-addressed memory. -/
  mem : Word → BitVec 8
  /-- Code (immutable): a table from the first address of an instruction to the instruction. -/
  code : Word → Option Instr
  /-- The program counter (`rip`). -/
  pc : Word

namespace State

/-- Write `v` to register `r`. -/
def setReg (s : State) (r : Reg) (v : Word) : State :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Write SF. -/
def setSF (s : State) (b : Option Bool) : State := { s with sf := b }

/-- Write the program counter. -/
def setPC (s : State) (a : Word) : State := { s with pc := a }

@[simp] theorem regs_setReg (s : State) (r r' : Reg) (v : Word) :
    (s.setReg r v).regs r' = if r' = r then v else s.regs r' := rfl
@[simp] theorem sf_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).sf = s.sf := rfl
@[simp] theorem mem_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := rfl
@[simp] theorem code_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).code = s.code := rfl
@[simp] theorem pc_setReg (s : State) (r : Reg) (v : Word) : (s.setReg r v).pc = s.pc := rfl

@[simp] theorem regs_setSF (s : State) (b : Option Bool) : (s.setSF b).regs = s.regs := rfl
@[simp] theorem sf_setSF (s : State) (b : Option Bool) : (s.setSF b).sf = b := rfl
@[simp] theorem mem_setSF (s : State) (b : Option Bool) : (s.setSF b).mem = s.mem := rfl
@[simp] theorem code_setSF (s : State) (b : Option Bool) : (s.setSF b).code = s.code := rfl
@[simp] theorem pc_setSF (s : State) (b : Option Bool) : (s.setSF b).pc = s.pc := rfl

@[simp] theorem regs_setPC (s : State) (a : Word) : (s.setPC a).regs = s.regs := rfl
@[simp] theorem sf_setPC (s : State) (a : Word) : (s.setPC a).sf = s.sf := rfl
@[simp] theorem mem_setPC (s : State) (a : Word) : (s.setPC a).mem = s.mem := rfl
@[simp] theorem code_setPC (s : State) (a : Word) : (s.setPC a).code = s.code := rfl
@[simp] theorem pc_setPC (s : State) (a : Word) : (s.setPC a).pc = a := rfl

end State

/-- Read 8 bytes from address `a`, little-endian. -/
def read64 (m : Word → BitVec 8) (a : Word) : Word :=
  m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- The computation of `idiv`. The dividend is `hi:lo` (128 bits, signed) and the divisor is `d`
(64 bits, signed). The quotient is truncated toward zero. If the divisor is 0, or the quotient does
not fit in a signed 64-bit integer, a divide error occurs and there is no result. Returns
(quotient, remainder). -/
def idiv128 (hi lo d : Word) : Option (Word × Word) :=
  let n : Int := (hi ++ lo).toInt
  let dv : Int := d.toInt
  if dv = 0 then none
  else
    let q := n.tdiv dv
    if q < -2 ^ 63 ∨ 2 ^ 63 ≤ q then none
    else some (BitVec.ofInt 64 q, BitVec.ofInt 64 (n.tmod dv))

/-- Execute one instruction: fetch the instruction at `pc` and execute it. -/
def step (s : State) : Option State :=
  match s.code s.pc with
  | none => none
  | some i =>
    let next := s.pc + i.size
    match i with
    | .movRR dst src => some ((s.setReg dst (s.regs src)).setPC next)
    | .cqo =>
      some ((s.setReg .rdx (if (s.regs .rax).msb then BitVec.allOnes 64 else 0)).setPC next)
    | .idivR src =>
      match idiv128 (s.regs .rdx) (s.regs .rax) (s.regs src) with
      | none => none
      | some (q, r) =>
        -- The flags are undefined after `idiv`.
        some ((((s.setReg .rax q).setReg .rdx r).setSF none).setPC next)
    | .xorRR dst src =>
      let v := s.regs dst ^^^ s.regs src
      some (((s.setReg dst v).setSF (some v.msb)).setPC next)
    | .testRR a b => some ((s.setSF (some (s.regs a &&& s.regs b).msb)).setPC next)
    | .cmovsRR dst src =>
      match s.sf with
      | none => none
      | some b => some ((s.setReg dst (if b then s.regs src else s.regs dst)).setPC next)
    | .ret =>
      let sp := s.regs .rsp
      some ((s.setReg .rsp (sp + 8)).setPC (read64 s.mem sp))

/-- Execute `n` instructions. `none` if there is no next state along the way. -/
def stepN : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => (step s).bind (stepN n)

end GoldilocksAsm
