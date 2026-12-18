module

public import GoldilocksAsm.Common.Program
public import GoldilocksAsm.Common.Machine.Qwords
public import Kraken.X64.ProcSpec
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.X64.Sep

/-! # One rule for each instruction

The proofs of the larger procedures run a program one instruction at a time. Each theorem here is
about one form of instruction, in any program that has it at an index `i`: when every execution from
the state after the instruction reaches `post`, so does every execution from the state before it.
The registers after it are written with kraken's `Reg64s.set64`, a quadword of memory with `qwordAt`
(`Common/Machine/Qwords.lean`), and of the x86-64 flags only what a conditional jump reads is kept.
The rules are proved from kraken's semantics (`step1`); nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Std.ExtHashMap

/-! ## Registers -/

theorem get64_set64_self (g : Reg64s) (r : Reg64) (v : BitVec 64) :
    (g.set64 r v).get64 r = v := by
  cases r <;> rfl

theorem get64_set64_ne (g : Reg64s) {r a : Reg64} (v : BitVec 64) (h : a ≠ r) :
    (g.set64 r v).get64 a = g.get64 a := by
  cases r <;> cases a <;> first | rfl | exact absurd rfl h

/-- A 64-bit register, as an operand reads it. -/
theorem get_low (g : Reg64s) (r : Reg64) : g.get (.low r .W64) = g.get64 r := by
  simp only [Reg64s.get, Reg.base, Reg.offset]
  simp [BitVec.take, BitVec.drop]

/-- The state `s` with the registers `g`, the x86-64 flags `f` and the memory `m`. The rules are
stated with one `s`, which no instruction changes, and the values of the registers they read are
arguments of them, so that the states and the values do not grow from one instruction to the
next. -/
abbrev stateOf (s : MachineData) (g : Reg64s) (f : StatusFlags) (m : Mem 64) : MachineData :=
  { s with regs := g, status := f, dmem := m }

/-! ## Reading and writing a memory operand -/

section
variable {s : MachineData} {X : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}

/-- The effects of a load of the quadword `j`. -/
theorem all_load {Q : MachineState → Prop} {addr : BitVec 64}
    {ret : Width.W64.type → MachineData → Effects} (j : Nat) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R)
    (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : addr = p + BitVec.ofNat 64 (8 * j)) (h : (ret (qwordAt X j) s).All Q) :
    (s.load addr .W64 ret).All Q := by
  subst ha
  rw [load_sep s _ .W64 ret _ _ (qword_sep j hm hj hl) (length_qword j hj),
    Effects.All_require_read_access]
  exact h

/-- The effects of a store at the quadword `j`. -/
theorem all_store {Q : MachineState → Prop} {addr : BitVec 64} {v : Width.W64.type}
    {ret : MachineData → Effects} (j : Nat) (hm : s.dmem =⋆ Eq (X.At p) ⋆ R)
    (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : addr = p + BitVec.ofNat 64 (8 * j))
    (h : ∀ m : Mem 64, (m =⋆ Eq ((setQword X j v).At p) ⋆ R) →
      (ret { s with dmem := m }).All Q) :
    (s.store addr v ret).All Q := by
  subst ha
  rw [store_sep s _ .W64 v ret _ _ (qword_sep j hm hj hl) (length_qword j hj),
    Effects.All_require_write_access]
  exact h _ (store_qword j v hm hj hl)

/-- The effects of a comparison of the quadword `j` with `y`. -/
private theorem all_cmp {Q : MachineState → Prop} {addr : BitVec 64} {a : Int64} (j : Nat)
    (hm : s.dmem =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : addr = p + BitVec.ofNat 64 (8 * j)) (y : BitVec 64)
    (h : ∀ f : StatusFlags, f.zf = decide (qwordAt X j = y) →
      f.cf = decide ((qwordAt X j).toNat < y.toNat) → Q ⟨{ s with status := f }, a⟩) :
    (s.load addr .W64 fun (x : BitVec 64) s =>
      let v := x - y
      let status := .from_result v {
        cf := v.unsigned != x.unsigned - y.unsigned
        af := (v.take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned
        of := v.signed != x.signed - y.signed }
      .done ⟨{ s with status }, a⟩).All Q :=
  all_load j hm hj hl ha (h _ (sub_beq_zero _ _) (cf_sub _ _))

/-- The address of `d(%a)`. -/
theorem addr_eq (g a : BitVec 64) (d : Int64) (h : g + d.toBitVec = a) :
    (BitVec.ofInt 64 ((g.extractLsb' 0 64).toInt + 0 + d.toInt)).zeroExtend 64 = a := by
  rw [← h]
  simp [BitVec.ofInt_add]

/-- The address of `d(%a,%b,8)`. -/
theorem index_eq (g b a : BitVec 64) (d : Int64) (h : g + b * 8#64 + d.toBitVec = a) :
    (BitVec.ofInt 64 ((g.extractLsb' 0 64).toInt + (b.extractLsb' 0 64).toInt *
      ((8 : Nat) : Int) + d.toInt)).zeroExtend 64 = a := by
  rw [← h]
  simp [BitVec.ofInt_add, BitVec.ofInt_mul]

end

/-! ## The rules -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64} {X : List UInt8} {p : BitVec 64}
  {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- A label is passed. -/
theorem label_step {l : String} (hd : P[i]? = some (.label l))
    (h : Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  step_at hd h

/-- `movq d(%a), %r`. -/
theorem load_step {r a : Reg64} {d : Int64} (j : Nat)
    (hd : P[i]? = some (ins (.mov (.reg (.low r .W64)) (.mem (at_ a d)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (h : Runs ⟨stateOf s (g.set64 r (qwordAt X j)) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  refine all_load (ret := fun v s => .done ⟨{ s with regs := s.regs.set64 r v },
    (exe).addrOf (i + 1)⟩) j hm hj hl
    (addr_eq _ _ _ ha) ?_
  exact h

/-- `movq %a, %r`. -/
theorem move_step {r a : Reg64}
    (hd : P[i]? = some (ins (.mov (.reg (.low r .W64)) (.reg (.low a .W64)))))
    {v : BitVec 64} (hv : g.get64 a = v)
    (h : Runs ⟨stateOf s (g.set64 r v) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  exact h

/-- `movq $v, %r`. -/
theorem const_step {r : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.mov (.reg (.low r .W64)) (.imm (.int64 v)))))
    {c : BitVec 64} (hc : v.toBitVec = c)
    (h : Runs ⟨stateOf s (g.set64 r c) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hc
  refine step_at hd ?_
  rw [← BitVec.setWidth_eq v.toBitVec] at h
  exact h

/-- `leaq d(%a), %r`. -/
theorem lea_step {r a : Reg64} {d : Int64}
    (hd : P[i]? = some (ins (.lea (.low r .W64) (at_ a d))))
    {v : BitVec 64} (hv : g.get64 a + d.toBitVec = v)
    (h : Runs ⟨stateOf s (g.set64 r v) f m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← addr_eq _ _ d rfl] at h
  exact h

/-- `leaq d(%a,%b,8), %r`. -/
theorem lea_index_step {r a b : Reg64} {d : Int64}
    (hd : P[i]? = some (ins (.lea (.low r .W64) ⟨some (.reg a), some ⟨b, .W64⟩, .int64 d⟩)))
    {v : BitVec 64} (hv : g.get64 a + g.get64 b * 8#64 + d.toBitVec = v)
    (h : Runs ⟨stateOf s (g.set64 r v) f m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← index_eq _ _ _ d rfl] at h
  exact h

/-- `movq %r, d(%a)`. -/
theorem store_step {r a : Reg64} {d : Int64} (j : Nat)
    (hd : P[i]? = some (ins (.mov (.mem (at_ a d)) (.reg (.low r .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    {v : BitVec 64} (hv : g.get64 r = v)
    (h : ∀ m' : Mem 64, (m' =⋆ Eq ((setQword X j v).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  refine all_store (ret := fun s => .done ⟨s, (exe).addrOf (i + 1)⟩) j hm hj hl
    (addr_eq _ _ _ ha) ?_
  exact h

/-- `movq $v, d(%a)`. -/
theorem store_const_step {a : Reg64} {d v : Int64} (j : Nat)
    (hd : P[i]? = some (ins (.mov (.mem (at_ a d)) (.imm (.int64 v)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    {c : BitVec 64} (hc : v.toBitVec = c)
    (h : ∀ m' : Mem 64, (m' =⋆ Eq ((setQword X j c).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hc
  refine step_at hd ?_
  rw [← BitVec.setWidth_eq v.toBitVec] at h
  refine all_store (ret := fun s => .done ⟨s, (exe).addrOf (i + 1)⟩) j hm hj hl
    (addr_eq _ _ _ ha) ?_
  exact h

/-- `movq %r, d(%a,%b,8)`. -/
theorem store_index_step {r a b : Reg64} {d : Int64} (j : Nat)
    (hd : P[i]? = some
      (ins (.mov (.mem ⟨some (.reg a), some ⟨b, .W64⟩, .int64 d⟩) (.reg (.low r .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + g.get64 b * 8#64 + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    {v : BitVec 64} (hv : g.get64 r = v)
    (h : ∀ m' : Mem 64, (m' =⋆ Eq ((setQword X j v).At p) ⋆ R) →
      Runs ⟨stateOf s g f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  refine all_store (ret := fun s => .done ⟨s, (exe).addrOf (i + 1)⟩) j hm hj hl
    (index_eq _ _ _ _ ha) ?_
  exact h

/-- `cmpq %r, d(%a)`. -/
theorem cmp_mem_step {r a : Reg64} {d : Int64} (j : Nat)
    (hd : P[i]? = some (ins (.cmp (.mem (at_ a d)) (.reg (.low r .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    {v : BitVec 64} (hv : g.get64 r = v)
    (h : ∀ f' : StatusFlags, f'.zf = decide (qwordAt X j = v) →
      f'.cf = decide ((qwordAt X j).toNat < v.toNat) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  exact all_cmp j hm hj hl (addr_eq _ _ _ ha) (g.get (.low r .W64)) h

/-- `cmpq $v, d(%a)`. -/
theorem cmp_mem_const_step {a : Reg64} {d v : Int64} (j : Nat)
    (hd : P[i]? = some (ins (.cmp (.mem (at_ a d)) (.imm (.int64 v)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    {c : BitVec 64} (hc : v.toBitVec = c)
    (h : ∀ f' : StatusFlags, f'.zf = decide (qwordAt X j = c) →
      f'.cf = decide ((qwordAt X j).toNat < c.toNat) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hc
  refine step_at hd ?_
  rw [← BitVec.setWidth_eq v.toBitVec] at h
  exact all_cmp j hm hj hl (addr_eq _ _ _ ha) (v.toBitVec.setWidth 64) h

/-- `cmpq %b, %a`. -/
theorem cmp_step {a b : Reg64}
    (hd : P[i]? = some (ins (.cmp (.reg (.low a .W64)) (.reg (.low b .W64)))))
    {v w : BitVec 64} (hv : g.get64 a = v) (hw : g.get64 b = w)
    (h : ∀ f' : StatusFlags, f'.zf = decide (v = w) →
      f'.cf = decide (v.toNat < w.toNat) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv hw
  refine step_at hd ?_
  rw [← get_low, ← get_low] at h
  exact h _ (sub_beq_zero _ _) (cf_sub _ _)

/-- `cmpq $v, %a`. -/
theorem cmp_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.cmp (.reg (.low a .W64)) (.imm (.int64 v)))))
    {w : BitVec 64} (hw : g.get64 a = w)
    {c : BitVec 64} (hc : v.toBitVec = c)
    (h : ∀ f' : StatusFlags, f'.zf = decide (w = c) →
      f'.cf = decide (w.toNat < c.toNat) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hc
  subst hw
  refine step_at hd ?_
  rw [← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  exact h _ (sub_beq_zero _ _) (cf_sub _ _)

/-- `testq %a, %a`. -/
theorem test_step {a : Reg64}
    (hd : P[i]? = some (ins (.test (.reg (.low a .W64)) (.reg (.low a .W64)))))
    {v : BitVec 64} (hv : g.get64 a = v)
    (h : ∀ f' : StatusFlags, f'.zf = decide (v = 0#64) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  intro af
  refine h _ ?_
  show (_ &&& _ == 0#64) = _
  rw [BitVec.and_self]
  rfl

/-- `testq $v, %a`. -/
theorem test_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.test (.reg (.low a .W64)) (.imm (.int64 v)))))
    {w : BitVec 64} (hw : g.get64 a = w)
    (h : ∀ f' : StatusFlags, f'.zf = decide (w &&& v.toBitVec = 0#64) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hw
  refine step_at hd ?_
  rw [← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  intro af
  exact h _ rfl

/-- `xorq %a, %a`: the register is cleared. -/
theorem clear_step {a : Reg64}
    (hd : P[i]? = some (ins (.xor (.reg (.low a .W64)) (.reg (.low a .W64)))))
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a 0#64) f' m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  intro af
  rw [← BitVec.xor_self (x := g.get (.low a .W64))] at h
  exact h _

/-- `orq $v, %a`. -/
theorem or_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.or (.reg (.low a .W64)) (.imm (.int64 v)))))
    {w : BitVec 64} (hw : g.get64 a ||| v.toBitVec = w)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a w) f' m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hw
  refine step_at hd ?_
  rw [← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  intro af
  exact h _

/-- `addq $v, %a`. -/
theorem add_const_step {a : Reg64} {v : Int64}
    (hd : P[i]? = some (ins (.add (.reg (.low a .W64)) (.imm (.int64 v)))))
    {w : BitVec 64} (hw : g.get64 a + v.toBitVec = w)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a w) f' m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hw
  refine step_at hd ?_
  rw [BitVec.add_comm, ← get_low, ← BitVec.setWidth_eq v.toBitVec] at h
  exact h _

/-- `addq %b, %a`. -/
theorem add_step {a b : Reg64}
    (hd : P[i]? = some (ins (.add (.reg (.low a .W64)) (.reg (.low b .W64)))))
    {v : BitVec 64} (hv : g.get64 a + g.get64 b = v)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a v) f' m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [BitVec.add_comm, ← get_low, ← get_low] at h
  exact h _

/-- `incq %a`. -/
theorem inc_step {a : Reg64} (hd : P[i]? = some (ins (.inc (.reg (.low a .W64)))))
    {v : BitVec 64} (hv : g.get64 a + 1#64 = v)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a v) f' m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  exact h _

/-- `decq %a`. -/
theorem dec_step {a : Reg64} (hd : P[i]? = some (ins (.dec (.reg (.low a .W64)))))
    {v : BitVec 64} (hv : g.get64 a - 1#64 = v)
    (h : ∀ f' : StatusFlags, f'.zf = decide (v = 0#64) →
      Runs ⟨stateOf s (g.set64 a v) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  refine step_at hd ?_
  rw [← get_low] at h
  exact h _ rfl

/-! ## Jumps

The label a jump goes to is given by the index `k` of its directive in the program. -/

/-- `jmp l`. -/
theorem jump_step {l : String} (k : Nat)
    (hd : P[i]? = some (ins (.jmp (.rel (.sub (.label l) .after_current_instruction)))))
    (hk : P.findIdx? (·.isLabel l) = some k) (h : Runs ⟨stateOf s g f m, (exe).addrOf k⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← Labels.label!_of_label? (label?_eq_some_addrOf hk)] at h
  letI := (exe).labels
  show Runs ⟨stateOf s g f m, Int64.ofBitVec (Int64.toBitVec ((exe).addrOf (i + 1) +
    (Labels.label! l - (exe).addrOf (i + 1))))⟩
  rw [Int64.ofBitVec_toBitVec, Int64.add_sub_cancel_left]
  exact h

private theorem jcc_step {cc : CondCode} {l : String} (k : Nat)
    (hd : P[i]? = some (ins (.jcc cc l))) (hk : P.findIdx? (·.isLabel l) = some k)
    (h1 : cc.interp f = true → Runs ⟨stateOf s g f m, (exe).addrOf k⟩)
    (h2 : cc.interp f = false → Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← Labels.label!_of_label? (label?_eq_some_addrOf hk)] at h1
  show Effects.All _ (if cc.interp f = true then _ else _)
  cases hc : cc.interp f with
  | true => exact h1 hc
  | false => exact h2 hc

/-- `je l`, when the zero flag says whether `c` holds. -/
theorem jz_step {l : String} {c : Prop} [Decidable c] (k : Nat)
    (hd : P[i]? = some (ins (.jcc .z l))) (hk : P.findIdx? (·.isLabel l) = some k)
    (hf : f.zf = decide c) (h1 : c → Runs ⟨stateOf s g f m, (exe).addrOf k⟩)
    (h2 : ¬ c → Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  jcc_step k hd hk (fun h => h1 (of_decide_eq_true (hf.symm.trans h)))
    fun h => h2 (of_decide_eq_false (hf.symm.trans h))

/-- `jne l`, when the zero flag says whether `c` holds. -/
theorem jnz_step {l : String} {c : Prop} [Decidable c] (k : Nat)
    (hd : P[i]? = some (ins (.jcc .nz l))) (hk : P.findIdx? (·.isLabel l) = some k)
    (hf : f.zf = decide c) (h1 : ¬ c → Runs ⟨stateOf s g f m, (exe).addrOf k⟩)
    (h2 : c → Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  jcc_step k hd hk (fun h => h1 (of_decide_eq_false (hf.symm.trans (Bool.not_inj h))))
    fun h => h2 (of_decide_eq_true (hf.symm.trans (Bool.not_inj h)))

/-- `jae l`, when the carry flag says whether `c` holds. -/
theorem jae_step {l : String} {c : Prop} [Decidable c] (k : Nat)
    (hd : P[i]? = some (ins (.jcc .nc l))) (hk : P.findIdx? (·.isLabel l) = some k)
    (hf : f.cf = decide c) (h1 : ¬ c → Runs ⟨stateOf s g f m, (exe).addrOf k⟩)
    (h2 : c → Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  jcc_step k hd hk (fun h => h1 (of_decide_eq_false (hf.symm.trans (Bool.not_inj h))))
    fun h => h2 (of_decide_eq_true (hf.symm.trans (Bool.not_inj h)))

/-- `jb l`, when the carry flag says whether `c` holds. -/
theorem jb_step {l : String} {c : Prop} [Decidable c] (k : Nat)
    (hd : P[i]? = some (ins (.jcc .c l))) (hk : P.findIdx? (·.isLabel l) = some k)
    (hf : f.cf = decide c) (h1 : c → Runs ⟨stateOf s g f m, (exe).addrOf k⟩)
    (h2 : ¬ c → Runs ⟨stateOf s g f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  jcc_step k hd hk (fun h => h1 (of_decide_eq_true (hf.symm.trans h)))
    fun h => h2 (of_decide_eq_false (hf.symm.trans h))

/-- `ret`: the program counter is the return address, and the stack pointer is past it. -/
theorem ret_step (hd : P[i]? = some (ins .ret)) {ra : Int64}
    (hm : m =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At (g.get64 .rsp)) ⋆ R)
    (h : post ⟨stateOf s (g.set64 .rsp (g.get64 .rsp + 8#64)) f m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  show Effects.All _ (MachineData.load (stateOf s g f m) (g.get64 .rsp) .W64 fun v s =>
    .done ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8#64) }, Int64.ofBitVec v⟩)
  rw [load_sep (stateOf s g f m) _ .W64 _ _ _ hm (Int.toBytes_length _ _),
    Effects.All_require_read_access]
  refine Eventually.done _ ?_
  have e : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt)) = ra.toBitVec :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  show post ⟨_, Int64.ofBitVec (BitVec.ofInt 64 _)⟩
  rw [e, Int64.ofBitVec_toBitVec]
  exact h

end

end GoldilocksAsm
