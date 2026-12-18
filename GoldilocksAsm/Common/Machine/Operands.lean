module

public import GoldilocksAsm.Common.Machine.Steps
import GoldilocksAsm.Common.Machine.StatusFlags
import Kraken.X64.Sep

/-! # Rules for instructions with any operand

`Common/Machine/Steps.lean` has one rule for each form of instruction. This file states what it is
for an operand to have a value (`Reads`), proves it for a register, for a constant and for the two
forms of memory operand the procedures use, and gives one rule for each instruction that takes such
operands. The rules for the stack (`push_step`, `pop_step`, `call_step`) treat it as bytes the
procedure owns, like a concrete state. The rules are proved from kraken's semantics (`step1`);
nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Std.ExtHashMap

/-! ## Addresses -/

theorem addr_of {x p : BitVec 64} {d : Int64} {j : Nat} (h : x = p)
    (hd : d.toBitVec = BitVec.ofNat 64 (8 * j)) :
    x + d.toBitVec = p + BitVec.ofNat 64 (8 * j) := by rw [h, hd]

/-- The displacement `8 * b` from a pointer to the quadword `a`. -/
theorem addr_add {x p : BitVec 64} {d : Int64} {a b : Nat}
    (h : x = p + BitVec.ofNat 64 (8 * a)) (hd : d.toBitVec = BitVec.ofNat 64 (8 * b)) :
    x + d.toBitVec = p + BitVec.ofNat 64 (8 * (a + b)) := by rw [h, hd, add_qwords]

/-- The displacement `8 * b` and the index `i` from a pointer. -/
theorem addr_index {x y p : BitVec 64} {d : Int64} {i b : Nat} (h : x = p)
    (hy : y = BitVec.ofNat 64 i) (hd : d.toBitVec = BitVec.ofNat 64 (8 * b)) :
    x + y * 8#64 + d.toBitVec = p + BitVec.ofNat 64 (8 * (b + i)) := by
  rw [h, hy, hd, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

/-! ## The value of an operand -/

/-- The operand `o` has the value `v` in the states with the registers `g` and the memory `m`. -/
@[expose] def Reads (g : Reg64s) (m : Mem 64) (o : Operand .W64) (v : BitVec 64) : Prop :=
  ∀ (_ : Labels) (s : MachineData) (f : StatusFlags) (c : Std.Rco Int64)
    (Q : MachineState → Prop) (ret : BitVec 64 → MachineData → Effects),
    (ret v (stateOf s g f m)).All Q →
      (@Operand.interp .W64 _ ⟨.W64⟩ o (stateOf s g f m) c ret).All Q

section
variable {g : Reg64s} {m : Mem 64} {X : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop}

theorem reads_reg {r : Reg64} {v : BitVec 64} (h : g.get64 r = v) :
    Reads g m (.regOrMem (.reg (.low r .W64))) v := by
  intro _ s f c Q ret hQ
  subst h
  rw [← get_low] at hQ
  exact hQ

theorem reads_const {c : Int64} {v : BitVec 64} (h : c.toBitVec = v) :
    Reads g m (.imm (.int64 c)) v := by
  intro _ s f c' Q ret hQ
  subst h
  rw [← BitVec.setWidth_eq c.toBitVec] at hQ
  exact hQ

/-- `d(%a)`, at the quadword `j`. -/
theorem reads_mem {a : Reg64} {d : Int64} {v : BitVec 64} (j : Nat) (hm : m =⋆ Eq (X.At p) ⋆ R)
    (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j)) (hv : qwordAt X j = v) :
    Reads g m (.regOrMem (.mem (at_ a d))) v := by
  intro _ s f c Q ret hQ
  subst hv
  exact all_load j hm hj hl (addr_eq _ _ _ ha) hQ

/-- `d(%a,%b,8)`, at the quadword `j`. -/
theorem reads_index {a b : Reg64} {d : Int64} {v : BitVec 64} (j : Nat)
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + g.get64 b * 8#64 + d.toBitVec = p + BitVec.ofNat 64 (8 * j))
    (hv : qwordAt X j = v) :
    Reads g m (.regOrMem (.mem ⟨some (.reg a), some ⟨b, .W64⟩, .int64 d⟩)) v := by
  intro _ s f c Q ret hQ
  subst hv
  exact all_load j hm hj hl (index_eq _ _ _ _ ha) hQ

end

/-! ## The rules -/

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {g : Reg64s} {f : StatusFlags} {m : Mem 64} {X : List UInt8} {p : BitVec 64}
  {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- `movq o, %a`. -/
theorem mov_step {a : Reg64} {o : Operand .W64} {v : BitVec 64}
    (hd : P[i]? = some (ins (.mov (.reg (.low a .W64)) o))) (ho : Reads g m o v)
    (h : Runs ⟨stateOf s (g.set64 a v) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  step_at hd (ho _ s f _ _ _ h)

/-- `addq o, %a`. -/
theorem add_flags_step {a : Reg64} {o : Operand .W64} {v x w : BitVec 64}
    (hd : P[i]? = some (ins (.add (.reg (.low a .W64)) o))) (ho : Reads g m o v)
    (hx : g.get64 a = x) (hw : x + v = w)
    (h : ∀ f' : StatusFlags, f'.cf = decide (2 ^ 64 ≤ x.toNat + v.toNat) →
      Runs ⟨stateOf s (g.set64 a w) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hw; subst hx
  refine step_at hd (ho _ s f _ _ _ ?_)
  rw [BitVec.add_comm, ← get_low] at h
  exact h _ ((cf_add _ _).trans (by rw [Nat.add_comm]))

/-- `subq o, %a`. -/
theorem sub_step {a : Reg64} {o : Operand .W64} {v x w : BitVec 64}
    (hd : P[i]? = some (ins (.sub (.reg (.low a .W64)) o))) (ho : Reads g m o v)
    (hx : g.get64 a = x) (hw : x - v = w)
    (h : ∀ f' : StatusFlags, f'.zf = decide (x = v) → f'.cf = decide (x.toNat < v.toNat) →
      Runs ⟨stateOf s (g.set64 a w) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hw; subst hx
  refine step_at hd (ho _ s f _ _ _ ?_)
  rw [← get_low] at h
  exact h _ (sub_beq_zero _ _) (cf_sub _ _)

/-- `cmpq o', o`. -/
theorem compare_step {o : RegOrMem .W64} {o' : Operand .W64} {x y : BitVec 64}
    (hd : P[i]? = some (ins (.cmp o o'))) (ho : Reads g m (.regOrMem o) x) (ho' : Reads g m o' y)
    (h : ∀ f' : StatusFlags, f'.zf = decide (x = y) → f'.cf = decide (x.toNat < y.toNat) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  step_at hd (ho _ s f _ _ _ (ho' _ s f _ _ _ (h _ (sub_beq_zero _ _) (cf_sub _ _))))

/-- `testq o', o`. -/
theorem test_bits_step {o : RegOrMem .W64} {o' : Operand .W64} {x y : BitVec 64}
    (hd : P[i]? = some (ins (.test o o'))) (ho : Reads g m (.regOrMem o) x) (ho' : Reads g m o' y)
    (h : ∀ f' : StatusFlags, f'.zf = decide (x &&& y = 0#64) →
      Runs ⟨stateOf s g f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  step_at hd (ho _ s f _ _ _ (ho' _ s f _ _ _ fun _ => h _ rfl))

/-- `andq o, %a`. -/
theorem and_step {a : Reg64} {o : Operand .W64} {v x : BitVec 64}
    (hd : P[i]? = some (ins (.and (.reg (.low a .W64)) o))) (ho : Reads g m o v)
    (hx : g.get64 a = x)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a (x &&& v)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hx
  rw [← get_low] at h
  exact step_at hd (ho _ s f _ _ _ fun _ => h _)

/-- `orq o, %a`. -/
theorem or_step {a : Reg64} {o : Operand .W64} {v x : BitVec 64}
    (hd : P[i]? = some (ins (.or (.reg (.low a .W64)) o))) (ho : Reads g m o v)
    (hx : g.get64 a = x)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a (x ||| v)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hx
  rw [← get_low] at h
  exact step_at hd (ho _ s f _ _ _ fun _ => h _)

/-- `xorq o, %a`. -/
theorem xor_step {a : Reg64} {o : Operand .W64} {v x : BitVec 64}
    (hd : P[i]? = some (ins (.xor (.reg (.low a .W64)) o))) (ho : Reads g m o v)
    (hx : g.get64 a = x)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a (x ^^^ v)) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hx
  rw [← get_low] at h
  exact step_at hd (ho _ s f _ _ _ fun _ => h _)

/-- `orq %r, d(%a)`. -/
theorem or_mem_step {r a : Reg64} {d : Int64} (j : Nat) {v : BitVec 64}
    (hd : P[i]? = some (ins (.or (.mem (at_ a d)) (.reg (.low r .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j)) (hv : g.get64 r = v)
    (h : ∀ (f' : StatusFlags) (m' : Mem 64),
      (m' =⋆ Eq ((setQword X j (qwordAt X j ||| v)).At p) ⋆ R) →
      Runs ⟨stateOf s g f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  rw [← get_low] at h
  refine step_at hd ?_
  have key : ∀ af, Effects.All (Eventually (step1 exe) post)
      (MachineData.store (w := .W64) (stateOf s g (.from_result
        (qwordAt X j ||| g.get (.low r .W64)) (.mk false af false)) m)
        ((BitVec.ofInt 64 (((g.get64 a).extractLsb' 0 64).toInt + 0 + d.toInt)).zeroExtend 64)
        (qwordAt X j ||| g.get (.low r .W64)) fun s => .done ⟨s, (exe).addrOf (i + 1)⟩) :=
    fun af => all_store j hm hj hl (addr_eq _ _ _ ha) fun m' hm' => h _ m' hm'
  exact reads_mem j hm hj hl ha rfl _ s f _ _ _ key

/-- `andq %r, d(%a)`. -/
theorem and_mem_step {r a : Reg64} {d : Int64} (j : Nat) {v : BitVec 64}
    (hd : P[i]? = some (ins (.and (.mem (at_ a d)) (.reg (.low r .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * j + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (ha : g.get64 a + d.toBitVec = p + BitVec.ofNat 64 (8 * j)) (hv : g.get64 r = v)
    (h : ∀ (f' : StatusFlags) (m' : Mem 64),
      (m' =⋆ Eq ((setQword X j (qwordAt X j &&& v)).At p) ⋆ R) →
      Runs ⟨stateOf s g f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  rw [← get_low] at h
  refine step_at hd ?_
  have key : ∀ af, Effects.All (Eventually (step1 exe) post)
      (MachineData.store (w := .W64) (stateOf s g (.from_result
        (qwordAt X j &&& g.get (.low r .W64)) (.mk false af false)) m)
        ((BitVec.ofInt 64 (((g.get64 a).extractLsb' 0 64).toInt + 0 + d.toInt)).zeroExtend 64)
        (qwordAt X j &&& g.get (.low r .W64)) fun s => .done ⟨s, (exe).addrOf (i + 1)⟩) :=
    fun af => all_store j hm hj hl (addr_eq _ _ _ ha) fun m' hm' => h _ m' hm'
  exact reads_mem j hm hj hl ha rfl _ s f _ _ _ key

/-- `shlxq %c, %b, %a`, for a count below 64. -/
theorem shlx_step {a b c : Reg64} {x : BitVec 64} {k : Nat}
    (hd : P[i]? = some (ins (.shlx (.low a .W64) (.reg (.low b .W64)) (.low c .W64))))
    (hx : g.get64 b = x) (hc : (g.get64 c).toNat = k) (hk : k < 64)
    (h : Runs ⟨stateOf s (g.set64 a (x <<< k)) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hx
  refine step_at hd ?_
  have e : k = (g.get (.low c .W64)).toNat &&& 0x3f := by
    rw [get_low, hc, show 0x3f = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [← get_low, e] at h
  exact h

/-- `popcntq %b, %a`. -/
theorem popcnt_step {a b : Reg64} {x : BitVec 64}
    (hd : P[i]? = some (ins (.popcnt (.low a .W64) (.reg (.low b .W64)))))
    (hx : g.get64 b = x)
    (h : ∀ f' : StatusFlags, Runs ⟨stateOf s (g.set64 a x.cpop) f' m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hx
  rw [← get_low] at h
  exact step_at hd (h _)

/-- `mulxq %c, %lo, %hi`: the lower half of the product of `rdx` and `%c`, when it fits in a
quadword. -/
theorem mulx_step {hi lo c : Reg64} {x y w : BitVec 64}
    (hd : P[i]? = some (ins (.mulx (.low hi .W64) (.low lo .W64) (.reg (.low c .W64)))))
    (hx : g.get64 .rdx = x) (hy : g.get64 c = y) (hw : w.toNat = y.toNat * x.toNat)
    (h : ∀ u, Runs ⟨stateOf s ((g.set64 lo w).set64 hi u) f m, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hx; subst hy
  refine step_at hd ?_
  have e : w = BitVec.ofInt 64
      ((g.get (.low c .W64)).unsigned * (g.get (.low .rdx .W64)).unsigned) := by
    apply BitVec.eq_of_toNat_eq
    rw [get_low, get_low]
    simp only [BitVec.unsigned]
    rw [← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat, ← hw]
    exact (Nat.mod_eq_of_lt w.isLt).symm
  rw [e] at h
  exact h _

/-! ## The stack

The stack a procedure can use is the bytes `X` at `p`; `%rsp` points to the quadword `k` of them. -/

theorem below {x p : BitVec 64} {k : Nat} (h : x = p + BitVec.ofNat 64 (8 * (k + 1))) :
    x - 8#64 = p + BitVec.ofNat 64 (8 * k) := by
  rw [h, ← add_qwords p k 1]
  exact BitVec.add_sub_cancel _ _

/-- `pushq %a`. -/
theorem push_step {a : Reg64} {k : Nat} {v : BitVec 64}
    (hd : P[i]? = some (ins (.push (.reg (.low a .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * k + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (hsp : g.get64 .rsp = p + BitVec.ofNat 64 (8 * (k + 1))) (hv : g.get64 a = v)
    (h : ∀ m' : Mem 64, (m' =⋆ Eq ((setQword X k v).At p) ⋆ R) →
      Runs ⟨stateOf s (g.set64 .rsp (p + BitVec.ofNat 64 (8 * k))) f m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  rw [← below hsp, ← get_low g a] at h
  refine step_at hd ?_
  exact all_store (s := stateOf s (g.set64 .rsp (g.get64 .rsp - 8#64)) f m)
    (v := g.get (.low a .W64)) (ret := fun s => .done ⟨s, (exe).addrOf (i + 1)⟩) k hm hj hl
    (below hsp) h

/-- `popq %a`. -/
theorem pop_step {a : Reg64} {k : Nat} {v : BitVec 64}
    (hd : P[i]? = some (ins (.pop (.reg (.low a .W64)))))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * k + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (hsp : g.get64 .rsp = p + BitVec.ofNat 64 (8 * k)) (hv : qwordAt X k = v)
    (h : Runs ⟨stateOf s ((g.set64 .rsp (p + BitVec.ofNat 64 (8 * (k + 1)))).set64 a v) f m,
      (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  subst hv
  rw [← add_qwords p k 1, ← hsp] at h
  refine step_at hd ?_
  exact all_load (s := stateOf s g f m) (ret := fun v s => .done
    ⟨{ s with regs := (s.regs.set64 .rsp (g.get64 .rsp + 8#64)).set64 a v },
      (exe).addrOf (i + 1)⟩) k hm hj hl hsp h

/-- `call l`: the address of the next instruction goes on the stack. -/
theorem call_step {l : String} (n : Nat) {k : Nat}
    (hd : P[i]? = some
      (ins (.call (.rel (.sub (.label l) .after_current_instruction)))))
    (hn : P.findIdx? (·.isLabel l) = some n)
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * k + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (hsp : g.get64 .rsp = p + BitVec.ofNat 64 (8 * (k + 1)))
    (h : ∀ m' : Mem 64,
      (m' =⋆ Eq ((setQword X k ((exe).addrOf (i + 1)).toBitVec).At p) ⋆ R) →
      Runs ⟨stateOf s (g.set64 .rsp (p + BitVec.ofNat 64 (8 * k))) f m', (exe).addrOf n⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← Labels.label!_of_label? (label?_eq_some_addrOf hn), ← below hsp] at h
  letI := (exe).labels
  refine all_store (s := stateOf s (g.set64 .rsp (g.get64 .rsp - 8#64)) f m)
    (v := ((exe).addrOf (i + 1)).toBitVec) (ret := fun s => .done ⟨s, Int64.ofBitVec
      (Int64.toBitVec ((exe).addrOf (i + 1) + (Labels.label! l - (exe).addrOf (i + 1))))⟩)
    k hm hj hl (below hsp) fun m' hm' => ?_
  show Runs ⟨_, Int64.ofBitVec (Int64.toBitVec ((exe).addrOf (i + 1) +
    (Labels.label! l - (exe).addrOf (i + 1))))⟩
  rw [Int64.ofBitVec_toBitVec, Int64.add_sub_cancel_left]
  exact h m' hm'

/-- `ret`, to the address `ra` on the stack. -/
theorem return_step {k : Nat} {ra : Int64} (hd : P[i]? = some (ins .ret))
    (hm : m =⋆ Eq (X.At p) ⋆ R) (hj : 8 * k + 8 ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (hsp : g.get64 .rsp = p + BitVec.ofNat 64 (8 * k)) (hra : qwordAt X k = ra.toBitVec)
    (h : Runs ⟨stateOf s (g.set64 .rsp (p + BitVec.ofNat 64 (8 * (k + 1)))) f m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  refine step_at hd ?_
  rw [← add_qwords p k 1, ← hsp] at h
  refine all_load (s := stateOf s g f m) (ret := fun v s => .done
    ⟨{ s with regs := s.regs.set64 .rsp (g.get64 .rsp + 8#64) }, Int64.ofBitVec v⟩)
    k hm hj hl hsp ?_
  show Runs ⟨_, Int64.ofBitVec (qwordAt X k)⟩
  rw [hra, Int64.ofBitVec_toBitVec]
  exact h

end

end GoldilocksAsm
