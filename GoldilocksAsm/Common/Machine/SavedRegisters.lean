module

public import GoldilocksAsm.Common.Machine.Subroutine

/-! # Saving and restoring the callee-saved registers

The larger procedures start by pushing the six callee-saved registers of the System V AMD64
convention, and end by popping them and returning. `push_saved` runs the six pushes and `pop_saved`
the six pops with the return, on a stack held as bytes: the six quadwords below the return address
hold the registers (`SavedOnStack`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The callee-saved registers but the stack pointer. -/
@[expose] def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The bytes `U` hold the callee-saved registers of `g` in their first six quadwords, the last one
pushed first; the return address is the seventh. -/
structure SavedOnStack (U : List UInt8) (g : Reg64s) : Prop where
  length : U.length = 56
  r15 : qwordAt U 0 = g.get64 .r15
  r14 : qwordAt U 1 = g.get64 .r14
  r13 : qwordAt U 2 = g.get64 .r13
  r12 : qwordAt U 3 = g.get64 .r12
  rbp : qwordAt U 4 = g.get64 .rbp
  rbx : qwordAt U 5 = g.get64 .rbx

/-- The registers after the six pops and the return, one by one. -/
private theorem popped (g : Reg64s) (r1 r2 r3 r4 r5 r6 r7 a b c d e f : BitVec 64) (x : Reg64) :
    ((((((((((((((g.set64 .rsp r1).set64 .r15 a).set64 .rsp r2).set64 .r14 b).set64 .rsp r3).set64
      .r13 c).set64 .rsp r4).set64 .r12 d).set64 .rsp r5).set64 .rbp e).set64 .rsp r6).set64
      .rbx f).set64 .rsp r7).get64 x) =
      match x with
      | .rsp => r7 | .r15 => a | .r14 => b | .r13 => c | .r12 => d | .rbp => e | .rbx => f
      | x => g.get64 x := by
  cases x <;>
    repeat first
      | rw [get64_set64_self]
      | rw [get64_set64_ne _ _ (by decide)]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {i : Nat}
  {s : MachineData} {f : StatusFlags} {m : Mem 64} {U : List UInt8} {u : BitVec 64}
  {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The six pushes. -/
theorem push_saved {g : Reg64s} (h1 : P[i]? = some (ins (.push (.reg (.low .rbx .W64)))))
    (h2 : P[i + 1]? = some (ins (.push (.reg (.low .rbp .W64)))))
    (h3 : P[i + 2]? = some (ins (.push (.reg (.low .r12 .W64)))))
    (h4 : P[i + 3]? = some (ins (.push (.reg (.low .r13 .W64)))))
    (h5 : P[i + 4]? = some (ins (.push (.reg (.low .r14 .W64)))))
    (h6 : P[i + 5]? = some (ins (.push (.reg (.low .r15 .W64)))))
    (hm : m =⋆ Eq (U.At u) ⋆ R) (hU : U.length = 56)
    (hsp : g.get64 .rsp = u + BitVec.ofNat 64 (8 * 6))
    (h : ∀ g' m' U', Keeps [.rsp] g g' → g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) →
      SavedOnStack U' g → qwordAt U' 6 = qwordAt U 6 → (m' =⋆ Eq (U'.At u) ⋆ R) →
      Runs ⟨stateOf s g' f m', (exe).addrOf (i + 6)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have l : ∀ {X : List UInt8} {j : Nat} (v : BitVec 64), X.length = 56 → j < 7 →
      (setQword X j v).length = 56 := fun v hX hj => (length_setQword v (by omega)).trans hX
  have l1 := l (j := 5) (g.get64 .rbx) hU (by omega)
  have l2 := l (j := 4) (g.get64 .rbp) l1 (by omega)
  have l3 := l (j := 3) (g.get64 .r12) l2 (by omega)
  have l4 := l (j := 2) (g.get64 .r13) l3 (by omega)
  have l5 := l (j := 1) (g.get64 .r14) l4 (by omega)
  have l6 := l (j := 0) (g.get64 .r15) l5 (by omega)
  refine push_step h1 hm (k := 5) (by omega) (by omega) hsp rfl fun m1 hm1 => ?_
  have k1 : Keeps [.rsp] g (g.set64 .rsp (u + BitVec.ofNat 64 (8 * 5))) := by keeps_set
  have s1 := get64_set64_self g .rsp (u + BitVec.ofNat 64 (8 * 5))
  generalize g.set64 .rsp (u + BitVec.ofNat 64 (8 * 5)) = g1 at k1 s1 ⊢
  refine push_step h2 hm1 (k := 4) (by omega) (by omega) s1 (k1 .rbp (by decide))
    fun m2 hm2 => ?_
  have k2 := k1.set (r := .rsp) (by decide) (u + BitVec.ofNat 64 (8 * 4))
  have s2 := get64_set64_self g1 .rsp (u + BitVec.ofNat 64 (8 * 4))
  generalize g1.set64 .rsp (u + BitVec.ofNat 64 (8 * 4)) = g2 at k2 s2 ⊢
  refine push_step h3 hm2 (k := 3) (by omega) (by omega) s2 (k2 .r12 (by decide))
    fun m3 hm3 => ?_
  have k3 := k2.set (r := .rsp) (by decide) (u + BitVec.ofNat 64 (8 * 3))
  have s3 := get64_set64_self g2 .rsp (u + BitVec.ofNat 64 (8 * 3))
  generalize g2.set64 .rsp (u + BitVec.ofNat 64 (8 * 3)) = g3 at k3 s3 ⊢
  refine push_step h4 hm3 (k := 2) (by omega) (by omega) s3 (k3 .r13 (by decide))
    fun m4 hm4 => ?_
  have k4 := k3.set (r := .rsp) (by decide) (u + BitVec.ofNat 64 (8 * 2))
  have s4 := get64_set64_self g3 .rsp (u + BitVec.ofNat 64 (8 * 2))
  generalize g3.set64 .rsp (u + BitVec.ofNat 64 (8 * 2)) = g4 at k4 s4 ⊢
  refine push_step h5 hm4 (k := 1) (by omega) (by omega) s4 (k4 .r14 (by decide))
    fun m5 hm5 => ?_
  have k5 := k4.set (r := .rsp) (by decide) (u + BitVec.ofNat 64 (8 * 1))
  have s5 := get64_set64_self g4 .rsp (u + BitVec.ofNat 64 (8 * 1))
  generalize g4.set64 .rsp (u + BitVec.ofNat 64 (8 * 1)) = g5 at k5 s5 ⊢
  refine push_step h6 hm5 (k := 0) (by omega) (by omega) s5 (k5 .r15 (by decide))
    fun m6 hm6 => ?_
  have k6 := k5.set (r := .rsp) (by decide) (u + BitVec.ofNat 64 (8 * 0))
  have s6 := get64_set64_self g5 .rsp (u + BitVec.ofNat 64 (8 * 0))
  generalize g5.set64 .rsp (u + BitVec.ofNat 64 (8 * 0)) = g6 at k6 s6 ⊢
  refine h _ _ _ k6 s6 ⟨l6, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ hm6 <;>
    repeat first
      | rw [qwordAt_setQword_self _ (by omega)]
      | rw [qwordAt_setQword_ne _ (by omega) (by omega)]

/-- The six pops and the return: the callee-saved registers are those of the caller, `g`, again, and
the others stay. -/
theorem pop_saved {g g1 : Reg64s} {l : List Reg64} {ra : Int64}
    (h1 : P[i]? = some (ins (.pop (.reg (.low .r15 .W64)))))
    (h2 : P[i + 1]? = some (ins (.pop (.reg (.low .r14 .W64)))))
    (h3 : P[i + 2]? = some (ins (.pop (.reg (.low .r13 .W64)))))
    (h4 : P[i + 3]? = some (ins (.pop (.reg (.low .r12 .W64)))))
    (h5 : P[i + 4]? = some (ins (.pop (.reg (.low .rbp .W64)))))
    (h6 : P[i + 5]? = some (ins (.pop (.reg (.low .rbx .W64)))))
    (h7 : P[i + 6]? = some (ins .ret)) (hm : m =⋆ Eq (U.At u) ⋆ R) (hU : SavedOnStack U g)
    (hra : qwordAt U 6 = ra.toBitVec) (hsp : g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0))
    (hg : Keeps (savedRegs ++ .rsp :: l) g g1)
    (h : ∀ g', Keeps (.rsp :: l) g g' → (∀ a, a ∉ .rsp :: savedRegs → g'.get64 a = g1.get64 a) →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → Runs ⟨stateOf s g' f m, ra⟩) :
    Runs ⟨stateOf s g1 f m, (exe).addrOf i⟩ := by
  have hl := hU.length
  have e : ∀ (x : Reg64s) (v w : BitVec 64) (r : Reg64), r ≠ .rsp →
      ((x.set64 .rsp v).set64 r w).get64 .rsp = v := fun x v w r hr =>
    (get64_set64_ne _ _ hr.symm).trans (get64_set64_self _ _ _)
  refine pop_step h1 hm (by omega) (by omega) hsp hU.r15 (pop_step h2 hm (k := 1) (by omega)
    (by omega) (e _ _ _ _ (by decide)) hU.r14 (pop_step h3 hm (k := 2) (by omega) (by omega)
    (e _ _ _ _ (by decide)) hU.r13 (pop_step h4 hm (k := 3) (by omega) (by omega)
    (e _ _ _ _ (by decide)) hU.r12 (pop_step h5 hm (k := 4) (by omega) (by omega)
    (e _ _ _ _ (by decide)) hU.rbp (pop_step h6 hm (k := 5) (by omega) (by omega)
    (e _ _ _ _ (by decide)) hU.rbx (return_step h7 hm (k := 6) (by omega) (by omega)
    (e _ _ _ _ (by decide)) hra (h _ ?_ ?_ (get64_set64_self _ _ _))))))))
  · intro a ha
    rw [popped]
    have hk : a ∉ savedRegs → g1.get64 a = g.get64 a := fun hs => hg a fun hm' =>
      (List.mem_append.1 hm').elim hs ha
    cases a
    case rbx | rbp | r12 | r13 | r14 | r15 => rfl
    case rsp => exact absurd List.mem_cons_self ha
    all_goals exact hk (by decide)
  · intro a ha
    rw [popped]
    cases a
    case rbx | rbp | r12 | r13 | r14 | r15 | rsp => exact absurd (by decide) ha
    all_goals rfl

end

end GoldilocksAsm
