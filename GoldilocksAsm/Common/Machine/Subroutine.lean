module

public import GoldilocksAsm.Common.Machine.Operands

/-! # Subroutines inside a program

A procedure puts the subroutines it calls after its own instructions. The proofs about a subroutine
are stated for any program that has it at an index (`HasAt`), so that they are made once for all the
procedures that call it. A subroutine says which registers it writes (`Keeps`), and leaves the stack
above its return address as it was (`SameAbove`). Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## A part of a program -/

/-- The program `P` has the program `Q` at the index `b`, and each label of `Q` is the first of its
name in `P`. -/
structure HasAt (P Q : Program) (b : Nat) : Prop where
  /-- The directives. -/
  code : ∀ k d, Q[k]? = some d → P[b + k]? = some d
  /-- The labels. -/
  label : ∀ (l : String) (k : Nat), Q.findIdx? (·.isLabel l) = some k →
    P.findIdx? (·.isLabel l) = some (b + k)

/-- No label of `pre` is one of `Q`. -/
@[expose] def newLabels (pre Q : Program) : Bool :=
  pre.all fun
    | .label l => !Q.any (·.isLabel l)
    | _ => true

theorem HasAt.refl (P : Program) : HasAt P P 0 :=
  ⟨fun k d h => by rw [Nat.zero_add]; exact h, fun l k h => by rw [Nat.zero_add]; exact h⟩

/-- A part of a part. -/
theorem HasAt.part {P pre Q post : Program} {b : Nat} (h : HasAt P (pre ++ (Q ++ post)) b)
    (hn : newLabels pre Q = true) : HasAt P Q (b + pre.length) := by
  refine ⟨fun k d hd => ?_, fun l k hk => ?_⟩
  · rw [Nat.add_assoc]
    refine h.code _ d ?_
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1]
    exact hd
  · rw [Nat.add_assoc]
    refine h.label l _ ?_
    have hnone : pre.findIdx? (·.isLabel l) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro d hd
      cases hl : d.isLabel l with
      | false => rfl
      | true =>
        have e := Kraken.Directive.isLabel_iff.1 hl
        have h1 := List.all_eq_true.1 hn d hd
        rw [e] at h1
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hk
        have h2 : Q.any (·.isLabel l) = true :=
          List.any_eq_true.2 ⟨_, List.getElem_mem hlt, hp⟩
        have h3 : (!Q.any (·.isLabel l)) = true := h1
        rw [h2] at h3
        exact absurd h3 (by decide)
    rw [List.findIdx?_append, hnone, List.findIdx?_append, hk]
    simp [Nat.add_comm]

/-- The directives of a part of a part, whatever its labels are. -/
theorem HasAt.code_of {P Q pre X post : Program} {b : Nat} (h : HasAt P Q b)
    (e : Q = pre ++ (X ++ post)) (k : Nat) (d : Directive) (hd : X[k]? = some d) :
    P[b + pre.length + k]? = some d := by
  rw [Nat.add_assoc]
  refine h.code _ d ?_
  rw [e, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1]
  exact hd

/-! ## The registers -/

instance : LawfulBEq Reg64 where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl := by intro a; cases a <;> rfl

/-- The registers outside the list are the same in `g'` as in `g`. -/
@[expose] def Keeps (l : List Reg64) (g g' : Reg64s) : Prop :=
  ∀ r, r ∉ l → g'.get64 r = g.get64 r

theorem Keeps.refl (l : List Reg64) (g : Reg64s) : Keeps l g g := fun _ _ => rfl

theorem Keeps.trans {l : List Reg64} {g g' g'' : Reg64s} (h : Keeps l g g') (h' : Keeps l g' g'') :
    Keeps l g g'' := fun r hr => (h' r hr).trans (h r hr)

theorem Keeps.mono {l l' : List Reg64} {g g' : Reg64s} (h : Keeps l g g') (hl : l ⊆ l') :
    Keeps l' g g' := fun r hr => h r fun hm => hr (hl hm)

/-- One more register written. -/
theorem Keeps.set {l : List Reg64} {g g' : Reg64s} (h : Keeps l g g') {r : Reg64} (hr : r ∈ l)
    (v : BitVec 64) : Keeps l g (g'.set64 r v) := fun a ha => by
  have e : a ≠ r := fun e => ha (by rw [e]; exact hr)
  rw [get64_set64_ne _ _ e]; exact h a ha

/-- A register that is back at what it was need not be in the list. -/
theorem Keeps.restore {l : List Reg64} {g g' : Reg64s} {r : Reg64} (h : Keeps (r :: l) g g')
    (hr : g'.get64 r = g.get64 r) : Keeps l g g' := fun a ha => by
  by_cases e : a = r
  · rw [e]; exact hr
  · exact h a fun hm => (List.mem_cons.1 hm).elim e ha

/-- Closes a goal `Keeps l g g'` in which `g'` is `g` with registers of the list `l` written. -/
syntax "keeps_set" : tactic

macro_rules
  | `(tactic| keeps_set) =>
    `(tactic| first | exact Keeps.refl _ _ | (refine Keeps.set ?_ (by decide) _; keeps_set))

/-- Reads a register through the writes of registers. -/
syntax "reg_read" : tactic

macro_rules
  | `(tactic| reg_read) =>
    `(tactic| repeat (first | rw [get64_set64_self] | rw [get64_set64_ne _ _ (by decide)]))

/-! ## The stack -/

/-- The bytes `S'` have the length of `S` and the same quadwords from `k` on. -/
@[expose] def SameAbove (k : Nat) (S S' : List UInt8) : Prop :=
  S'.length = S.length ∧ ∀ j, k ≤ j → qwordAt S' j = qwordAt S j

theorem SameAbove.refl (k : Nat) (S : List UInt8) : SameAbove k S S := ⟨rfl, fun _ _ => rfl⟩

theorem SameAbove.trans {k : Nat} {S S' S'' : List UInt8} (h : SameAbove k S S')
    (h' : SameAbove k S' S'') : SameAbove k S S'' :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j hj).trans (h.2 j hj)⟩

theorem SameAbove.mono {k k' : Nat} {S S' : List UInt8} (h : SameAbove k S S') (hk : k ≤ k') :
    SameAbove k' S S' := ⟨h.1, fun j hj => h.2 j (Nat.le_trans hk hj)⟩

theorem SameAbove.set {k j : Nat} {S : List UInt8} (v : BitVec 64) (hj : 8 * j + 8 ≤ S.length)
    (hk : j < k) : SameAbove k S (setQword S j v) :=
  ⟨length_setQword v hj, fun i hi => qwordAt_setQword_ne v hj (by omega)⟩

end GoldilocksAsm
