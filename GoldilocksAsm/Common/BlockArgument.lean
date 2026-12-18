module

public import GoldilocksAsm.Common.ConcreteState.Basic

/-! # Block arguments and their abstraction function

A block argument is memory of `argQwords` quadwords (`Common/Layout.lean`): the `root` of a block,
its `parent`, its `slot`, its `proposer`, the number of attestations it carries, and
`blockAttCapacity` items of six quadwords. This file reads those quadwords as values of the abstract
specification (`BlockArg`, `absArg`), and proves when an argument has an abstract value and what it
is. Nothing here depends on the machine.

An argument does not have an abstract value exactly when its `proposer` is not below `n`, or the
`val` of one of the attestations it carries is not below `n` (`absArg_eq_none_iff`). The number of
attestations is a quadword of its own (`argCount`), and the argument has room for `blockAttCapacity`
items only: an argument whose number is greater carries more attestations than the capacity, and the
abstraction function reads the items it has room for. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The abstract value of a block argument -/

/-- The abstract value of a block argument: the `root`, `parent`, `slot`, `proposer` and
attestations of a block. -/
structure BlockArg (n : Nat) where
  /-- The root of the block. -/
  root : Nat
  /-- The root of its parent, if it has one. -/
  parent : Option Nat
  /-- The slot of the block. -/
  slot : Nat
  /-- The proposer of the block. -/
  proposer : Fin n
  /-- The attestations the block carries: its `fgPayload`. -/
  atts : List (FG.Att n)

/-- A block of the abstract specification has the fields of the abstract value of a block argument.
Its `input` and its AC payload are free. -/
def BlockArg.Of {P : Params} {ACP : Type} (a : BlockArg P.n) (blk : NodeBlock P ACP) : Prop :=
  blk.root = a.root ∧ blk.parent = a.parent ∧ blk.slot = a.slot ∧ blk.proposer = a.proposer ∧
  blk.fgPayload = a.atts

/-! ## Reading a block argument -/

/-- The size of a block argument in bytes. -/
def argBytes : Nat := 8 * argQwords

/-- The `root` of a block argument. -/
def argRoot (A : List UInt8) : Nat := (qwordAt A 0).toNat

/-- The `parent` of a block argument: none when the quadword that says whether there is one is
zero. -/
def argParent (A : List UInt8) : Option Nat :=
  if qwordAt A 1 = 0#64 then none else some (qwordAt A 2).toNat

/-- The `slot` of a block argument. -/
def argSlot (A : List UInt8) : Nat := (qwordAt A 3).toNat

/-- The `proposer` of a block argument, as a number. -/
def argProposer (A : List UInt8) : Nat := (qwordAt A 4).toNat

/-- The number of attestations a block argument says it carries. -/
def argCount (A : List UInt8) : Nat := (qwordAt A 5).toNat

/-- The item at index `i` of a block argument. -/
def argItem (A : List UInt8) (i : Nat) : Item := itemAt A (6 + 6 * i)

/-- The items of a block argument, from the first: as many as its number of attestations, and at
most `blockAttCapacity`. -/
def argItems (A : List UInt8) : List Item :=
  (List.range (min (argCount A) blockAttCapacity)).map (argItem A)

/-! ## The abstraction functions -/

/-- The abstraction function of a list of items: the attestations they stand for, in order. There is
none when one of the items does not have an abstract value. -/
def absItems? (n : Nat) : List Item → Option (List (FG.Att n))
  | [] => some []
  | w :: l =>
    match absItem? n w with
    | none => none
    | some a =>
      match absItems? n l with
      | none => none
      | some r => some (a :: r)

/-- The abstraction function of a block argument: the `root`, `parent`, `slot`, `proposer` and
attestations of a block. There is none when the `proposer` is not below `n`, or one of the items
does not have an abstract value. -/
def absArg (n : Nat) (A : List UInt8) : Option (BlockArg n) :=
  if h : argProposer A < n then
    (absItems? n (argItems A)).map fun l =>
      { root := argRoot A, parent := argParent A, slot := argSlot A,
        proposer := ⟨argProposer A, h⟩, atts := l }
  else none

/-! ## When a list of items has an abstract value -/

/-- A list of items does not have an abstract value exactly when the `val` of one of them is not
below `n`. -/
theorem absItems?_eq_none_iff {n : Nat} :
    ∀ l : List Item, absItems? n l = none ↔ ∃ w ∈ l, n ≤ w.val.toNat
  | [] => by
    simp only [absItems?, reduceCtorEq, List.not_mem_nil, false_and, exists_false]
  | w :: l => by
    have ih := absItems?_eq_none_iff (n := n) l
    by_cases hv : w.val.toNat < n
    · obtain ⟨a, ha⟩ := absItem?_of_lt hv
      cases hr : absItems? n l with
      | none =>
        obtain ⟨x, hx, hxn⟩ := ih.1 hr
        simp only [absItems?, ha, hr, true_iff]
        exact ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
      | some r =>
        simp only [absItems?, ha, hr, reduceCtorEq, false_iff]
        rintro ⟨x, hx, hxn⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have h := ih.2 ⟨x, hx, hxn⟩
          rw [hr] at h
          exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
    · have hd : absItem? n w = none := absItem?_eq_none (by omega)
      simp only [absItems?, hd, true_iff]
      exact ⟨w, List.mem_cons_self, by omega⟩

/-- The abstract value of a list of items has, item by item, the abstract value of the item. -/
theorem absItems?_eq_some {n : Nat} :
    ∀ (l : List Item) (r : List (FG.Att n)), absItems? n l = some r →
      List.Forall₂ (fun w a => absItem? n w = some a) l r
  | [], r, h => by
    simp only [absItems?, Option.some.injEq] at h
    subst h
    exact .nil
  | w :: l, r, h => by
    cases ha : absItem? n w with
    | none => simp only [absItems?, ha, reduceCtorEq] at h
    | some a =>
      cases hr : absItems? n l with
      | none => simp only [absItems?, ha, hr, reduceCtorEq] at h
      | some r' =>
        simp only [absItems?, ha, hr, Option.some.injEq] at h
        subst h
        exact .cons ha (absItems?_eq_some l r' hr)

/-! ## When a block argument has an abstract value -/

/-- **A block argument does not have an abstract value exactly when** its `proposer` is not below
`n`, or the `val` of one of the attestations it carries is not below `n`. -/
theorem absArg_eq_none_iff {n : Nat} (A : List UInt8) :
    absArg n A = none ↔
      (n ≤ argProposer A ∨
       ∃ i, i < argCount A ∧ i < blockAttCapacity ∧ n ≤ (argItem A i).val.toNat) := by
  have hi : (∃ w ∈ argItems A, n ≤ w.val.toNat) ↔
      ∃ i, i < argCount A ∧ i < blockAttCapacity ∧ n ≤ (argItem A i).val.toNat := by
    constructor
    · rintro ⟨w, hw, hn⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      have := List.mem_range.1 hi
      exact ⟨i, by omega, by omega, hn⟩
    · rintro ⟨i, h1, h2, hn⟩
      exact ⟨argItem A i, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, hn⟩
  unfold absArg
  by_cases hp : argProposer A < n
  · simp only [hp, ↓reduceDIte, Option.map_eq_none_iff, absItems?_eq_none_iff, hi]
    constructor
    · exact fun h => .inr h
    · rintro (h | h)
      · omega
      · exact h
  · simp only [hp, ↓reduceDIte, true_iff]
    exact .inl (by omega)

/-- **The abstract value of a block argument**: the `root`, `parent`, `slot` and `proposer` it
holds, and, item by item, the abstract values of its items. -/
theorem absArg_eq_some {n : Nat} {A : List UInt8} {a : BlockArg n} (h : absArg n A = some a) :
    a.root = argRoot A ∧ a.parent = argParent A ∧ a.slot = argSlot A ∧
    a.proposer.val = argProposer A ∧
    List.Forall₂ (fun w x => absItem? n w = some x) (argItems A) a.atts := by
  unfold absArg at h
  by_cases hp : argProposer A < n
  · simp only [hp, ↓reduceDIte, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, absItems?_eq_some _ _ hl⟩
  · simp only [hp, ↓reduceDIte, reduceCtorEq] at h

/-- The abstract value of a block argument carries as many attestations as the argument says, and at
most `blockAttCapacity`. -/
theorem length_atts_of_absArg {n : Nat} {A : List UInt8} {a : BlockArg n}
    (h : absArg n A = some a) : a.atts.length = min (argCount A) blockAttCapacity := by
  have hf := (absArg_eq_some h).2.2.2.2
  rw [← hf.length_eq, argItems, List.length_map, List.length_range]

end GoldilocksAsm
