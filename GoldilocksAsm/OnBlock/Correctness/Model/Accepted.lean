module

public import GoldilocksAsm.OnBlock.Correctness.Model.Adds

/-! # When the block procedure accepts

The procedure of the block handler decides in five steps whether it accepts the block argument,
before it writes anything (`OnBlock/Correctness/Model/Checks.lean`): the checks of the argument, the
scan of the blocks, the walk up the tree, the assertions of the state transition, and the room for
the attestations. This file puts the five together on the quadwords: `Accepts` says that all of them
pass, with the index of the block whose root is the `parent`, and `Rejects` says that one of them
fails. Nothing here depends on the machine.

The room is counted on the concrete state before anything is written, and the attestations are added
after the caches of the concrete state are updated (`cachedState`). The updates leave the
attestations of the concrete state as they were, so the room is still there (`room_cachedState`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The block procedure accepts the block argument `A` on the concrete state `B`, where the block at
index `i` of the concrete state is the one with the root `parent`: every step that decides
passes. -/
def Accepts (n : Nat) (A B : List UInt8) (i : Nat) : Prop :=
  ArgChecked n A B ∧ RootFresh A B ∧ ParentFound A B i ∧
  anc (tree B) (rootF B) (qwordAt A 2).toNat = true ∧ Asserted A B i ∧ Room A B

/-- The block procedure rejects the block argument `A` on the concrete state `B`: one of the steps
that decide fails. -/
def Rejects (n : Nat) (A B : List UInt8) : Prop :=
  ¬ ArgChecked n A B ∨ ¬ (RootFresh A B ∧ ∃ i, ParentFound A B i) ∨
  anc (tree B) (rootF B) (qwordAt A 2).toNat = false ∨
  (∃ i, ParentFound A B i ∧ ¬ Asserted A B i) ∨ ¬ Room A B

/-! ## The attestations of the concrete state under the updates of the caches -/

section
variable {n δt : Nat} {A B : List UInt8} {i : Nat}

/-- The item of the new block and the updates of the caches leave the attestations of the concrete
state and its number of blocks as they were. -/
theorem qwordAt_cachedState_of_lt (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (hj : j < 98) : qwordAt (cachedState n δt A B i) j = qwordAt B j := by
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  rw [qwordAt_cachedState_of_ne hB hc hv (by omega),
    qwordAt_justState_of_ne hB hc hv (by omega) (by omega) (by omega),
    qwordAt_eventState_of_lt hB hc hv (by omega)]

theorem attCount_cachedState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) :
    attCount (cachedState n δt A B i) = attCount B := by
  show (qwordAt _ 0).toNat = (qwordAt B 0).toNat
  rw [qwordAt_cachedState_of_lt hB hc hv (by omega)]

theorem attItem_cachedState (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {k : Nat}
    (hk : k < attCapacity) : attItem (cachedState n δt A B i) k = attItem B k := by
  have hac : attCapacity = 16 := rfl
  have h := fun (j : Nat) (hj : j < 98) =>
    qwordAt_cachedState_of_lt (n := n) (δt := δt) (A := A) (i := i) hB hc hv hj
  show itemAt _ (1 + 6 * k) = itemAt B (1 + 6 * k)
  unfold itemAt
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
    h _ (by omega)]

end

/-! ## Room on a concrete state with the same attestations -/

section
variable {A X B : List UInt8}

theorem newAt_congr (hc : attCount X = attCount B)
    (hi : ∀ k, k < attCount B → attItem X k = attItem B k)
    (k : Nat) : NewAt A X k ↔ NewAt A B k := by
  unfold NewAt
  rw [hc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => by rw [← hi j hj]; exact h1 j hj, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => by rw [hi j hj]; exact h1 j hj, h2⟩

theorem newCount_congr (hc : attCount X = attCount B)
    (hi : ∀ k, k < attCount B → attItem X k = attItem B k) :
    ∀ k, newCount A X k = newCount A B k
  | 0 => rfl
  | k + 1 => by
    show newCount A X k + (if NewAt A X k then 1 else 0) =
      newCount A B k + (if NewAt A B k then 1 else 0)
    rw [newCount_congr hc hi k]
    by_cases h : NewAt A B k
    · rw [ite_eq_left h, ite_eq_left ((newAt_congr hc hi k).2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((newAt_congr hc hi k).1 h'))]

end

/-- The room counted on the concrete state before anything is written is still there after the item
of the new block and the updates of the caches. -/
theorem room_cachedState {n δt : Nat} {A B : List UInt8} {i : Nat}
    (hB : 8 * stateQwords ≤ B.length) (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit)
    (hcB : attCount B ≤ attCapacity) (hr : Room A B) : Room A (cachedState n δt A B i) := by
  have hcnt := attCount_cachedState (n := n) (δt := δt) (A := A) (i := i) hB hc hv
  unfold Room
  rw [hcnt, newCount_congr hcnt
    (fun k hk => attItem_cachedState hB hc hv (Nat.lt_of_lt_of_le hk hcB))]
  exact hr

/-! ## The two cases are the only ones

In a tree in which no two blocks have the same `root` (`ParentsFirst`), one block at most has the
root `parent`, so the procedure rejects exactly when it does not accept. -/

/-- One block at most has the root `parent`. -/
theorem parentFound_unique {A B : List UInt8} (hw : ParentsFirst (tree B)) {i j : Nat}
    (hi : ParentFound A B i) (hj : ParentFound A B j) : i = j :=
  blockRoot_inj B (blockCount B) hw i j hi.1 hj.1 (by
    show (qwordAt B (blockAt i)).toNat = (qwordAt B (blockAt j)).toNat
    rw [hi.2, hj.2])

/-- **The procedure rejects exactly when it does not accept.** -/
theorem rejects_iff {n : Nat} {A B : List UInt8} (hw : ParentsFirst (tree B)) :
    Rejects n A B ↔ ¬ ∃ i, Accepts n A B i := by
  constructor
  · rintro h ⟨i, c, f, pf, an, as, r⟩
    rcases h with h | h | h | ⟨j, pj, h⟩ | h
    · exact h c
    · exact h ⟨f, i, pf⟩
    · rw [an] at h; exact absurd h (by decide)
    · rw [parentFound_unique hw pj pf] at h; exact h as
    · exact h r
  · intro h
    by_cases c : ArgChecked n A B
    · by_cases f : RootFresh A B ∧ ∃ i, ParentFound A B i
      · obtain ⟨f, i, pf⟩ := f
        by_cases an : anc (tree B) (rootF B) (qwordAt A 2).toNat = true
        · by_cases as : Asserted A B i
          · by_cases r : Room A B
            · exact absurd ⟨i, c, f, pf, an, as, r⟩ h
            · exact .inr (.inr (.inr (.inr r)))
          · exact .inr (.inr (.inr (.inl ⟨i, pf, as⟩)))
        · exact .inr (.inr (.inl (Bool.eq_false_iff.2 an)))
      · exact .inr (.inl f)
    · exact .inl c

/-! ## The attestations after those of the block are added -/

/-- **The items the procedure adds are the attestations `Store.addAtts` adds**: when the items of a
concrete state have abstract values, the abstract value of its attestations with the items of the
argument added while they fit is the list of its attestations with the attestations of the block
added (`addList`), and its items still have abstract values. -/
theorem atts_addItems {n : Nat} {A X : List UInt8} {a : BlockArg n} (hX : X.length = stateBytes)
    (hv : ∀ i, i < attCount X → (attItem X i).val.toNat < n) (hf : Fits A X)
    (hd : absArg n A = some a) (hc : argCount A ≤ blockAttCapacity) :
    atts n (addItems A X (argCount A)) = addList a.atts (atts n X) ∧
    ∀ i, i < attCount (addItems A X (argCount A)) →
      (attItem (addItems A X (argCount A)) i).val.toNat < n := by
  have hfa := (absArg_eq_some hd).2.2.2.2
  have hlen : a.atts.length = argCount A := by rw [length_atts_of_absArg hd]; omega
  have hlen' : (argItems A).length = argCount A := by rw [hfa.length_eq, hlen]
  have hget : ∀ k (hk : k < argCount A),
      absItem? n (argItem A k) = some (a.atts[k]'(by omega)) := by
    intro k hk
    have h := hfa.get (i := k) (by omega) (by omega)
    simpa only [argItems, List.get_eq_getElem, List.getElem_map, List.getElem_range] using h
  have key : ∀ k (hk : k ≤ argCount A),
      atts n (addItems A X k) = addList (a.atts.take k) (atts n X) ∧
      ∀ i, i < attCount (addItems A X k) → (attItem (addItems A X k) i).val.toNat < n := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp only [List.take_zero, addList, List.foldl_nil]; rfl, hv⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk' : k < a.atts.length := by omega
      have hx := hget k (by omega)
      have hl := length_addItems hX hf k (by omega)
      have hmem : HasItem (addItems A X k) (argItem A k) ↔
          a.atts[k] ∈ atts n (addItems A X k) := by
        simp only [atts, List.mem_filterMap, List.mem_range]
        constructor
        · rintro ⟨i, hi, hs⟩
          obtain ⟨b, hb⟩ := absItem?_of_lt (n := n) (ih2 i hi)
          exact ⟨i, hi, by rw [(sameItem_iff hx hb).1 hs]; exact hb⟩
        · rintro ⟨i, hi, e⟩
          exact ⟨i, hi, (sameItem_iff hx e).2 rfl⟩
      rw [← List.take_append_getElem hk', addList_concat, ← ih1]
      show atts n (addItem (addItems A X k) (argItem A k)) = _ ∧
        ∀ i, i < attCount (addItem (addItems A X k) (argItem A k)) →
          (attItem (addItem (addItems A X k) (argItem A k)) i).val.toNat < n
      by_cases hh : HasItem (addItems A X k) (argItem A k)
      · have e : addItem (addItems A X k) (argItem A k) = addItems A X k := ite_eq_left hh
        rw [e, ite_eq_left (hmem.1 hh)]
        exact ⟨rfl, ih2⟩
      · have e : addItem (addItems A X k) (argItem A k) =
            appendAtt (addItems A X k) (argItem A k).norm := ite_eq_right hh
        have hlt := hf k (by omega) hh
        rw [e, ite_eq_right (fun h => hh (hmem.2 h)),
          atts_appendAtt (argItem A k).norm hl hlt (by rw [absItem?_norm]; exact hx)]
        refine ⟨rfl, fun i hi => ?_⟩
        rw [attCount_appendAtt _ hl hlt] at hi
        by_cases h : i < attCount (addItems A X k)
        · rw [attItem_appendAtt_lt _ hl hlt h]; exact ih2 i h
        · have : i = attCount (addItems A X k) := by omega
          subst this
          rw [attItem_appendAtt_self _ hl hlt]
          show (argItem A k).val.toNat < n
          refine Nat.lt_of_not_le fun hge => ?_
          rw [absItem?_eq_none hge] at hx
          cases hx
  have := key (argCount A) (Nat.le_refl _)
  rwa [show a.atts.take (argCount A) = a.atts from hlen ▸ List.take_length] at this

end GoldilocksAsm
