module

public import GoldilocksAsm.OnBlock.Correctness.Model.Accepted

/-! # The concrete state after a block is accepted

`acceptedState` (`OnBlock/Correctness/Model/Adds.lean`) is the concrete state the block procedure
leaves when it accepts. This file reads it back, for everything but the chain state of the new
block: its attestations are those of the concrete state with the attestations of the block added
(`atts_acceptedState`), it has one more block (`blockCount_acceptedState`), the blocks it had are as
they were (`blocks_acceptedState`), the new block has the `root` and the `parent` of the argument
(`tree_acceptedState`), the tree stays well formed (`parentsFirst_acceptedState`), and `hmax`, `J`,
`hj` and `F` are those the block handler on abstract values computes from the chain state of the new
block (`caches_acceptedState`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## What the checks give -/

section
variable {n : Nat} {A B : List UInt8}

/-- The `val` of each attestation of a checked argument is below the limit of validators. -/
theorem vals_of_argChecked (hN : n ≤ validatorLimit) (h : ArgChecked n A B) :
    ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit :=
  fun k hk => Nat.lt_of_lt_of_le (h.2.2.2.2 k hk) hN

/-- A checked argument has an abstract value. -/
theorem absArg_of_argChecked (h : ArgChecked n A B) : ∃ a, absArg n A = some a := by
  cases hd : absArg n A with
  | none => exact absurd h ((not_argChecked_iff A B).2 (.inr (.inl hd)))
  | some a => exact ⟨a, rfl⟩

end

/-! ## The quadwords of the concrete state after the caches -/

section
variable {n δt : Nat} {A B : List UInt8} {i : Nat}

/-- The item of the new block and the updates of the caches leave every quadword before the item
as it was, but for the caches. -/
theorem qwordAt_cachedState_old (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {j : Nat}
    (hj : j < blockAt (blockCount B)) (h : j < 98 ∨ 101 < j) :
    qwordAt (cachedState n δt A B i) j = qwordAt B j := by
  rw [qwordAt_cachedState_of_ne hB hc hv (by omega),
    qwordAt_justState_of_ne hB hc hv (by omega) (by omega) (by omega),
    qwordAt_eventState_of_lt hB hc hv hj]

/-- The three quadwords before the chain state of the new block are as `startState` wrote them. -/
theorem qwordAt_cachedState_head (hB : 8 * stateQwords ≤ B.length)
    (hc : blockCount B < blockCapacity)
    (hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit) {d : Nat}
    (hd : d < 3) :
    qwordAt (cachedState n δt A B i) (blockAt (blockCount B) + d) =
      qwordAt (startState A B i) (blockAt (blockCount B) + d) := by
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have h1 : chainQwords = 49164 := rfl
  have h2 : stateQwords = 788864 := rfl
  have h3 : blockCapacity = 16 := rfl
  have ls := length_startState (A := A) (i := i) hB hc
  have lm : (setQword (setQword (startState A B i) (blockAt (blockCount B) + 3) (qwordAt A 0))
      (blockAt (blockCount B) + 4) (qwordAt A 3)).length = B.length := by
    rw [length_setQword _ (by rw [length_setQword _ (by omega), ls]; omega),
      length_setQword _ (by omega), ls]
  rw [qwordAt_cachedState_of_ne hB hc hv (by omega),
    qwordAt_justState_of_ne hB hc hv (by omega) (by omega) (by omega), eventState,
    qwordAt_eventChain_of_lt (by rw [length_finalState hB hc hv]; omega) (by omega), finalState,
    qwordAt_finalChain_of_ne (by rw [length_voteState hB hc hv]; omega) (by omega) (by omega)
      (by omega), voteState,
    qwordAt_voteItems_of_lt hv (by rw [lm]; omega) (by omega),
    qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega), ls]; omega) (by omega),
    qwordAt_setQword_ne _ (by omega) (by omega)]

end

/-! ## Adding items keeps the stored form -/

/-- A concrete state whose items are in the stored form has its items in the stored form after the
items of the argument are added. -/
theorem norm_addItems {A X : List UInt8} (hX : X.length = stateBytes)
    (hs : ∀ i, i < attCount X → (attItem X i).norm = attItem X i) (hf : Fits A X) :
    ∀ k, k ≤ argCount A → ∀ i, i < attCount (addItems A X k) →
      (attItem (addItems A X k) i).norm = attItem (addItems A X k) i
  | 0, _ => hs
  | k + 1, hk => by
    have ih := norm_addItems hX hs hf k (by omega)
    have hl := length_addItems hX hf k (by omega)
    show ∀ i, i < attCount (addItem (addItems A X k) (argItem A k)) →
      (attItem (addItem (addItems A X k) (argItem A k)) i).norm =
        attItem (addItem (addItems A X k) (argItem A k)) i
    by_cases hh : HasItem (addItems A X k) (argItem A k)
    · have e : addItem (addItems A X k) (argItem A k) = addItems A X k := ite_eq_left hh
      rw [e]; exact ih
    · have e : addItem (addItems A X k) (argItem A k) =
          appendAtt (addItems A X k) (argItem A k).norm := ite_eq_right hh
      have hlt := hf k (by omega) hh
      rw [e]
      intro i hi
      rw [attCount_appendAtt _ hl hlt] at hi
      by_cases h : i < attCount (addItems A X k)
      · rw [attItem_appendAtt_lt _ hl hlt h]; exact ih i h
      · have : i = attCount (addItems A X k) := by omega
        subst this
        rw [attItem_appendAtt_self _ hl hlt, norm_norm]

/-! ## Raising the number of blocks -/

section
variable {Y : List UInt8}

theorem qwordAt_raiseBlocks_of_ne (hY : Y.length = stateBytes) {j : Nat} (hj : j ≠ attQwords) :
    qwordAt (raiseBlocks Y) j = qwordAt Y j := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attQwords = 97 := rfl
  rw [raiseBlocks, qwordAt_setQword_ne _ (by omega) hj]

theorem attCount_raiseBlocks (hY : Y.length = stateBytes) : attCount (raiseBlocks Y) =
    attCount Y := by
  have h2 : attQwords = 97 := rfl
  show (qwordAt _ 0).toNat = (qwordAt Y 0).toNat
  rw [qwordAt_raiseBlocks_of_ne hY (by omega)]

theorem attItem_raiseBlocks (hY : Y.length = stateBytes) {k : Nat} (hk : k < attCapacity) :
    attItem (raiseBlocks Y) k = attItem Y k := by
  have h2 : attQwords = 97 := rfl
  have h3 : attCapacity = 16 := rfl
  exact itemAt_congr fun d hd => qwordAt_raiseBlocks_of_ne hY (by omega)

theorem atts_raiseBlocks {n : Nat} (hY : Y.length = stateBytes) (hc : attCount Y ≤ attCapacity) :
    atts n (raiseBlocks Y) = atts n Y := by
  unfold atts
  rw [attCount_raiseBlocks hY]
  refine List.filterMap_congr fun k hk => ?_
  rw [attItem_raiseBlocks hY (Nat.lt_of_lt_of_le (List.mem_range.1 hk) hc)]

theorem blockCount_raiseBlocks (hY : Y.length = stateBytes) (hc : blockCount Y < blockCapacity) :
    blockCount (raiseBlocks Y) = blockCount Y + 1 := by
  have h1 : stateBytes = 6310912 := rfl
  have h2 : attQwords = 97 := rfl
  have h3 : blockCapacity = 16 := rfl
  have hc' : (qwordAt Y attQwords).toNat < 16 := by rw [← h3]; exact hc
  show (qwordAt (raiseBlocks Y) attQwords).toNat = (qwordAt Y attQwords).toNat + 1
  rw [raiseBlocks, qwordAt_setQword_self _ (by omega), BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end

/-! ## The concrete state after a block is accepted -/

section
variable {n δt : Nat} {A B : List UInt8} {i : Nat}

/-- The quadwords after the number of blocks are as the caches left them: adding attestations
and raising the number of blocks do not reach them. -/
theorem qwordAt_acceptedState_of_lt (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) {j : Nat} (hj : attQwords < j) :
    qwordAt (acceptedState n δt A B i) j = qwordAt (cachedState n δt A B i) j := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have hX : (cachedState n δt A B i).length = stateBytes := by
    rw [length_cachedState hB' hc hv, hB]
  have hf := fits_of_room hX (room_cachedState (n := n) (δt := δt) (i := i) hB' hc hv
    hcB h.2.2.2.2.2)
  rw [acceptedState,
    qwordAt_raiseBlocks_of_ne (length_addItems hX hf _ (Nat.le_refl _)) (by omega),
    qwordAt_of_rest (rest_addItems hX hf _ (Nat.le_refl _)) (by omega)]

/-- **The attestations after a block is accepted** are those of the concrete state with the
attestations of the block added, as `Store.addAtts` adds them; they are within the capacity, and
each item has its `val` below `n` and is in the stored form. -/
theorem atts_acceptedState {a : BlockArg n} (hN : n ≤ validatorLimit)
    (hB : B.length = stateBytes) (hI : Inv n B) (h : Accepts n A B i)
    (hd : absArg n A = some a) :
    atts n (acceptedState n δt A B i) = addList a.atts (atts n B) ∧
    attCount (acceptedState n δt A B i) ≤ attCapacity ∧
    ∀ k, k < attCount (acceptedState n δt A B i) →
      (attItem (acceptedState n δt A B i) k).val.toNat < n ∧
      (attItem (acceptedState n δt A B i) k).norm = attItem (acceptedState n δt A B i) k := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have hX : (cachedState n δt A B i).length = stateBytes := by
    rw [length_cachedState hB' hc hv, hB]
  have hcnt := attCount_cachedState (n := n) (δt := δt) (A := A) (i := i) hB' hc hv
  have hitem : ∀ k, k < attCount B → attItem (cachedState n δt A B i) k = attItem B k := fun k hk =>
    attItem_cachedState hB' hc hv (Nat.lt_of_lt_of_le hk hI.attCount_le)
  have hf := fits_of_room hX (room_cachedState (n := n) (δt := δt) (i := i) hB' hc hv
    hI.attCount_le h.2.2.2.2.2)
  have hY := length_addItems hX hf _ (Nat.le_refl _)
  have hcY := attCount_addItems_le hX (by rw [hcnt]; exact hI.attCount_le) hf _ (Nat.le_refl _)
  have hatts : atts n (cachedState n δt A B i) = atts n B := by
    unfold atts
    rw [hcnt]
    exact List.filterMap_congr fun k hk => by rw [hitem k (List.mem_range.1 hk)]
  obtain ⟨e1, e2⟩ := atts_addItems hX
    (fun k hk => by rw [hcnt] at hk; rw [hitem k hk]; exact (hI.items k hk).1) hf hd h.1.1
  have e3 := norm_addItems hX
    (fun k hk => by rw [hcnt] at hk; rw [hitem k hk]; exact (hI.items k hk).2) hf _ (Nat.le_refl _)
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · rw [acceptedState, atts_raiseBlocks hY hcY, e1, hatts]
  · rw [acceptedState, attCount_raiseBlocks hY]; exact hcY
  · rw [acceptedState, attCount_raiseBlocks hY] at hk
    rw [acceptedState, attItem_raiseBlocks hY (Nat.lt_of_lt_of_le hk hcY)]
    exact ⟨e2 k hk, e3 k hk⟩

/-- **The concrete state has one more block after a block is accepted.** -/
theorem blockCount_acceptedState (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) :
    blockCount (acceptedState n δt A B i) = blockCount B + 1 := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have hX : (cachedState n δt A B i).length = stateBytes := by
    rw [length_cachedState hB' hc hv, hB]
  have hf := fits_of_room hX (room_cachedState (n := n) (δt := δt) (i := i) hB' hc hv
    hcB h.2.2.2.2.2)
  have hY := length_addItems hX hf _ (Nat.le_refl _)
  have e : blockCount (addItems A (cachedState n δt A B i) (argCount A)) = blockCount B := by
    rw [blockCount_of_rest (rest_addItems hX hf _ (Nat.le_refl _))]
    show (qwordAt _ attQwords).toNat = (qwordAt B attQwords).toNat
    rw [qwordAt_cachedState_of_lt hB' hc hv (show attQwords < 98 by decide)]
  rw [acceptedState, blockCount_raiseBlocks hY (by rw [e]; exact hc), e]

/-- A quadword of a block the concrete state had is as it was. -/
theorem qwordAt_acceptedState_old (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) {j : Nat} (h1 : 101 < j)
    (h2 : j < blockAt (blockCount B)) :
    qwordAt (acceptedState n δt A B i) j = qwordAt B j := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have ha : attQwords = 97 := rfl
  rw [qwordAt_acceptedState_of_lt hN hB hcB h (by omega),
    qwordAt_cachedState_old hB' h.1.2.2.2.1 (vals_of_argChecked hN h.1) h2 (.inr h1)]

/-- The `root` of a block the concrete state had is as it was. -/
theorem blockRoot_acceptedState (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) {k : Nat} (hk : k < blockCount B) :
    blockRoot (acceptedState n δt A B i) k = blockRoot B k := by
  have e : ∀ m, blockAt m = 102 + 49167 * m := fun _ => rfl
  have ek := e k
  have ec := e (blockCount B)
  unfold blockRoot
  rw [qwordAt_acceptedState_old hN hB hcB h (by omega) (by omega)]

/-- The `parent` of a block the concrete state had is as it was. -/
theorem blockParent_acceptedState (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) {k : Nat} (hk : k < blockCount B) :
    blockParent (acceptedState n δt A B i) k = blockParent B k := by
  have e : ∀ m, blockAt m = 102 + 49167 * m := fun _ => rfl
  have ek := e k
  have ec := e (blockCount B)
  unfold blockParent
  rw [qwordAt_acceptedState_old hN hB hcB h (by omega) (by omega),
    qwordAt_acceptedState_old hN hB hcB h (by omega) (by omega)]

/-- The new block has the `root` of the argument. -/
theorem blockRoot_acceptedState_new (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) :
    blockRoot (acceptedState n δt A B i) (blockCount B) = argRoot A := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have ha : attQwords = 97 := rfl
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have h0 := qwordAt_cachedState_head (n := n) (δt := δt) (i := i) hB' hc hv (d := 0) (by omega)
  rw [Nat.add_zero] at h0
  unfold blockRoot argRoot
  rw [qwordAt_acceptedState_of_lt hN hB hcB h (by omega), h0, qwordAt_startState_root hB' hc]

/-- The new block has the `parent` of the argument. -/
theorem blockParent_acceptedState_new (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) :
    blockParent (acceptedState n δt A B i) (blockCount B) = some (qwordAt A 2).toNat := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have e : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have ha : attQwords = 97 := rfl
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have h1 : qwordAt (acceptedState n δt A B i) (blockAt (blockCount B) + 1) = 1#64 := by
    rw [qwordAt_acceptedState_of_lt hN hB hcB h (by omega),
      qwordAt_cachedState_head hB' hc hv (by omega), qwordAt_startState_has hB' hc]
  have h2 : qwordAt (acceptedState n δt A B i) (blockAt (blockCount B) + 2) = qwordAt A 2 := by
    rw [qwordAt_acceptedState_of_lt hN hB hcB h (by omega),
      qwordAt_cachedState_head hB' hc hv (by omega), qwordAt_startState_parent hB' hc]
  unfold blockParent
  rw [h1, h2]
  exact ite_eq_right (by decide)

/-- **The tree after a block is accepted** is the tree of the concrete state with the new block,
which has the `root` and the `parent` of the argument, on top. -/
theorem tree_acceptedState (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) :
    tree (acceptedState n δt A B i) = (argRoot A, some (qwordAt A 2).toNat) :: tree B := by
  have hold : treeTo (acceptedState n δt A B i) (blockCount B) = tree B := by
    unfold treeTo tree
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.1 hk
    rw [blockRoot_acceptedState hN hB hcB h hk', blockParent_acceptedState hN hB hcB h hk']
  rw [← treeTo_blockCount, blockCount_acceptedState hN hB hcB h, treeTo_succ,
    blockRoot_acceptedState_new hN hB hcB h, blockParent_acceptedState_new hN hB hcB h, hold]

/-- After a block is accepted, the number of blocks is within the capacity, and in the tree no two
blocks have the same `root` and the `parent` of each block is the `root` of an older one. -/
theorem parentsFirst_acceptedState (hN : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hI : Inv n B) (h : Accepts n A B i) :
    blockCount (acceptedState n δt A B i) ≤ blockCapacity ∧
      ParentsFirst (tree (acceptedState n δt A B i)) := by
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [blockCount_acceptedState hN hB hI.attCount_le h]; exact hc
  · rw [tree_acceptedState hN hB hI.attCount_le h]
    refine ⟨(rootFresh_iff A B).1 h.2.1, fun q hq => ?_, hI.parentsFirst⟩
    cases hq
    exact (parentFound_iff A B).1 ⟨i, h.2.2.1⟩

end

/-! ## The chain states of the blocks the concrete state had -/

/-- The set of validators reads only its own quadwords. -/
theorem bitSet_congr {n : Nat} {X Y : List UInt8} {j : Nat} (hN : n ≤ validatorLimit)
    (h : ∀ d, d < setQwords → qwordAt X (j + d) = qwordAt Y (j + d)) :
    bitSet n X j = bitSet n Y j := by
  have h1 : validatorLimit = 1048576 := rfl
  have h2 : setQwords = 16384 := rfl
  unfold bitSet
  refine Finset.filter_congr fun v _ => ?_
  have := v.isLt
  rw [h (v.val / 64) (by omega)]

/-- The chain state reads only its own quadwords. -/
theorem chainAt_congr {n : Nat} {X Y : List UInt8} {c : Nat} (hN : n ≤ validatorLimit)
    (h : ∀ d, d < chainQwords → qwordAt X (c + d) = qwordAt Y (c + d)) :
    chainAt n X c = chainAt n Y c := by
  have h1 : chainQwords = 49164 := rfl
  have h2 : setQwords = 16384 := rfl
  have q : ∀ d, d < 12 → qwordAt X (c + d) = qwordAt Y (c + d) := fun d hd => h d (by omega)
  have q0 : qwordAt X c = qwordAt Y c := h 0 (by omega)
  have b0 : bitSet n X (c + 12) = bitSet n Y (c + 12) :=
    bitSet_congr hN fun d hd => by rw [Nat.add_assoc]; exact h _ (by omega)
  have b1 : bitSet n X (c + 12 + setQwords) = bitSet n Y (c + 12 + setQwords) :=
    bitSet_congr hN fun d hd => by rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega)
  have b2 : bitSet n X (c + 12 + 2 * setQwords) = bitSet n Y (c + 12 + 2 * setQwords) :=
    bitSet_congr hN fun d hd => by rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega)
  simp only [chainAt, q0, q 1 (by omega), q 2 (by omega), q 3 (by omega), q 4 (by omega),
    q 5 (by omega), q 6 (by omega), q 7 (by omega), q 8 (by omega), q 9 (by omega),
    q 10 (by omega), q 11 (by omega), b0, b1, b2]

/-- The chain state of a block the concrete state had is as it was. -/
theorem blockChain_acceptedState {n δt : Nat} {A B : List UInt8} {i : Nat}
    (hN : n ≤ validatorLimit) (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity)
    (h : Accepts n A B i) {k : Nat} (hk : k < blockCount B) :
    blockChain n (acceptedState n δt A B i) k = blockChain n B k := by
  have e : ∀ m, blockAt m = 102 + 49167 * m := fun _ => rfl
  have ek := e k
  have ec := e (blockCount B)
  have h1 : chainQwords = 49164 := rfl
  exact chainAt_congr hN fun d hd =>
    qwordAt_acceptedState_old hN hB hcB h (by omega) (by omega)

/-- **The blocks after a block is accepted**, in the abstract value of the concrete state: those it
had, and then the new block with the `root` and the `parent` of the argument. -/
theorem blocks_acceptedState {n δt : Nat} {A B : List UInt8} {i : Nat}
    (hN : n ≤ validatorLimit) (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity)
    (h : Accepts n A B i) :
    (absValue n (acceptedState n δt A B i)).blocks =
      (absValue n B).blocks ++ [(argRoot A, some (qwordAt A 2).toNat,
        blockChain n (acceptedState n δt A B i) (blockCount B))] := by
  show (List.range (blockCount (acceptedState n δt A B i))).map _ = _
  rw [blockCount_acceptedState hN hB hcB h, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, blockRoot_acceptedState_new hN hB hcB h,
    blockParent_acceptedState_new hN hB hcB h]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.1 hk
  rw [blockRoot_acceptedState hN hB hcB h hk', blockParent_acceptedState hN hB hcB h hk',
    blockChain_acceptedState hN hB hcB h hk']

/-! ## The caches after a block is accepted

The procedure updates `hmax`, then `J` and `hj`, then `F` of the concrete state, from the chain
state of the new block and the tree with the new block (`raiseMax`, `takeJ`, `moveF`). Read back on
the concrete state after the block is accepted, these are `max`, `newJ` and `newF` of
`OnBlock/Executable.lean`.
-/

/-- The tree of the first blocks reads only the quadwords of the blocks. -/
theorem treeTo_congr {X Y : List UInt8} (h : ∀ j, 101 < j → qwordAt X j = qwordAt Y j) (k : Nat) :
    treeTo X k = treeTo Y k := by
  have e : ∀ m, blockAt m = 102 + 49167 * m := fun _ => rfl
  unfold treeTo
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have em := e m
  unfold blockRoot blockParent
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]

/-- **The caches after a block is accepted**: `hmax` is the greater of `hmax` of the concrete state
and the height of the chain state of the new block; `J` and `hj` are `newJ`, and `F` is `newF`, of
the tree with the new block and of that chain state. -/
theorem caches_acceptedState {n δt : Nat} {A B : List UInt8} {i : Nat}
    (hN : n ≤ validatorLimit) (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity)
    (h : Accepts n A B i) :
    heightMax (acceptedState n δt A B i) =
      max (heightMax B) (blockChain n (acceptedState n δt A B i) (blockCount B)).h ∧
    (rootJ (acceptedState n δt A B i), heightJ (acceptedState n δt A B i)) =
      newJ (tree (acceptedState n δt A B i)) (rootF B) (rootJ B) (heightJ B)
        (blockChain n (acceptedState n δt A B i) (blockCount B)).J
        (blockChain n (acceptedState n δt A B i) (blockCount B)).hj ∧
    rootF (acceptedState n δt A B i) =
      newF (tree (acceptedState n δt A B i))
        ((absValue n (acceptedState n δt A B i)).blocks.map fun e => (e.1, e.2.2.h))
        (rootF B) (rootJ (acceptedState n δt A B i)) (heightJ (acceptedState n δt A B i))
        (heightMax (acceptedState n δt A B i))
        (blockChain n (acceptedState n δt A B i) (blockCount B)).F := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have eI : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have ha : attQwords = 97 := rfl
  have hr : stateQwords = 788864 := rfl
  have hbc := blockCount_acceptedState (δt := δt) hN hB hcB h
  have htree : tree (acceptedState n δt A B i) =
      treeTo (acceptedState n δt A B i) (blockCount B + 1) := by
    rw [← treeTo_blockCount, hbc]
  have hacc : ∀ j, attQwords < j →
      qwordAt (acceptedState n δt A B i) j = qwordAt (cachedState n δt A B i) j :=
    fun j hj => qwordAt_acceptedState_of_lt hN hB hcB h hj
  obtain ⟨X, hX⟩ : ∃ X, X = acceptedState n δt A B i := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = eventState n δt A B i := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = raiseMax E (blockAt (blockCount B)) := ⟨_, rfl⟩
  obtain ⟨Jb, hJ⟩ : ∃ Jb, Jb = takeJ M (blockCount B + 1) (blockAt (blockCount B)) := ⟨_, rfl⟩
  have hC : cachedState n δt A B i = moveF Jb (blockCount B + 1) (blockAt (blockCount B)) := by
    rw [hJ, hM, hE]; rfl
  rw [← hX] at hacc htree hbc ⊢
  rw [hC] at hacc
  have lE : E.length = B.length := by rw [hE]; exact length_eventState hB' hc hv
  have lM : M.length = B.length := by rw [hM, length_raiseMax (by omega), lE]
  have lJ : Jb.length = B.length := by rw [hJ, length_takeJ (by omega), lM]
  have qE : ∀ j, j < blockAt (blockCount B) → qwordAt E j = qwordAt B j := fun j hj => by
    rw [hE]; exact qwordAt_eventState_of_lt hB' hc hv hj
  have qM : ∀ j, j ≠ 101 → qwordAt M j = qwordAt E j := fun j hj => by
    rw [hM]; exact qwordAt_raiseMax_of_ne (by omega) hj
  have qJ : ∀ j, j ≠ 99 → j ≠ 100 → qwordAt Jb j = qwordAt M j := fun j h1 h2 => by
    rw [hJ]; exact qwordAt_takeJ_of_ne (by omega) h1 h2
  have xJ : ∀ j, 98 < j → qwordAt X j = qwordAt Jb j := fun j hj => by
    rw [hacc j (by omega), qwordAt_moveF_of_ne (by omega) (by omega)]
  have xM : ∀ j, 101 < j → qwordAt X j = qwordAt M j := fun j hj => by
    rw [xJ j (by omega), qJ j (by omega) (by omega)]
  have tJ : treeTo Jb (blockCount B + 1) = tree X := by
    rw [htree]; exact treeTo_congr (fun j hj => (xJ j (by omega)).symm) _
  have tM : treeTo M (blockCount B + 1) = tree X := by
    rw [htree]; exact treeTo_congr (fun j hj => (xM j hj).symm) _
  have m98 : qwordAt M 98 = qwordAt B 98 := by rw [qM 98 (by omega), qE 98 (by omega)]
  have m99 : qwordAt M 99 = qwordAt B 99 := by rw [qM 99 (by omega), qE 99 (by omega)]
  have m100 : qwordAt M 100 = qwordAt B 100 := by rw [qM 100 (by omega), qE 100 (by omega)]
  have hmax : (qwordAt M 101).toNat =
      max (qwordAt E 101).toNat (qwordAt E (blockAt (blockCount B) + 5)).toNat := by
    rw [hM, raiseMax]
    split
    · rw [qwordAt_setQword_self _ (by omega)]; omega
    · omega
  have r1 : rootJ X = (qwordAt Jb 99).toNat := by
    show (qwordAt X 99).toNat = _
    rw [xJ 99 (by omega)]
  have r2 : heightJ X = (qwordAt Jb 100).toNat := by
    show (qwordAt X 100).toNat = _
    rw [xJ 100 (by omega)]
  have r3 : heightMax X = (qwordAt Jb 101).toNat := by
    show (qwordAt X 101).toNat = _
    rw [xJ 101 (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · show (qwordAt X 101).toNat =
      max (qwordAt B 101).toNat (qwordAt X (blockAt (blockCount B) + 3 + 2)).toNat
    rw [xJ 101 (by omega), qJ 101 (by omega) (by omega), hmax, qE 101 (by omega),
      show blockAt (blockCount B) + 3 + 2 = blockAt (blockCount B) + 5 by omega,
      xM _ (by omega), qM _ (by omega)]
  · have s1 : (blockChain n X (blockCount B)).J =
        (qwordAt M (blockAt (blockCount B) + 8)).toNat := by
      show (qwordAt X (blockAt (blockCount B) + 3 + 5)).toNat = _
      rw [show blockAt (blockCount B) + 3 + 5 = blockAt (blockCount B) + 8 by omega,
        xM _ (by omega)]
    have s2 : (blockChain n X (blockCount B)).hj =
        (qwordAt M (blockAt (blockCount B) + 9)).toNat := by
      show (qwordAt X (blockAt (blockCount B) + 3 + 6)).toNat = _
      rw [show blockAt (blockCount B) + 3 + 6 = blockAt (blockCount B) + 9 by omega,
        xM _ (by omega)]
    have b98 : rootF B = (qwordAt M 98).toNat := by
      show (qwordAt B 98).toNat = _
      rw [m98]
    have b99 : rootJ B = (qwordAt M 99).toNat := by
      show (qwordAt B 99).toNat = _
      rw [m99]
    have b100 : heightJ B = (qwordAt M 100).toNat := by
      show (qwordAt B 100).toNat = _
      rw [m100]
    rw [r1, r2, s1, s2, b98, b99, b100, ← tM]
    unfold newJ
    by_cases ht : TakesJ M (blockCount B + 1) (blockAt (blockCount B))
    · have e99 : qwordAt Jb 99 = qwordAt M (blockAt (blockCount B) + 8) := by
        rw [hJ, takeJ, ite_eq_left ht,
          qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) (by omega),
          qwordAt_setQword_self _ (by omega)]
      have e100 : qwordAt Jb 100 = qwordAt M (blockAt (blockCount B) + 9) := by
        rw [hJ, takeJ, ite_eq_left ht,
          qwordAt_setQword_self _ (by rw [length_setQword _ (by omega)]; omega)]
      rw [e99, e100]
      split
      · rfl
      · next hn =>
        exact absurd ⟨ht.2, ht.1.imp id fun x => ⟨congrArg BitVec.toNat x.1, x.2⟩⟩ hn
    · have e99 : qwordAt Jb 99 = qwordAt M 99 := by rw [hJ, takeJ, ite_eq_right ht]
      have e100 : qwordAt Jb 100 = qwordAt M 100 := by rw [hJ, takeJ, ite_eq_right ht]
      rw [e99, e100]
      split
      · next hp =>
        exact absurd ⟨hp.2.imp id fun x => ⟨BitVec.eq_of_toNat_eq x.1, x.2⟩, hp.1⟩ ht
      · rfl
  · have f0 : rootF X =
        (qwordAt (moveF Jb (blockCount B + 1) (blockAt (blockCount B))) 98).toNat := by
      show (qwordAt X 98).toNat = _
      rw [hacc 98 (by omega)]
    have j98 : rootF B = (qwordAt Jb 98).toNat := by
      show (qwordAt B 98).toNat = _
      rw [qJ 98 (by omega) (by omega), m98]
    have s3 : (blockChain n X (blockCount B)).F =
        (qwordAt Jb (blockAt (blockCount B) + 10)).toNat := by
      show (qwordAt X (blockAt (blockCount B) + 3 + 7)).toNat = _
      rw [show blockAt (blockCount B) + 3 + 7 = blockAt (blockCount B) + 10 by omega,
        xJ _ (by omega)]
    have hhs : ((absValue n X).blocks.map fun e => (e.1, e.2.2.h)) =
        (List.range (blockCount B + 1)).map fun e =>
          ((qwordAt Jb (blockAt e)).toNat, (qwordAt Jb (blockAt e + 5)).toNat) := by
      show ((List.range (blockCount X)).map _).map _ = _
      rw [hbc, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      have ee : blockAt e = 102 + 49167 * e := rfl
      show ((qwordAt X (blockAt e)).toNat, (qwordAt X (blockAt e + 3 + 2)).toNat) = _
      rw [show blockAt e + 3 + 2 = blockAt e + 5 by omega, xJ _ (by omega), xJ _ (by omega)]
    rw [f0, j98, r1, r2, r3, s3, hhs, ← tJ]
    unfold newF
    by_cases hm : MovesF Jb (blockCount B + 1) (blockAt (blockCount B))
    · have e98 : qwordAt (moveF Jb (blockCount B + 1) (blockAt (blockCount B))) 98 =
          qwordAt Jb (blockAt (blockCount B) + 10) := by
        rw [moveF, ite_eq_left hm, qwordAt_setQword_self _ (by omega)]
      rw [e98]
      split
      · rfl
      · next hn =>
        obtain ⟨m1, m2, m3, e, he, v⟩ := hm
        exact absurd ⟨m2, fun x => m1 (BitVec.eq_of_toNat_eq x), m3, _,
          List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩, v⟩ hn
    · have e98 : qwordAt (moveF Jb (blockCount B + 1) (blockAt (blockCount B))) 98 =
          qwordAt Jb 98 := by
        rw [moveF, ite_eq_right hm]
      rw [e98]
      split
      · next hp =>
        obtain ⟨c1, c2, c3, x, hx, v⟩ := hp
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact absurd ⟨fun x => c2 (congrArg BitVec.toNat x), c1, c3, e, List.mem_range.1 he, v⟩ hm
      · rfl

end GoldilocksAsm
