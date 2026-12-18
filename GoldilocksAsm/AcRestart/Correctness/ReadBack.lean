module

public import GoldilocksAsm.AcRestart.Correctness.Model
public import GoldilocksAsm.AcRestart.Executable

/-! # The concrete state after the restart of the AC, read back

`AcRestart/Correctness/Model.lean` gives the bytes the procedure of the restart leaves
(`restartedState`). This file proves that their abstract value is the one `acRestartExecutable`
returns (`absNodeValue_restartedState`), and that they satisfy the representation invariant with all
the parts of a concrete state (`InvNode_restartedState`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- Two lists read off one list, put together item by item. -/
private theorem zipWith_map_self {α β γ δ : Type} (f : β → γ → δ) (a : α → β) (b : α → γ) :
    ∀ l : List α, List.zipWith f (l.map a) (l.map b) = l.map fun x => f (a x) (b x)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_self f a b l]

/-- The tree of the abstract value is the tree of the concrete state. -/
private theorem tree_value (n : Nat) (B : List UInt8) : (absValue n B).tree = tree B := by
  simp only [AbsValue.tree, absValue, tree, List.map_map]
  rfl

section
variable {n : Nat} {B : List UInt8} {g t s : BitVec 64}

/-- The quadwords of the concrete state after the restart: those of the part of `𝒜` the restart
writes, the times of the blocks, and the others, which are as they were. -/
private theorem restarted_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity) :
    (restartedState g t s B).length = stateBytes ∧
    (∀ j, (∀ i, i < blockCount B → j ≠ metaAt i + metaStampAt ∧ j ≠ metaAt i + metaStampAt + 1) →
      qwordAt (restartedState g t s B) j = qwordAt (restartAc t s B) j) ∧
    ∀ i, i < blockCount B →
      qwordAt (restartedState g t s B) (metaAt i + metaStampAt) = (stampOf g t B i).1 ∧
      qwordAt (restartedState g t s B) (metaAt i + metaStampAt + 1) = (stampOf g t B i).2 := by
  obtain ⟨h1, h2, h3⟩ := stampBlocks_spec g t (blockCount B) (restartAc t s B) hc
    (length_restartAc t s hB)
  refine ⟨h1, h2, fun i hi => ?_⟩
  have e := stampOf_congr g t (B := B) (B' := restartAc t s B) (i := i)
    (fun j hj => qwordAt_restartAc_of_lt t s hB (Nat.lt_trans hj (by decide))) (by omega)
  rw [← e]; exact h3 i hi

theorem length_restartedState (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity) :
    (restartedState g t s B).length = stateBytes := (restarted_qwords hB hc).1

/-- The quadwords from the part of `𝒜` on, after the restart. -/
private theorem ac_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity) {j : Nat}
    (hj : acAt ≤ j) : qwordAt (restartedState g t s B) j = qwordAt (restartAc t s B) j := by
  have ha : acAt = 788679 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hs : metaStampAt = 115 := rfl
  refine (restarted_qwords hB hc).2.1 j fun i hi => ?_
  have := metaAt_eq i
  omega

/-- The quadwords before the part of `𝒜`, but for the times of the blocks, are as they were. -/
private theorem old_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity)
    {j : Nat} (hj : j < acAt)
    (h : ∀ i, i < blockCount B → j ≠ metaAt i + metaStampAt ∧ j ≠ metaAt i + metaStampAt + 1) :
    qwordAt (restartedState g t s B) j = qwordAt B j := by
  rw [(restarted_qwords hB hc).2.1 j h, qwordAt_restartAc_of_lt t s hB hj]

private theorem sigma_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity) :
    ∀ j, j < sigmaQwords → qwordAt (restartedState g t s B) j = qwordAt B j := fun j hj => by
  have hq : sigmaQwords = 786774 := rfl
  refine old_qwords hB hc (Nat.lt_trans hj (by decide)) fun i _ => ?_
  have := metaAt_eq i
  omega

/-- The metadata of a block, but for its time, are as they were. -/
private theorem meta_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity)
    {i k : Nat} (hi : i < blockCapacity) (hk : k < metaStampAt) :
    qwordAt (restartedState g t s B) (metaAt i + k) = qwordAt B (metaAt i + k) := by
  have ha : acAt = 788679 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hs : metaStampAt = 115 := rfl
  have h1 := metaAt_eq i
  refine old_qwords hB hc (by omega) fun a _ => ?_
  have := metaAt_eq a
  omega

/-- The part of `Λ` is as it was. -/
private theorem record_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity)
    {j : Nat} (h1 : recordAt ≤ j) (h2 : j < acAt) :
    qwordAt (restartedState g t s B) j = qwordAt B j := by
  have hcap : blockCapacity = 16 := rfl
  have hs : metaStampAt = 115 := rfl
  have hr : recordAt = 788646 := rfl
  refine old_qwords hB hc h2 fun i hi => ?_
  have := metaAt_eq i
  omega

/-- A quadword the restart sets to 0. -/
private theorem cleared_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity)
    {j : Nat} (hj : j ∈ clearedAt) : qwordAt (restartedState g t s B) j = 0#64 := by
  have hr : restartTimeAt = 788862 := rfl
  have hlt : ∀ j ∈ clearedAt, acAt ≤ j ∧ j < 788862 := by decide
  have := hlt j hj
  rw [ac_qwords hB hc this.1, qwordAt_restartAc t s hB, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hj]

/-- The locks and `latest_confirmed` are as they were. -/
private theorem lock_qwords (hB : B.length = stateBytes) (hc : blockCount B ≤ blockCapacity)
    {j : Nat} (h1 : locksAt ≤ j) (h2 : j ≤ latestConfirmedAt) :
    qwordAt (restartedState g t s B) j = qwordAt B j := by
  have ha : acAt = 788679 := rfl
  have hl : locksAt = 788794 := rfl
  have hf : latestConfirmedAt = 788859 := rfl
  have hr : restartTimeAt = 788862 := rfl
  have hn : ∀ j ∈ clearedAt, j < locksAt ∨ latestConfirmedAt < j := by decide
  rw [ac_qwords hB hc (by omega), qwordAt_restartAc t s hB, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (fun h => by have := hn j h; omega),
    ite_eq_right (by omega)]

private theorem recordItem_restarted (hB : B.length = stateBytes)
    (hc : blockCount B ≤ blockCapacity) {i : Nat} (hi : i < recordCapacity)
    (ht : (qwordAt B (recordItemAt i + 5)).toNat ≤ timeoutCapacity) :
    recordItem (restartedState g t s B) i = recordItem B i := by
  have h1 : recordCapacity = 4 := rfl
  have h2 : recordItemAt i = 788647 + 8 * i := rfl
  have h3 : recordAt = 788646 := rfl
  have h4 : acAt = 788679 := rfl
  have h5 : timeoutCapacity = 2 := rfl
  have q : ∀ k, k < 8 → qwordAt (restartedState g t s B) (recordItemAt i + k) =
      qwordAt B (recordItemAt i + k) := fun k hk => record_qwords hB hc (by omega) (by omega)
  have q0 : qwordAt (restartedState g t s B) (recordItemAt i) = qwordAt B (recordItemAt i) :=
    q 0 (by omega)
  have e : ((List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
      (qwordAt (restartedState g t s B) (recordItemAt i + (6 + k))).toNat) =
      (List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
        (qwordAt B (recordItemAt i + (6 + k))).toNat := by
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [q (6 + k) (by omega)]
  simp only [recordItem, optionAt, q0, q 5 (by omega), e, Nat.add_assoc, Nat.reduceAdd,
    q 1 (by omega), q 2 (by omega), q 3 (by omega), q 4 (by omega)]

/-- The metadata of a block after the restart: the time is the one `stampOf` gives, the rest is as
it was. -/
private theorem blockMetadata_restarted (hB : B.length = stateBytes) (hI : InvNode n B) {i : Nat}
    (hi : i < blockCount B) :
    blockMetadata n (restartedState g t s B) i =
      { blockMetadata n B i with
        stamp := if (stampOf g t B i).1 = 0#64 then ⊥
          else if (stampOf g t B i).1 = 1#64 then AC.ETime.of ((stampOf g t B i).2.toNat : Int)
          else ((⊤ : WithTop Time) : WithBot (WithTop Time)) } := by
  have hc := hI.sigma.blockCount_le
  have hi' : i < blockCapacity := Nat.lt_of_lt_of_le hi hc
  have h1 : metaStampAt = 115 := rfl
  have h2 : metaDeclAt = 50 := rfl
  have h3 : itemQwords = 6 := rfl
  have h4 : declQwords = 4 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  have q : ∀ k, k < metaStampAt → qwordAt (restartedState g t s B) (metaAt i + k) =
      qwordAt B (metaAt i + k) := fun k hk => meta_qwords hB hc hi' hk
  have q0 : qwordAt (restartedState g t s B) (metaAt i) = qwordAt B (metaAt i) := q 0 (by omega)
  obtain ⟨s1, s2⟩ := (restarted_qwords (g := g) (t := t) (s := s) hB hc).2.2 i hi
  have ea : ((List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
      absItem? n (itemAt (restartedState g t s B) (metaAt i + 2 + itemQwords * k))) =
      (List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
        absItem? n (itemAt B (metaAt i + 2 + itemQwords * k)) := by
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have := (hI.carried i hi).1
    have hm : itemQwords * k = 6 * k := rfl
    have e : itemAt (restartedState g t s B) (metaAt i + 2 + itemQwords * k) =
        itemAt B (metaAt i + 2 + itemQwords * k) := itemAt_congr fun a ha => by
      rw [show metaAt i + 2 + itemQwords * k + a = metaAt i + (2 + itemQwords * k + a) by omega]
      exact q _ (by omega)
    rw [e]
  have ed : ((List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
      declAt n (restartedState g t s B) (metaAt i + metaDeclAt + 1 + declQwords * k)) =
      (List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
        declAt n B (metaAt i + metaDeclAt + 1 + declQwords * k) := by
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have := (hI.declared i hi).1
    have hm : declQwords * k = 4 * k := rfl
    have q' : ∀ a, a < 4 → qwordAt (restartedState g t s B)
        (metaAt i + metaDeclAt + 1 + declQwords * k + a) =
        qwordAt B (metaAt i + metaDeclAt + 1 + declQwords * k + a) := fun a ha => by
      rw [show metaAt i + metaDeclAt + 1 + declQwords * k + a =
        metaAt i + (metaDeclAt + 1 + declQwords * k + a) by omega]
      exact q _ (by omega)
    have q0' := q' 0 (by omega)
    rw [Nat.add_zero] at q0'
    simp only [declAt, q0', q' 1 (by omega), q' 2 (by omega), q' 3 (by omega)]
  simp only [blockMetadata, q0, q 1 (by omega), q metaDeclAt (by omega), ea, ed, stampAt, s1, s2]

/-- The time `stampOf` gives a block is the one `restartStamp` gives its root. -/
private theorem stamp_eq (hI : Inv n B) (g : Nat) (hg : g < 2 ^ 64) (t : BitVec 64) {i : Nat}
    (hi : i < blockCount B) :
    (if (stampOf (BitVec.ofNat 64 g) t B i).1 = 0#64 then ⊥
      else if (stampOf (BitVec.ofNat 64 g) t B i).1 = 1#64 then
        AC.ETime.of ((stampOf (BitVec.ofNat 64 g) t B i).2.toNat : Int)
      else ((⊤ : WithTop Time) : WithBot (WithTop Time))) =
      restartStamp g (toFrameExecutable (absValue n B)).tree t.toNat (blockRoot B i) := by
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have h21 : (2#64 : BitVec 64) ≠ 1#64 := by decide
  have hG : (BitVec.ofNat 64 g).toNat = g := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hg
  have hroot : qwordAt B (blockAt i) = BitVec.ofNat 64 g ↔ blockRoot B i = g := by
    rw [← BitVec.toNat_inj, hG]; rfl
  have hanc : anc (treeTo B (i + 1)) (qwordAt B 98).toNat (qwordAt B (blockAt i)).toNat =
      anc (tree B) (rootF B) (blockRoot B i) :=
    (anc_treeTo_root B (rootF B) i (blockCount B) hi hI.parentsFirst).symm
  have htree : (toFrameExecutable (absValue n B)).tree.any (fun e => e.1 == blockRoot B i) =
      anc (tree B) (rootF B) (blockRoot B i) := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    show (∃ x ∈ ((absValue n B).tree.filter fun e => anc (absValue n B).tree (rootF B) e.1), _) ↔ _
    rw [tree_value]
    constructor
    · rintro ⟨e, he, hr⟩
      rw [← eq_of_beq hr]
      exact (List.mem_filter.1 he).2
    · intro h
      obtain ⟨e, he, hr⟩ := List.mem_map.1 (mem_treeTo B hi)
      exact ⟨e, List.mem_filter.2 ⟨he, by rw [hr]; exact h⟩, by rw [hr]; exact beq_self_eq_true _⟩
  unfold restartStamp stampOf
  rw [htree, hanc]
  by_cases h1 : blockRoot B i = g
  · simp only [hroot.2 h1, h1, ↓reduceIte]
  · simp only [mt hroot.1 h1, h1, ↓reduceIte]
    by_cases h2 : anc (tree B) (rootF B) (blockRoot B i) = true
    · simp only [h2, ↓reduceIte, h10]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, h20, h21]

/-- **The abstract value after the restart.** -/
theorem absNodeValue_restartedState (hn : n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hI : InvNode n B) (g : Nat) (hg : g < 2 ^ 64) (t s : BitVec 64) :
    absNodeValue n (restartedState (BitVec.ofNat 64 g) t s B) =
      { absNodeValue n B with
        metadata := List.zipWith (fun e f =>
          { f with
            stamp :=
              restartStamp g (toFrameExecutable (absNodeValue n B).sigma).tree t.toNat e.1 })
          (absNodeValue n B).sigma.blocks (absNodeValue n B).metadata
        m := s.toNat
        poolBefore := []
        pool := []
        saved := List.replicate lockWindowLimit none
        votedSlot := none
        restartTime := some t.toNat } := by
  have hc := hI.sigma.blockCount_le
  have hσ := sigma_qwords (g := BitVec.ofNat 64 g) (t := t) (s := s) hB hc
  have cl : ∀ {j}, j ∈ clearedAt → qwordAt (restartedState (BitVec.ofNat 64 g) t s B) j = 0#64 :=
    fun hj => cleared_qwords hB hc hj
  have e1 := absValue_of_sigma hn hI.sigma hσ
  have e2 : ((List.range (blockCount (restartedState (BitVec.ofNat 64 g) t s B))).map
      (blockMetadata n (restartedState (BitVec.ofNat 64 g) t s B))) =
      List.zipWith (fun e f =>
        { f with
          stamp :=
            restartStamp g (toFrameExecutable (absNodeValue n B).sigma).tree t.toNat e.1 })
        (absNodeValue n B).sigma.blocks (absNodeValue n B).metadata := by
    show _ = List.zipWith _ ((List.range (blockCount B)).map _)
      ((List.range (blockCount B)).map (blockMetadata n B))
    rw [blockCount_of_sigma hσ, zipWith_map_self]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    rw [blockMetadata_restarted hB hI hi', stamp_eq hI.sigma g hg t hi']
    rfl
  have e3 : recordItems (restartedState (BitVec.ofNat 64 g) t s B) = recordItems B := by
    unfold recordItems
    rw [record_qwords hB hc (Nat.le_refl _) (by decide)]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    exact recordItem_restarted hB hc (Nat.lt_of_lt_of_le hi' hI.recordCount_le)
      (hI.timeoutCount_le i hi')
  have e4 : currentSlot (restartedState (BitVec.ofNat 64 g) t s B) = s.toNat := by
    have hm : acAt ∉ clearedAt := by decide
    unfold currentSlot
    rw [ac_qwords hB hc (Nat.le_refl _), qwordAt_restartAc t s hB, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right hm, ite_eq_left rfl]
  have e5 : ∀ k m, k < 2 → poolVotes n (restartedState (BitVec.ofNat 64 g) t s B) k m = [] := by
    intro k m hk
    have hp : poolAt k ∈ clearedAt := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> decide
    unfold poolVotes
    rw [cl hp]
    rfl
  have e6 : savedRoots (restartedState (BitVec.ofNat 64 g) t s B) =
      List.replicate lockWindowLimit none := by
    have hs : ∀ i, i < lockWindowLimit → savedAt + 2 * i ∈ clearedAt := by decide
    unfold savedRoots
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    unfold optionAt
    rw [cl (hs i (List.mem_range.1 hi)), ite_eq_left rfl]
  have e7 : lockItems (restartedState (BitVec.ofNat 64 g) t s B) = lockItems B := by
    have h1 : locksAt = 788794 := rfl
    have h2 : latestConfirmedAt = 788859 := rfl
    have h3 : lockQwords = 4 := rfl
    have h4 : lockCapacity = 16 := rfl
    have h5 := hI.lockCount_le
    unfold lockItems
    rw [lock_qwords hB hc (Nat.le_refl _) (by decide)]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hm : lockQwords * i = 4 * i := rfl
    rw [lock_qwords hB hc (by omega) (by omega), lock_qwords hB hc (by omega) (by omega),
      lock_qwords hB hc (by omega) (by omega), lock_qwords hB hc (by omega) (by omega)]
  have e8 : optionAt (restartedState (BitVec.ofNat 64 g) t s B) votedSlotAt = none := by
    unfold optionAt
    rw [cl (by decide), ite_eq_left rfl]
  have e9 : optionAt (restartedState (BitVec.ofNat 64 g) t s B) restartTimeAt = some t.toNat := by
    have a1 : qwordAt (restartedState (BitVec.ofNat 64 g) t s B) restartTimeAt = 1#64 := by
      rw [ac_qwords hB hc (by decide), qwordAt_restartAc t s hB, ite_eq_right (by decide),
        ite_eq_left rfl]
    have a2 : qwordAt (restartedState (BitVec.ofNat 64 g) t s B) (restartTimeAt + 1) = t := by
      rw [ac_qwords hB hc (by decide), qwordAt_restartAc t s hB, ite_eq_left rfl]
    unfold optionAt
    rw [a1, a2, ite_eq_right (by decide)]
  show AbsNodeValue.mk _ _ _ _ _ _ _ _ _ _ _ = _
  rw [e1, e2, e3, e4, e5 0 _ (by omega), e5 1 _ (by omega), e6, e7, e8, e9,
    lock_qwords hB hc (by decide) (Nat.le_refl _)]
  rfl

/-- **The representation invariant after the restart.** -/
theorem InvNode_restartedState (hB : B.length = stateBytes) (hI : InvNode n B) (g t s : BitVec 64) :
    InvNode n (restartedState g t s B) := by
  have hc := hI.sigma.blockCount_le
  have hσ := sigma_qwords (g := g) (t := t) (s := s) hB hc
  have hbc := blockCount_of_sigma hσ
  have h1 : metaStampAt = 115 := rfl
  have h2 : metaDeclAt = 50 := rfl
  have h3 : itemQwords = 6 := rfl
  have h4 : declQwords = 4 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  have q : ∀ i, i < blockCount B → ∀ k, k < metaStampAt →
      qwordAt (restartedState g t s B) (metaAt i + k) = qwordAt B (metaAt i + k) :=
    fun i hi k hk => meta_qwords hB hc (Nat.lt_of_lt_of_le hi hc) hk
  have hr : qwordAt (restartedState g t s B) recordAt = qwordAt B recordAt :=
    record_qwords hB hc (Nat.le_refl _) (by decide)
  refine ⟨hI.sigma.of_sigma hσ, ?_, fun i hi => ?_, fun i hi => ?_,
    by rw [hr]; exact hI.recordCount_le, fun i hi => ?_, fun k hk => ?_, ?_⟩
  · intro f hf x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    rw [hbc] at hi
    have hi' := List.mem_range.1 hi
    rw [blockMetadata_restarted hB hI hi'] at hx ⊢
    exact hI.declSlots _ (List.mem_map.2 ⟨i, hi, rfl⟩) x hx
  · rw [hbc] at hi
    obtain ⟨c1, c2⟩ := hI.carried i hi
    rw [q i hi 1 (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have := c2 k hk
    have hm : itemQwords * k = 6 * k := rfl
    show (qwordAt _ (metaAt i + 2 + itemQwords * k)).toNat < n
    rw [Nat.add_assoc, q i hi _ (by omega), ← Nat.add_assoc]
    exact this
  · rw [hbc] at hi
    obtain ⟨c1, c2⟩ := hI.declared i hi
    rw [q i hi metaDeclAt (by omega)]
    refine ⟨c1, fun k hk => ?_⟩
    have := c2 k hk
    have hm : declQwords * k = 4 * k := rfl
    rw [show metaAt i + metaDeclAt + 1 + declQwords * k =
      metaAt i + (metaDeclAt + 1 + declQwords * k) by omega] at this ⊢
    rw [q i hi _ (by omega)]
    exact this
  · rw [hr] at hi
    have hcnt := hI.recordCount_le
    have r1 : recordCapacity = 4 := rfl
    have r2 : recordItemAt i = 788647 + 8 * i := rfl
    have r3 : recordAt = 788646 := rfl
    have r4 : acAt = 788679 := rfl
    rw [record_qwords hB hc (by omega) (by omega)]
    exact hI.timeoutCount_le i hi
  · have hp : poolAt k ∈ clearedAt := by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> decide
    rw [cleared_qwords hB hc hp]
    exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rw [lock_qwords hB hc (Nat.le_refl _) (by decide)]
    exact hI.lockCount_le

end

end GoldilocksAsm
