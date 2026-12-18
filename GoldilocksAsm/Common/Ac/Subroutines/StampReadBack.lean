module

public import GoldilocksAsm.Common.Ac.Subroutines.Receipt
public import GoldilocksAsm.Common.Ac.Subroutines.Latest
public import GoldilocksAsm.Common.Ac.Subroutines.SlotReadBack
public import GoldilocksAsm.AcOnBlock.Executable
import GoldilocksAsm.Common.Ac.Subroutines.Unlock
import GoldilocksAsm.OnBlock.ExecutableSpec

/-! # The receipt of a block and the move of `latest_confirmed`, read back

`.LblockReceipt` and `.LupdateLatest` are stated on the quadwords of a concrete state
(`Common/Ac/Subroutines/Receipt.lean`, `Latest.lean`). This file reads them on the abstract value:
the value and the representation invariant when the times the blocks were received and
`latest_confirmed` alone have changed (`absNodeValue_stamps`, `InvNode_stamps`), and with them the
value after the receipt of a block (`absNodeValue_receipt` gives `blockReceiptValue`) and after the
move of `latest_confirmed` (`absNodeValue_latest` gives `updateLatestValue`). The same holds when
`voted_slot` and `restart_time` change too (`absNodeValue_tail`, `InvNode_tail`), which gives the
value when `voted_slot` alone has changed (`absNodeValue_votedSlot`). Nothing here depends on the
machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

variable {n : Nat} {B B' : List UInt8}

/-! ## The quadwords but the times of the blocks and `latest_confirmed` -/

-- The kind of the time of the receipt of a block, the part of `Λ`, the part of `𝒜`.
example : metaAt 0 + metaStampAt = 786889 ∧ recordAt = 788646 ∧ acAt = 788679 := ⟨rfl, rfl, rfl⟩

/-- Two lists read off one list, put together item by item. -/
private theorem zipWith_map {α β γ δ : Type} (f : β → γ → δ) (a : α → β) (b : α → γ) :
    ∀ l : List α, List.zipWith f (l.map a) (l.map b) = l.map fun x => f (a x) (b x)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map f a b l]

/-- The metadata of a block whose quadwords but the time are the same. -/
private theorem blockMetadata_stamp (hI : InvNode n B) {i : Nat} (hi : i < blockCount B)
    (q : ∀ k, k < metaStampAt → qwordAt B' (metaAt i + k) = qwordAt B (metaAt i + k)) :
    blockMetadata n B' i =
      { blockMetadata n B i with stamp := stampAt B' (metaAt i + metaStampAt) } := by
  have h1 : metaStampAt = 115 := rfl
  have h2 : metaDeclAt = 50 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  have q0 : qwordAt B' (metaAt i) = qwordAt B (metaAt i) := q 0 (by omega)
  have ea : ((List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
      absItem? n (itemAt B' (metaAt i + 2 + itemQwords * k))) =
      (List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
        absItem? n (itemAt B (metaAt i + 2 + itemQwords * k)) := by
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have := (hI.carried i hi).1
    have hm : itemQwords * k = 6 * k := rfl
    have e : itemAt B' (metaAt i + 2 + itemQwords * k) =
        itemAt B (metaAt i + 2 + itemQwords * k) := itemAt_congr fun a ha => by
      rw [show metaAt i + 2 + itemQwords * k + a = metaAt i + (2 + itemQwords * k + a) by omega]
      exact q _ (by omega)
    rw [e]
  have ed : ((List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
      declAt n B' (metaAt i + metaDeclAt + 1 + declQwords * k)) =
      (List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
        declAt n B (metaAt i + metaDeclAt + 1 + declQwords * k) := by
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have := (hI.declared i hi).1
    have hm : declQwords * k = 4 * k := rfl
    have q' : ∀ a, a < 4 → qwordAt B' (metaAt i + metaDeclAt + 1 + declQwords * k + a) =
        qwordAt B (metaAt i + metaDeclAt + 1 + declQwords * k + a) := fun a ha => by
      rw [show metaAt i + metaDeclAt + 1 + declQwords * k + a =
        metaAt i + (metaDeclAt + 1 + declQwords * k + a) by omega]
      exact q _ (by omega)
    have q0' := q' 0 (by omega)
    rw [Nat.add_zero] at q0'
    simp only [declAt, q0', q' 1 (by omega), q' 2 (by omega), q' 3 (by omega)]
  simp only [blockMetadata, q0, q 1 (by omega), q metaDeclAt (by omega), ea, ed]

/-- The record depends on the quadwords of the part of `Λ` alone. -/
private theorem recordItems_same (hI : InvNode n B)
    (h : ∀ j, 788646 ≤ j → j < 788679 → qwordAt B' j = qwordAt B j) :
    recordItems B' = recordItems B := by
  have hc := hI.recordCount_le
  have h1 : recordCapacity = 4 := rfl
  have h3 : recordAt = 788646 := rfl
  have h5 : timeoutCapacity = 2 := rfl
  unfold recordItems
  rw [h recordAt (by omega) (by omega)]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have h2 : recordItemAt i = 788647 + 8 * i := rfl
  have ht := hI.timeoutCount_le i hi'
  have e : ((List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
      (qwordAt B' (recordItemAt i + 6 + k)).toNat) =
      (List.range (qwordAt B (recordItemAt i + 5)).toNat).map fun k =>
        (qwordAt B (recordItemAt i + 6 + k)).toNat := by
    refine List.map_congr_left fun k hk => ?_
    have := List.mem_range.1 hk
    rw [h (recordItemAt i + 6 + k) (by omega) (by omega)]
  simp only [recordItem, optionAt, h (recordItemAt i) (by omega) (by omega),
    h (recordItemAt i + 1) (by omega) (by omega), h (recordItemAt i + 1 + 1) (by omega) (by omega),
    h (recordItemAt i + 3) (by omega) (by omega), h (recordItemAt i + 3 + 1) (by omega) (by omega),
    h (recordItemAt i + 5) (by omega) (by omega), e]

/-- The votes of a pool whose quadwords are the same. -/
private theorem poolVotes_congr {k : Nat} (hk : k < 2)
    (hc : (qwordAt B (poolAt k)).toNat ≤ voteCapacity)
    (h : ∀ j, 788679 ≤ j → j < 788778 → qwordAt B' j = qwordAt B j) (s : Nat) :
    poolVotes n B' k s = poolVotes n B k s := by
  have h1 : voteCapacity = 16 := rfl
  have hp : poolAt k = 788680 + 49 * k := rfl
  unfold poolVotes
  rw [h (poolAt k) (by omega) (by omega)]
  refine List.filterMap_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hq : voteQwords * i = 3 * i := rfl
  simp only [h (poolAt k + 1 + voteQwords * i) (by omega) (by omega),
    h (poolAt k + 1 + voteQwords * i + 1) (by omega) (by omega),
    h (poolAt k + 1 + voteQwords * i + 2) (by omega) (by omega)]

/-- **The value when the times the blocks were received, the last place of `saved` and the last
records alone have changed**: the two quadwords of the place, and `latest_confirmed`, `voted_slot`
and `restart_time`, the quadwords from 788859 on. -/
theorem absNodeValue_lastSaved (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) → j < 788859 →
      j ≠ 788792 → j ≠ 788793 → qwordAt B' j = qwordAt B j) :
    absNodeValue n B' = { absNodeValue n B with
      metadata := (List.range (blockCount B)).map fun i =>
        { blockMetadata n B i with stamp := stampAt B' (metaAt i + metaStampAt) }
      saved := savedRoots B'
      latestConfirmed := (qwordAt B' 788859).toNat
      votedSlot := optionAt B' votedSlotAt
      restartTime := optionAt B' restartTimeAt } := by
  have hq : sigmaQwords = 786774 := rfl
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j :=
    fun j hj => h j (fun i _ => by omega) (by omega) (by omega) (by omega)
  have ha : ∀ j, 788646 ≤ j → j < 788778 → qwordAt B' j = qwordAt B j :=
    fun j h1 h2 => h j (fun i _ => by omega) (by omega) (by omega) (by omega)
  have hl : ∀ j, 788794 ≤ j → j < 788859 → qwordAt B' j = qwordAt B j :=
    fun j h1 h2 => h j (fun i _ => by omega) h2 (by omega) (by omega)
  have e1 := absValue_of_sigma hn hI.sigma hσ
  have e2 : ((List.range (blockCount B')).map (blockMetadata n B')) =
      (List.range (blockCount B)).map fun i =>
        { blockMetadata n B i with stamp := stampAt B' (metaAt i + metaStampAt) } := by
    rw [blockCount_of_sigma hσ]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    refine blockMetadata_stamp hI hi' fun k hk => ?_
    have hm : metaAt i = 786774 + 117 * i := rfl
    have hs : metaStampAt = 115 := rfl
    exact h _ (fun a _ => by omega) (by omega) (by omega) (by omega)
  have e3 := recordItems_same hI fun j h1 h2 => ha j h1 (by omega)
  have e4 : currentSlot B' = currentSlot B := by
    show (qwordAt B' acAt).toNat = (qwordAt B acAt).toNat
    rw [ha acAt (by decide) (by decide)]
  have e5 := poolVotes_congr (n := n) (k := 0) (by omega) (hI.pools 0 (by omega)).1
    fun j h1 h2 => ha j (by omega) h2
  have e6 := poolVotes_congr (n := n) (k := 1) (by omega) (hI.pools 1 (by omega)).1
    fun j h1 h2 => ha j (by omega) h2
  have e8 : lockItems B' = lockItems B := by
    have hl' : locksAt = 788794 := rfl
    have h4 : lockCapacity = 16 := rfl
    have h5 := hI.lockCount_le
    unfold lockItems
    rw [hl locksAt (by decide) (by decide)]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hm : lockQwords * i = 4 * i := rfl
    simp only [hl (locksAt + 1 + lockQwords * i) (by omega) (by omega),
      hl (locksAt + 1 + lockQwords * i + 1) (by omega) (by omega),
      hl (locksAt + 1 + lockQwords * i + 2) (by omega) (by omega),
      hl (locksAt + 1 + lockQwords * i + 3) (by omega) (by omega)]
  show AbsNodeValue.mk _ _ _ _ _ _ _ _ _ _ _ = _
  rw [e1, e2, e3, e4, e5, e6, e8]
  rfl

/-- **The value when the times the blocks were received and the last records alone have
changed**: `latest_confirmed`, `voted_slot` and `restart_time`, the quadwords from 788859 on. -/
theorem absNodeValue_tail (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) → j < 788859 →
      qwordAt B' j = qwordAt B j) :
    absNodeValue n B' = { absNodeValue n B with
      metadata := (List.range (blockCount B)).map fun i =>
        { blockMetadata n B i with stamp := stampAt B' (metaAt i + metaStampAt) }
      latestConfirmed := (qwordAt B' 788859).toNat
      votedSlot := optionAt B' votedSlotAt
      restartTime := optionAt B' restartTimeAt } := by
  have e7 : savedRoots B' = savedRoots B := by
    have hs : savedAt = 788778 := rfl
    have hw : lockWindowLimit = 8 := rfl
    unfold savedRoots optionAt
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [h (savedAt + 2 * i) (fun a _ => by omega) (by omega),
      h (savedAt + 2 * i + 1) (fun a _ => by omega) (by omega)]
  rw [absNodeValue_lastSaved hn hI fun j h1 h2 _ _ => h j h1 h2, e7]
  rfl

/-- **The value when the times the blocks were received and `latest_confirmed` alone have
changed.** -/
theorem absNodeValue_stamps (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) → j ≠ 788859 →
      qwordAt B' j = qwordAt B j) :
    absNodeValue n B' = { absNodeValue n B with
      metadata := (List.range (blockCount B)).map fun i =>
        { blockMetadata n B i with stamp := stampAt B' (metaAt i + metaStampAt) }
      latestConfirmed := (qwordAt B' 788859).toNat } := by
  have ha : ∀ j, 788859 < j → qwordAt B' j = qwordAt B j :=
    fun j hj => h j (fun i _ => by omega) (by omega)
  have hv : optionAt B' votedSlotAt = optionAt B votedSlotAt := by
    unfold optionAt
    rw [ha votedSlotAt (by decide), ha (votedSlotAt + 1) (by decide)]
  have hr : optionAt B' restartTimeAt = optionAt B restartTimeAt := by
    unfold optionAt
    rw [ha restartTimeAt (by decide), ha (restartTimeAt + 1) (by decide)]
  rw [absNodeValue_tail hn hI fun j h1 h2 => h j h1 (by omega), hv, hr]
  rfl

/-- **The value when `voted_slot` alone has changed.** -/
theorem absNodeValue_votedSlot (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : ∀ j, j ≠ 788860 → j ≠ 788861 → qwordAt B' j = qwordAt B j) :
    absNodeValue n B' = { absNodeValue n B with votedSlot := optionAt B' votedSlotAt } := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have em : ((List.range (blockCount B)).map fun i =>
      ({ blockMetadata n B i with stamp := stampAt B' (metaAt i + metaStampAt) } :
        BlockMetadata n)) = (List.range (blockCount B)).map (blockMetadata n B) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    have hs : metaStampAt = 115 := rfl
    unfold stampAt
    rw [h (metaAt i + metaStampAt) (by omega) (by omega),
      h (metaAt i + metaStampAt + 1) (by omega) (by omega)]
    rfl
  have hr : optionAt B' restartTimeAt = optionAt B restartTimeAt := by
    unfold optionAt
    rw [h restartTimeAt (by decide) (by decide), h (restartTimeAt + 1) (by decide) (by decide)]
  rw [absNodeValue_tail hn hI fun j _ h2 => h j (by omega) (by omega), em, hr,
    h 788859 (by omega) (by omega)]
  rfl

/-- **The representation invariant when the times the blocks were received, the last place of
`saved` and the last records alone have changed.** -/
theorem InvNode_lastSaved (hI : InvNode n B)
    (h : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) → j < 788859 →
      j ≠ 788792 → j ≠ 788793 → qwordAt B' j = qwordAt B j) : InvNode n B' := by
  have hq : sigmaQwords = 786774 := rfl
  have hσ : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j :=
    fun j hj => h j (fun i _ => by omega) (by omega) (by omega) (by omega)
  have ha : ∀ j, 788646 ≤ j → j < 788778 → qwordAt B' j = qwordAt B j :=
    fun j h1 h2 => h j (fun i _ => by omega) (by omega) (by omega) (by omega)
  have hm : ∀ i k, i < 16 → k < 115 → qwordAt B' (786774 + 117 * i + k) =
      qwordAt B (786774 + 117 * i + k) :=
    fun i k hi hk => h _ (fun a _ => by omega) (by omega) (by omega) (by omega)
  have hbc := blockCount_of_sigma hσ
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have h1 : metaDeclAt = 50 := rfl
  have h2 : recordAt = 788646 := rfl
  have h3 : recordCapacity = 4 := rfl
  have h5 : blockAttCapacity = 8 := rfl
  have h6 : declCapacity = 16 := rfl
  have h7 : voteCapacity = 16 := rfl
  have hs : metaStampAt = 115 := rfl
  refine ⟨hI.sigma.of_sigma hσ, ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_,
    fun k hk => ?_, ?_⟩
  · intro f hf x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    rw [hbc] at hi
    have hi' := List.mem_range.1 hi
    have e := blockMetadata_stamp (B' := B') hI hi' fun k hk => by
      have := hm i k (by omega) (by omega)
      exact this
    rw [e] at hx ⊢
    exact hI.declSlots _ (List.mem_map.2 ⟨i, hi, rfl⟩) x hx
  · rw [hbc] at hi
    have hat : metaAt i = 786774 + 117 * i := rfl
    obtain ⟨c1, c2⟩ := hI.carried i hi
    rw [hat, hm i 1 (by omega) (by omega)]
    rw [hat] at c1 c2
    refine ⟨c1, fun k hk => ?_⟩
    have hk6 : itemQwords * k = 6 * k := rfl
    show (qwordAt B' (786774 + 117 * i + 2 + itemQwords * k)).toNat < n
    rw [show 786774 + 117 * i + 2 + itemQwords * k = 786774 + 117 * i + (2 + itemQwords * k) by
      omega, hm i _ (by omega) (by omega)]
    have := c2 k hk
    rw [show 786774 + 117 * i + (2 + itemQwords * k) = 786774 + 117 * i + 2 + itemQwords * k by
      omega]
    exact this
  · rw [hbc] at hi
    have hat : metaAt i = 786774 + 117 * i := rfl
    obtain ⟨c1, c2⟩ := hI.declared i hi
    rw [hat, hm i metaDeclAt (by omega) (by omega)]
    rw [hat] at c1 c2
    refine ⟨c1, fun k hk => ?_⟩
    have hk4 : declQwords * k = 4 * k := rfl
    rw [show 786774 + 117 * i + metaDeclAt + 1 + declQwords * k =
      786774 + 117 * i + (metaDeclAt + 1 + declQwords * k) by omega, hm i _ (by omega) (by omega)]
    have := c2 k hk
    rw [show 786774 + 117 * i + (metaDeclAt + 1 + declQwords * k) =
      786774 + 117 * i + metaDeclAt + 1 + declQwords * k by omega]
    exact this
  · rw [ha recordAt (by omega) (by omega)]; exact hI.recordCount_le
  · rw [ha recordAt (by omega) (by omega)] at hi
    have hr := hI.recordCount_le
    have hat : recordItemAt i = 788647 + 8 * i := rfl
    rw [ha (recordItemAt i + 5) (by omega) (by omega)]
    exact hI.timeoutCount_le i hi
  · have hp : poolAt k = 788680 + 49 * k := rfl
    obtain ⟨c1, c2⟩ := hI.pools k hk
    rw [ha (poolAt k) (by omega) (by omega)]
    refine ⟨c1, fun i hi => ?_⟩
    have hk3 : voteQwords * i = 3 * i := rfl
    rw [ha (poolAt k + 1 + voteQwords * i) (by omega) (by omega)]
    exact c2 i hi
  · have hl : locksAt = 788794 := rfl
    rw [h locksAt (fun i _ => by omega) (by omega) (by omega) (by omega)]
    exact hI.lockCount_le

/-- **The representation invariant when the times the blocks were received and the last records
alone have changed**: `latest_confirmed`, `voted_slot` and `restart_time`. -/
theorem InvNode_tail (hI : InvNode n B)
    (h : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) → j < 788859 →
      qwordAt B' j = qwordAt B j) : InvNode n B' :=
  InvNode_lastSaved hI fun j h1 h2 _ _ => h j h1 h2

/-- **The representation invariant when the times the blocks were received and `latest_confirmed`
alone have changed.** -/
theorem InvNode_stamps (hI : InvNode n B)
    (h : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) → j ≠ 788859 →
      qwordAt B' j = qwordAt B j) : InvNode n B' :=
  InvNode_tail hI fun j h1 h2 => h j h1 (by omega)

/-! ## The receipt of a block -/

/-- **The value after the receipt of a block**: that of `blockReceiptValue`. -/
theorem absNodeValue_receipt (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (hB : B.length = 6310912) (r t : BitVec 64) :
    absNodeValue n (receiptBytes B r t) =
      blockReceiptValue (absNodeValue n B) r.toNat t.toNat := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hw := hI.sigma.parentsFirst
  have hs : metaStampAt = 115 := rfl
  have rhs : blockReceiptValue (absNodeValue n B) r.toNat t.toNat = { absNodeValue n B with
      metadata := (List.range (blockCount B)).map fun i =>
        if blockRoot B i = r.toNat then
          { blockMetadata n B i with stamp := AC.ETime.of ((t.toNat : Int) : Time) }
        else blockMetadata n B i } :=
    congrArg (fun M => ({ absNodeValue n B with metadata := M } : AbsNodeValue n))
      (zipWith_map (fun (e : Nat × Option Nat × FG.ChainState n) (f : BlockMetadata n) =>
          if e.1 = r.toNat then { f with stamp := AC.ETime.of ((t.toNat : Int) : Time) } else f)
        (fun i => (blockRoot B i, blockParent B i, blockChain n B i)) (blockMetadata n B)
        (List.range (blockCount B)))
  rw [rhs]
  unfold receiptBytes
  rcases indexTo_spec B r (blockCount B) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : indexOf B r = 16 := h1
    rw [ite_eq_left e]
    refine (congrArg (fun M => ({ absNodeValue n B with metadata := M } : AbsNodeValue n))
      (List.map_congr_left fun i hi => ?_)).symm
    exact ite_eq_right fun e' => h2 i (List.mem_range.1 hi) (BitVec.eq_of_toNat_eq e')
  · have h1' : indexOf B r < blockCount B := h1
    have h2' : qwordAt B (blockAt (indexOf B r)) = r := h2
    have hd16 : indexOf B r ≠ 16 := by omega
    rw [ite_eq_right hd16]
    generalize indexOf B r = d at h1' h2'
    have l1 := length_setQword (B := B) (j := 786889 + 117 * d) 1#64 (by omega)
    have qw : ∀ j, j ≠ 786889 + 117 * d → j ≠ 786890 + 117 * d →
        qwordAt (receivedBytes B d t) j = qwordAt B j := fun j hj1 hj2 => by
      unfold receivedBytes
      rw [qwordAt_setQword_ne _ (by rw [l1]; omega) hj2, qwordAt_setQword_ne _ (by omega) hj1]
    have q1 : qwordAt (receivedBytes B d t) (786889 + 117 * d) = 1#64 := by
      unfold receivedBytes
      rw [qwordAt_setQword_ne _ (by rw [l1]; omega) (by omega), qwordAt_setQword_self _ (by omega)]
    have q2 : qwordAt (receivedBytes B d t) (786889 + 117 * d + 1) = t := by
      unfold receivedBytes
      rw [show 786889 + 117 * d + 1 = 786890 + 117 * d by omega,
        qwordAt_setQword_self _ (by rw [l1]; omega)]
    rw [absNodeValue_stamps hn hI (B' := receivedBytes B d t)
      (fun j hj1 hj2 => qw j (hj1 d (by omega)).1 (hj1 d (by omega)).2),
      qw 788859 (by omega) (by omega)]
    refine congrArg (fun M => ({ absNodeValue n B with metadata := M } : AbsNodeValue n))
      (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.1 hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    by_cases hid : i = d
    · subst hid
      rw [ite_eq_left (show blockRoot B i = r.toNat from congrArg BitVec.toNat h2')]
      have e1 : metaAt i + metaStampAt = 786889 + 117 * i := by omega
      unfold stampAt
      rw [e1, q1, q2, ite_eq_right (by decide), ite_eq_left rfl]
    · have hne : blockRoot B i ≠ r.toNat := fun e' =>
        hid (blockRoot_inj' hw hi' h1' (e'.trans (congrArg BitVec.toNat h2').symm))
      rw [ite_eq_right hne]
      unfold stampAt
      rw [qw (metaAt i + metaStampAt) (by omega) (by omega),
        qw (metaAt i + metaStampAt + 1) (by omega) (by omega)]
      rfl

/-- **The representation invariant after the receipt of a block.** -/
theorem InvNode_receipt (hI : InvNode n B) (hB : B.length = 6310912) (r t : BitVec 64) :
    InvNode n (receiptBytes B r t) := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hd := indexOf_le hc r
  unfold receiptBytes
  by_cases h16 : indexOf B r = 16
  · rw [ite_eq_left h16]; exact hI
  · rw [ite_eq_right h16]
    have hd' : indexOf B r < 16 := by omega
    generalize indexOf B r = d at hd' ⊢
    have l1 := length_setQword (B := B) (j := 786889 + 117 * d) 1#64 (by omega)
    refine InvNode_stamps hI fun j hj1 _ => ?_
    unfold receivedBytes
    rw [qwordAt_setQword_ne _ (by rw [l1]; omega) (hj1 d (by omega)).2,
      qwordAt_setQword_ne _ (by omega) (hj1 d (by omega)).1]

/-! ## The move of `latest_confirmed` -/

/-- **The value when `latest_confirmed` alone has changed.** -/
theorem absNodeValue_latestConfirmed (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (h : ∀ j, j ≠ 788859 → qwordAt B' j = qwordAt B j) :
    absNodeValue n B' =
      { absNodeValue n B with latestConfirmed := (qwordAt B' 788859).toNat } := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hs : metaStampAt = 115 := rfl
  rw [absNodeValue_stamps hn hI fun j _ hj => h j hj]
  refine congrArg (fun M => ({ absNodeValue n B with
    metadata := M, latestConfirmed := (qwordAt B' 788859).toNat } : AbsNodeValue n))
    (List.map_congr_left fun i hi => ?_)
  have hi' := List.mem_range.1 hi
  have hm : metaAt i = 786774 + 117 * i := rfl
  unfold stampAt
  rw [h (metaAt i + metaStampAt) (by omega), h (metaAt i + metaStampAt + 1) (by omega)]
  rfl

/-- **The value after the move of `latest_confirmed`** to a block of the tree of the frame: that of
`updateLatestValue`. -/
theorem absNodeValue_latest (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (hB : B.length = 6310912) {d : Nat} (hf : FrameAt B d) :
    absNodeValue n (latestBytes B d) = updateLatestValue (absNodeValue n B) (blockRoot B d) := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hw := hI.sigma.parentsFirst
  have ai := anc_index_right hc (qwordAt B 788859) (a := blockRoot B d)
  have key : (inFrame (absNodeValue n B).sigma (absNodeValue n B).latestConfirmed &&
      anc (absNodeValue n B).sigma.tree (blockRoot B d) (absNodeValue n B).latestConfirmed) = true ↔
      indexOf B (qwordAt B 788859) < blockCount B ∧
        anc (tree B) (blockRoot B d) (blockRoot B (indexOf B (qwordAt B 788859))) = true := by
    show (inFrame (absValue n B) (qwordAt B 788859).toNat &&
      anc (absValue n B).tree (blockRoot B d) (qwordAt B 788859).toNat) = true ↔ _
    rw [tree_absValue, Bool.and_eq_true]
    refine ⟨fun h => ai.1 h.2, fun h => ⟨?_, ai.2 h⟩⟩
    unfold inFrame
    rw [tree_absValue]
    exact anc_trans _ hw hf (ai.2 h)
  unfold latestBytes updateLatestValue
  by_cases hcond : indexOf B (qwordAt B 788859) < blockCount B ∧
      anc (tree B) (blockRoot B d) (blockRoot B (indexOf B (qwordAt B 788859))) = true
  · rw [ite_eq_left hcond, ite_eq_left (key.2 hcond)]
  · rw [ite_eq_right hcond, ite_eq_right fun h => hcond (key.1 h),
      absNodeValue_latestConfirmed hn hI fun j hj => qwordAt_setQword_ne _ (by omega) hj,
      qwordAt_setQword_self _ (by omega)]
    rfl

/-- **The representation invariant after the move of `latest_confirmed`.** -/
theorem InvNode_latest (hI : InvNode n B) (hB : B.length = 6310912) (d : Nat) :
    InvNode n (latestBytes B d) :=
  InvNode_stamps hI fun _ _ hj => qwordAt_latestBytes hB d hj

end GoldilocksAsm
