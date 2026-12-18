module

public import GoldilocksAsm.NodeOnBlock.Correctness.Symbolic
public import GoldilocksAsm.NodeOnBlock.Executable
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.Value
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.AfterSigma
public import GoldilocksAsm.Common.ConcreteState.SigmaPart
public import GoldilocksAsm.Common.PayloadArgument
public import GoldilocksAsm.Common.Ac.BasicSpec
public import GoldilocksAsm.Common.Ac.Subroutines.Table

/-! # The concrete state after the node handler of a block added a block, read back

The procedure of the node handler of a block calls the procedure of the block handler of the FG,
which leaves `acceptedState` when it accepts, and then writes the metadata of the new block
(`MetadataWritten`, `NodeOnBlock/Correctness/Symbolic.lean`). This file reads the concrete state
`B₂` after the two, before the procedure of `ac_on_block` is called:

* `absNodeValue_blockAdded`: its abstract value is the value `nodeOnBlockExecutable` passes to
  `acOnBlockExecutable` (`blockAdded`): the part of `Σ` after the block handler, the metadata of the
  new block after that of the blocks before, and the other parts as they were;
* `InvNode_blockAdded`: it satisfies the representation invariant with all the parts of a concrete
  state, when the checks of the procedure passed (`NodeBlockChecks`);
* `rootF_blockAdded`: it still has a block with the root of `F`, which the procedure of
  `ac_on_block` starts from;
* `unwritten_blockAdded`: it differs from the concrete state before the call only in quadwords that
  adding a block can write (`BlockWritten`), so the copy the call took gives that concrete state
  back (`BlockRestored.undo`).

Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## Reading the same quadwords -/

/-- Six quadwords that are the same read as the same item. -/
theorem itemAt_eq {X Y : List UInt8} {j j' : Nat}
    (h : ∀ k, k < 6 → qwordAt X (j + k) = qwordAt Y (j' + k)) : itemAt X j = itemAt Y j' := by
  have h0 := h 0 (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h0
  simp only [itemAt, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]

/-- Four quadwords that are the same read as the same declared head vote. -/
theorem declAt_eq {n : Nat} {X Y : List UInt8} {j j' : Nat}
    (h : ∀ k, k < 4 → qwordAt X (j + k) = qwordAt Y (j' + k)) : declAt n X j = declAt n Y j' := by
  have h0 := h 0 (by omega)
  rw [Nat.add_zero, Nat.add_zero] at h0
  simp only [declAt, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

/-- The attestations a list of items stands for, item by item, are those of the items that stand
for one. -/
theorem filterMap_of_forall₂ {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, List.Forall₂ (fun w x => f w = some x) l r → l.filterMap f = r
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.filterMap_cons_some h, filterMap_of_forall₂ t]

section
variable {n : Nat} {B B' : List UInt8}

/-- **The metadata of a block reads the same** when its quadwords are the same, for a block that
carried no more attestations and has no more declared head votes than the capacities. -/
theorem blockMetadata_congr {i : Nat}
    (h : ∀ k, k < metaQwords → qwordAt B' (metaAt i + k) = qwordAt B (metaAt i + k))
    (ha : (qwordAt B (metaAt i + 1)).toNat ≤ blockAttCapacity)
    (hd : (qwordAt B (metaAt i + metaDeclAt)).toNat ≤ declCapacity) :
    blockMetadata n B' i = blockMetadata n B i := by
  have h1 : metaQwords = 117 := rfl
  have h2 : blockAttCapacity = 8 := rfl
  have h3 : declCapacity = 16 := rfl
  have h4 : metaDeclAt = 50 := rfl
  have h5 : metaStampAt = 115 := rfl
  have h0 : qwordAt B' (metaAt i) = qwordAt B (metaAt i) := h 0 (by decide)
  have ea : ((List.range (qwordAt B' (metaAt i + 1)).toNat).filterMap fun k =>
      absItem? n (itemAt B' (metaAt i + 2 + itemQwords * k))) =
      (List.range (qwordAt B (metaAt i + 1)).toNat).filterMap fun k =>
        absItem? n (itemAt B (metaAt i + 2 + itemQwords * k)) := by
    rw [h 1 (by decide)]
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have hq : itemQwords * k = 6 * k := rfl
    rw [itemAt_eq fun j hj => ?_]
    have e : metaAt i + 2 + itemQwords * k + j = metaAt i + (2 + 6 * k + j) := by omega
    rw [e]
    exact h _ (by omega)
  have ed : ((List.range (qwordAt B' (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
      declAt n B' (metaAt i + metaDeclAt + 1 + declQwords * k)) =
      (List.range (qwordAt B (metaAt i + metaDeclAt)).toNat).filterMap fun k =>
        declAt n B (metaAt i + metaDeclAt + 1 + declQwords * k) := by
    rw [h metaDeclAt (by decide)]
    refine List.filterMap_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    have hq : declQwords * k = 4 * k := rfl
    refine declAt_eq fun j hj => ?_
    have e : metaAt i + metaDeclAt + 1 + declQwords * k + j = metaAt i + (51 + 4 * k + j) := by
      omega
    rw [e]
    exact h _ (by omega)
  have es : stampAt B' (metaAt i + metaStampAt) = stampAt B (metaAt i + metaStampAt) := by
    have s1 : qwordAt B' (metaAt i + metaStampAt + 1) = qwordAt B (metaAt i + metaStampAt + 1) := by
      rw [Nat.add_assoc]
      exact h _ (by decide)
    simp only [stampAt, h metaStampAt (by decide), s1]
  show BlockMetadata.mk _ _ _ _ = BlockMetadata.mk _ _ _ _
  rw [h0, ea, ed, es]

/-- **The parts from the part of `Λ` on read the same** when their quadwords are the same: the
heights of the record, `m`, the two pools, `saved`, the locks, `latest_confirmed`, `voted_slot` and
`restart_time`. -/
theorem parts_of_record (n : Nat) (h : ∀ j, recordAt ≤ j → qwordAt B' j = qwordAt B j) :
    recordItems B' = recordItems B ∧ currentSlot B' = currentSlot B ∧
    (∀ k s, poolVotes n B' k s = poolVotes n B k s) ∧ savedRoots B' = savedRoots B ∧
    lockItems B' = lockItems B ∧
    qwordAt B' latestConfirmedAt = qwordAt B latestConfirmedAt ∧
    optionAt B' votedSlotAt = optionAt B votedSlotAt ∧
    optionAt B' restartTimeAt = optionAt B restartTimeAt := by
  have g : ∀ c x, recordAt ≤ c → qwordAt B' (c + x) = qwordAt B (c + x) := fun c x hc =>
    h _ (Nat.le_trans hc (Nat.le_add_right _ _))
  have g0 : ∀ c, recordAt ≤ c → qwordAt B' c = qwordAt B c := fun c hc => h c hc
  have r1 : ∀ i, recordAt ≤ recordItemAt i := fun i => by
    show recordAt ≤ recordAt + 1 + recordQwords * i
    omega
  have p1 : ∀ k, recordAt ≤ poolAt k := fun k => by
    have : recordAt ≤ acAt := by decide
    show recordAt ≤ acAt + 1 + poolQwords * k
    omega
  have s1 : recordAt ≤ savedAt := by decide
  have l1 : recordAt ≤ locksAt := by decide
  refine ⟨?_, ?_, fun k s => ?_, ?_, ?_, g0 _ (by decide), ?_, ?_⟩
  · have e : recordItem B' = recordItem B := funext fun i => by
      simp only [recordItem, optionAt, Nat.add_assoc, g _ _ (r1 i), g0 _ (r1 i)]
    unfold recordItems
    rw [e, g0 recordAt (Nat.le_refl _)]
  · exact congrArg BitVec.toNat (g0 acAt (by decide))
  · simp only [poolVotes, Nat.add_assoc, g _ _ (p1 k), g0 _ (p1 k)]
  · simp only [savedRoots, optionAt, Nat.add_assoc, g _ _ s1]
  · simp only [lockItems, Nat.add_assoc, g _ _ l1, g0 _ l1]
  · simp only [optionAt, g _ _ (show recordAt ≤ votedSlotAt by decide),
      g0 _ (show recordAt ≤ votedSlotAt by decide)]
  · simp only [optionAt, g _ _ (show recordAt ≤ restartTimeAt by decide),
      g0 _ (show recordAt ≤ restartTimeAt by decide)]

end

/-! ## The metadata of the new block -/

/-- **The metadata written for a block is that of the two arguments**: the `slot` and the
attestations of the abstract value of the block argument, the declared head votes of the abstract
value of the AC payload argument, and −∞ as the time the block was received. -/
theorem blockMetadata_written {n N : Nat} {A D X B' : List UInt8} {a : BlockArg n}
    {d : List (AC.Vote n × Bool)} (hw : MetadataWritten A D X B' N) (ha : absArg n A = some a)
    (hc : argCount A ≤ blockAttCapacity) (hd : absPayloadArg n D = some d) :
    blockMetadata n B' N = ⟨a.slot, a.atts, d, ⊥⟩ := by
  have hm : metaAt N = 786774 + 117 * N := rfl
  have h2 : blockAttCapacity = 8 := rfl
  have h3 : declCapacity = 16 := rfl
  have h4 : metaDeclAt = 50 := rfl
  have h5 : metaStampAt = 115 := rfl
  obtain ⟨-, -, hslot, -, hatts⟩ := absArg_eq_some ha
  obtain ⟨hcnt, -, rfl⟩ := absPayloadArg_eq_some hd
  have hcnt' : (qwordAt D 0).toNat ≤ 16 := hcnt
  have hc' : (qwordAt A 5).toNat ≤ 8 := hc
  have e1 : (qwordAt B' (metaAt N)).toNat = a.slot := by
    rw [hm, hw.slot, hslot]
    rfl
  have c2 : qwordAt B' (metaAt N + 1) = qwordAt A 5 := hw.atts 0 (by decide)
  have e2 : ((List.range (qwordAt B' (metaAt N + 1)).toNat).filterMap fun k =>
      absItem? n (itemAt B' (metaAt N + 2 + itemQwords * k))) = a.atts := by
    rw [c2]
    have e : ((List.range (qwordAt A 5).toNat).filterMap fun k =>
        absItem? n (itemAt B' (metaAt N + 2 + itemQwords * k))) =
        (List.range (qwordAt A 5).toNat).filterMap fun k => absItem? n (argItem A k) := by
      refine List.filterMap_congr fun k hk => ?_
      have hk' := List.mem_range.1 hk
      have hq : itemQwords * k = 6 * k := rfl
      rw [argItem, itemAt_eq fun j hj => ?_]
      have i1 : metaAt N + 2 + itemQwords * k + j = 786774 + 117 * N + 1 + (1 + 6 * k + j) := by
        omega
      have i2 : 6 + 6 * k + j = 5 + (1 + 6 * k + j) := by omega
      rw [i1, i2]
      exact hw.atts _ (by omega)
    have el : argItems A = (List.range (qwordAt A 5).toNat).map (argItem A) := by
      unfold argItems
      rw [show min (argCount A) blockAttCapacity = (qwordAt A 5).toNat from Nat.min_eq_left hc]
    rw [e, ← filterMap_of_forall₂ hatts, el, List.filterMap_map]
    rfl
  have c3 : qwordAt B' (metaAt N + metaDeclAt) = qwordAt D 0 := hw.decls 0 (by decide)
  have e3 : ((List.range (qwordAt B' (metaAt N + metaDeclAt)).toNat).filterMap fun k =>
      declAt n B' (metaAt N + metaDeclAt + 1 + declQwords * k)) =
      (List.range (payloadCount D)).filterMap fun k => declAt n D (1 + declQwords * k) := by
    rw [c3]
    refine List.filterMap_congr fun k hk => ?_
    have hk' : k < (qwordAt D 0).toNat := List.mem_range.1 hk
    have hq : declQwords * k = 4 * k := rfl
    refine declAt_eq fun j hj => ?_
    have i1 : metaAt N + metaDeclAt + 1 + declQwords * k + j =
        786774 + 117 * N + 50 + (1 + 4 * k + j) := by omega
    rw [i1]
    exact hw.decls _ (by omega)
  have e4 : stampAt B' (metaAt N + metaStampAt) = ⊥ := by
    unfold stampAt
    exact ite_eq_left hw.stamp.1
  show BlockMetadata.mk _ _ _ _ = BlockMetadata.mk _ _ _ _
  rw [e1, e2, e3, e4]

/-! ## The concrete state after the block is added -/

section
variable {P : Params} {A D B B₂ : List UInt8} {i : Nat}

/-- What is common to the three readings: the part of `Σ` of `B₂` is that of the concrete state the
block handler left, and its quadwords after the part of `Σ`, but for the metadata of the new block,
are those of the concrete state before the call. -/
private theorem written_parts (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hI : Inv P.n B) (h : Accepts P.n A B i)
    (hw : MetadataWritten A D (acceptedState P.n P.δt A B i) B₂ (blockCount B)) :
    (∀ j, j < sigmaQwords → qwordAt B₂ j = qwordAt (acceptedState P.n P.δt A B i) j) ∧
    blockCount B₂ = blockCount B + 1 ∧
    ∀ j, sigmaQwords ≤ j → j < metaAt (blockCount B) ∨ metaAt (blockCount B) + metaQwords ≤ j →
      qwordAt B₂ j = qwordAt B j := by
  have h1 : sigmaQwords = 786774 := rfl
  have h2 : metaQwords = 117 := rfl
  have hm : metaAt (blockCount B) = 786774 + 117 * blockCount B := rfl
  have hσ : ∀ j, j < sigmaQwords → qwordAt B₂ j = qwordAt (acceptedState P.n P.δt A B i) j :=
    fun j hj => hw.rest j (.inl (by omega))
  refine ⟨hσ, ?_, fun j hj hout => ?_⟩
  · rw [blockCount_of_sigma hσ, blockCount_acceptedState hN hB hI.attCount_le h]
  · rw [hw.rest j (by omega), qwordAt_acceptedState_after hN hB hI.attCount_le h hj]

/-- **The abstract value after the block is added.** For a concrete state `B` that satisfies the
representation invariant, a block argument `A` the procedure of the block handler accepts, whose
abstract value is `a`, and an AC payload argument `D` whose abstract value is `d`: the concrete
state `B₂`, which is the one the block handler left with the metadata of the new block written, has
the abstract value `blockAdded` of the abstract value of `B`, the part of `Σ` the block handler
left, and the metadata of the two arguments. -/
theorem absNodeValue_blockAdded {a : BlockArg P.n} {d : List (AC.Vote P.n × Bool)}
    (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes) (hI : InvNode P.n B)
    (h : Accepts P.n A B i) (ha : absArg P.n A = some a) (hd : absPayloadArg P.n D = some d)
    (hw : MetadataWritten A D (acceptedState P.n P.δt A B i) B₂ (blockCount B)) :
    absNodeValue P.n B₂ = blockAdded (absNodeValue P.n B)
      (absValue P.n (acceptedState P.n P.δt A B i)) ⟨a.slot, a.atts, d, ⊥⟩ := by
  have h2 : metaQwords = 117 := rfl
  have h3 : blockCapacity = 16 := rfl
  have h4 : recordAt = 788646 := rfl
  have h5 : sigmaQwords = 786774 := rfl
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  have hm : ∀ k, metaAt k = 786774 + 117 * k := fun _ => rfl
  obtain ⟨hσ, hcnt, hold⟩ := written_parts hN hB hI.sigma h hw
  have e1 := absValue_of_sigma hN (Inv_acceptedState_params P hN hB hI.sigma h) hσ
  have eo : (List.range (blockCount B)).map (blockMetadata P.n B₂) =
      (List.range (blockCount B)).map (blockMetadata P.n B) :=
    List.map_congr_left fun k hk => by
      have hk' := List.mem_range.1 hk
      have hmk := hm k
      have hmc := hm (blockCount B)
      exact blockMetadata_congr (fun x hx => hold _ (by omega) (by omega))
        (hI.carried k hk').1 (hI.declared k hk').1
  have e2 : (List.range (blockCount B₂)).map (blockMetadata P.n B₂) =
      (List.range (blockCount B)).map (blockMetadata P.n B) ++ [⟨a.slot, a.atts, d, ⊥⟩] := by
    rw [hcnt, List.range_succ, List.map_append, eo, List.map_cons, List.map_nil,
      blockMetadata_written hw ha h.1.1 hd]
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := parts_of_record P.n (B := B) (B' := B₂)
    fun j hj => hold j (by omega) (.inr (by have := hm (blockCount B); omega))
  show AbsNodeValue.mk _ _ _ _ _ _ _ _ _ _ _ = _
  rw [e1, e2, t1, t2, t3, t3, t4, t5, t6, t7, t8]
  rfl

/-- **The representation invariant after the block is added**, with all the parts of a concrete
state, when the checks of the procedure passed (`NodeBlockChecks`, for the slot `σ` of the call):
the metadata of the new block has no more attestations and declared head votes than the
capacities, each has its `val` below `n`, and each declared head vote is of the slot before that of
the block. -/
theorem InvNode_blockAdded {σ : BitVec 64} (hN : P.n ≤ validatorLimit)
    (hB : B.length = stateBytes) (hI : InvNode P.n B) (h : Accepts P.n A B i)
    (hck : NodeBlockChecks P.n B A D σ)
    (hw : MetadataWritten A D (acceptedState P.n P.δt A B i) B₂ (blockCount B)) :
    InvNode P.n B₂ := by
  have h2 : metaQwords = 117 := rfl
  have h3 : blockCapacity = 16 := rfl
  have h4 : recordAt = 788646 := rfl
  have h5 : sigmaQwords = 786774 := rfl
  have h6 : metaDeclAt = 50 := rfl
  have h7 : blockAttCapacity = 8 := rfl
  have h8 : declCapacity = 16 := rfl
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  have hm : ∀ k, metaAt k = 786774 + 117 * k := fun _ => rfl
  have hmc := hm (blockCount B)
  obtain ⟨hs, hdc, hdv, -⟩ := hck
  obtain ⟨a, ha⟩ := absArg_of_argChecked h.1
  have hd0 : absPayloadArg P.n D ≠ none := fun hn => by
    rcases absPayloadArg_eq_none_iff.1 hn with x | ⟨k, hk, hle⟩
    · exact absurd hdc (Nat.not_le.2 x)
    · exact absurd (hdv k hk).1 (Nat.not_lt.2 hle)
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hd0
  obtain ⟨hσ, hcnt, hold⟩ := written_parts hN hB hI.sigma h hw
  have hrec : ∀ j, recordAt ≤ j → qwordAt B₂ j = qwordAt B j := fun j hj =>
    hold j (by omega) (.inr (by omega))
  have hmeta : ∀ k x, k < blockCount B → x < metaQwords →
      qwordAt B₂ (metaAt k + x) = qwordAt B (metaAt k + x) := fun k x hk hx => by
    have hmk := hm k
    exact hold _ (by omega) (by omega)
  have r1 : ∀ k, recordAt ≤ recordItemAt k := fun k => by
    show recordAt ≤ recordAt + 1 + recordQwords * k
    omega
  have p1 : ∀ k, recordAt ≤ poolAt k := fun k => by
    have : recordAt ≤ acAt := by decide
    show recordAt ≤ acAt + 1 + poolQwords * k
    omega
  refine ⟨(Inv_acceptedState_params P hN hB hI.sigma h).of_sigma hσ, ?_, fun k hk => ?_,
    fun k hk => ?_, ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · rw [absNodeValue_blockAdded hN hB hI h ha hd hw]
    intro f hf x hx
    rcases List.mem_append.1 hf with hf | hf
    · exact hI.declSlots f hf x hx
    · rw [List.mem_singleton.1 hf] at hx ⊢
      obtain ⟨k, hk, hk2⟩ := slot_of_mem_absPayloadArg hd hx
      show x.1.slot + 1 = a.slot
      rw [hk2, (absArg_eq_some ha).2.2.1]
      exact (hdv k hk).2
  · rw [hcnt] at hk
    by_cases hkc : k < blockCount B
    · obtain ⟨c1, c2⟩ := hI.carried k hkc
      rw [hmeta k 1 hkc (by decide)]
      refine ⟨c1, fun j hj => ?_⟩
      have hq : itemQwords * j = 6 * j := rfl
      show (qwordAt B₂ (metaAt k + 2 + itemQwords * j)).toNat < P.n
      have e : metaAt k + 2 + itemQwords * j = metaAt k + (2 + 6 * j) := by omega
      rw [e, hmeta k _ hkc (by omega), ← e]
      exact c2 j hj
    · have ek : k = blockCount B := by omega
      subst ek
      have c2 : qwordAt B₂ (metaAt (blockCount B) + 1) = qwordAt A 5 := hw.atts 0 (by decide)
      rw [c2]
      have hcA : (qwordAt A 5).toNat ≤ 8 := h.1.1
      refine ⟨h.1.1, fun j hj => ?_⟩
      have hq : itemQwords * j = 6 * j := rfl
      show (qwordAt B₂ (metaAt (blockCount B) + 2 + itemQwords * j)).toNat < P.n
      rw [show metaAt (blockCount B) + 2 + itemQwords * j =
          786774 + 117 * blockCount B + 1 + (1 + 6 * j) by omega, hw.atts _ (by omega),
        show 5 + (1 + 6 * j) = 6 + 6 * j by omega]
      exact h.1.2.2.2.2 j hj
  · rw [hcnt] at hk
    by_cases hkc : k < blockCount B
    · obtain ⟨c1, c2⟩ := hI.declared k hkc
      rw [hmeta k metaDeclAt hkc (by decide)]
      refine ⟨c1, fun j hj => ?_⟩
      have hq : declQwords * j = 4 * j := rfl
      rw [show metaAt k + metaDeclAt + 1 + declQwords * j = metaAt k + (51 + 4 * j) by omega,
        hmeta k _ hkc (by omega)]
      have := c2 j hj
      rw [show metaAt k + metaDeclAt + 1 + declQwords * j = metaAt k + (51 + 4 * j) by omega]
        at this
      exact this
    · have ek : k = blockCount B := by omega
      subst ek
      have c3 : qwordAt B₂ (metaAt (blockCount B) + metaDeclAt) = qwordAt D 0 :=
        hw.decls 0 (by decide)
      rw [c3]
      refine ⟨hdc, fun j hj => ?_⟩
      have hq : declQwords * j = 4 * j := rfl
      rw [show metaAt (blockCount B) + metaDeclAt + 1 + declQwords * j =
          786774 + 117 * blockCount B + 50 + (1 + 4 * j) by omega, hw.decls _ (by omega)]
      exact (hdv j hj).1
  · rw [hrec _ (Nat.le_refl _)]
    exact hI.recordCount_le
  · rw [hrec _ (Nat.le_refl _)] at hk
    rw [hrec _ (Nat.le_trans (r1 k) (Nat.le_add_right _ _))]
    exact hI.timeoutCount_le k hk
  · obtain ⟨c1, c2⟩ := hI.pools k hk
    rw [hrec _ (p1 k)]
    refine ⟨c1, fun j hj => ?_⟩
    rw [hrec _ (Nat.le_trans (p1 k) (by omega))]
    exact c2 j hj
  · rw [hrec _ (by decide)]
    exact hI.lockCount_le

/-- **The concrete state after the block is added has a block with the root of `F`**, when the
concrete state before the call has one: the block handler leaves the root of `F`, or moves it to an
ancestor of the root of `J` in the tree with the new block. -/
theorem rootF_blockAdded (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hI : Inv P.n B) (h : Accepts P.n A B i)
    (hw : MetadataWritten A D (acceptedState P.n P.δt A B i) B₂ (blockCount B))
    (hF : ∃ k, k < blockCount B ∧ blockRoot B k = rootF B) :
    ∃ k, k < blockCount B₂ ∧ blockRoot B₂ k = rootF B₂ := by
  have h3 : blockCapacity = 16 := rfl
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  obtain ⟨hσ, hcnt, -⟩ := written_parts hN hB hI h hw
  have hbc := blockCount_acceptedState (δt := P.δt) hN hB hI.attCount_le h
  have h1 : ∃ k, k < blockCount B + 1 ∧
      blockRoot (acceptedState P.n P.δt A B i) k = rootF (acceptedState P.n P.δt A B i) := by
    obtain ⟨-, -, ef⟩ := caches_acceptedState (δt := P.δt) hN hB hI.attCount_le h
    rw [ef]
    unfold newF
    split
    · next hcond =>
      obtain ⟨k, hk, e⟩ := mem_tree_root (anc_mem_left hcond.2.2.1)
      exact ⟨k, by rw [hbc] at hk; exact hk, e⟩
    · obtain ⟨k, hk, e⟩ := hF
      exact ⟨k, by omega, (blockRoot_acceptedState hN hB hI.attCount_le h hk).trans e⟩
  obtain ⟨k, hk, e⟩ := h1
  refine ⟨k, by rw [hcnt]; exact hk, ?_⟩
  rw [blockRoot_of_sigma hσ (by omega), e]
  exact (congrArg BitVec.toNat (hσ (attQwords + 1) (by decide))).symm

/-- **The block is added in the quadwords that adding a block can write**: the concrete state after
has the length of the one before the call, and the quadwords of the two that differ are of those
the call copied (`BlockWritten`). -/
theorem unwritten_blockAdded (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hI : Inv P.n B) (h : Accepts P.n A B i)
    (hw : MetadataWritten A D (acceptedState P.n P.δt A B i) B₂ (blockCount B)) :
    B₂.length = B.length ∧
      ∀ x, ¬ BlockWritten (blockCount B) x → qwordAt B₂ x = qwordAt B x := by
  have h3 : blockCapacity = 16 := rfl
  have h4 : blockQwords = 49167 := rfl
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  have hb : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  refine ⟨hw.length.trans ((length_acceptedState hN hB hI.attCount_le h).trans hB.symm),
    fun x hx => ?_⟩
  have g1 : ¬ x < 102 := fun g => hx (.inl g)
  have g2 : ¬ (102 + 49167 * blockCount B ≤ x ∧ x < 102 + 49167 * blockCount B + 49167) :=
    fun g => hx (.inr ⟨hc, .inl g⟩)
  have g3 : ¬ (786774 + 117 * blockCount B ≤ x ∧ x < 786774 + 117 * blockCount B + 117) :=
    fun g => hx (.inr ⟨hc, .inr g⟩)
  rw [hw.rest x (by omega)]
  by_cases g4 : x < 102 + 49167 * blockCount B
  · exact qwordAt_acceptedState_old hN hB hI.attCount_le h (by omega) (by omega)
  · exact qwordAt_acceptedState_past hN hB hI.attCount_le h (by omega)

end

end GoldilocksAsm
