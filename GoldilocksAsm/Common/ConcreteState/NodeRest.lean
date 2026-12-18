module

public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers

/-! # A change of the attestations alone, with all the parts of a concrete state

The attestation procedure writes only the attestations of a concrete state, and leaves the rest of
it (`rest`, `Common/ConcreteState/Basic.lean`) as it was. This file proves that everything but the
attestations then reads the same (`absNodeValue_of_rest`), that the
representation invariant with all the parts is kept (`InvNode.of_rest`), and that the abstraction
relation with the node state follows the node handler of an attestation (`AbsNode.onAttestation`).
Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

variable {B B' : List UInt8}

private theorem le_metaAt (i k : Nat) : attQwords ≤ metaAt i + k := by
  have h1 : attQwords = 97 := rfl
  have h2 : metaAt i = 786774 + 117 * i := rfl
  omega

private theorem le_recordItemAt (i k : Nat) : attQwords ≤ recordItemAt i + k := by
  have h1 : attQwords = 97 := rfl
  have h2 : recordItemAt i = 788646 + 1 + recordQwords * i := rfl
  omega

private theorem le_poolAt (i k : Nat) : attQwords ≤ poolAt i + k := by
  have h1 : attQwords = 97 := rfl
  have h2 : poolAt i = 788679 + 1 + poolQwords * i := rfl
  omega

private theorem itemAt_of_rest (h : rest B' = rest B) {j : Nat} (hj : attQwords ≤ j) :
    itemAt B' j = itemAt B j := by
  have q : ∀ k, qwordAt B' (j + k) = qwordAt B (j + k) := fun k =>
    qwordAt_of_rest h (Nat.le_trans hj (Nat.le_add_right _ _))
  simp only [itemAt, q, qwordAt_of_rest h hj]

private theorem optionAt_of_rest (h : rest B' = rest B) {j : Nat} (hj : attQwords ≤ j) :
    optionAt B' j = optionAt B j := by
  simp only [optionAt, qwordAt_of_rest h hj,
    qwordAt_of_rest h (Nat.le_trans hj (Nat.le_add_right j 1))]

private theorem blockMetadata_of_rest (n : Nat) (h : rest B' = rest B) (i : Nat) :
    blockMetadata n B' i = blockMetadata n B i := by
  have q : ∀ k, qwordAt B' (metaAt i + k) = qwordAt B (metaAt i + k) := fun k =>
    qwordAt_of_rest h (le_metaAt i k)
  have q0 : qwordAt B' (metaAt i) = qwordAt B (metaAt i) := q 0
  have w : ∀ k, itemAt B' (metaAt i + k) = itemAt B (metaAt i + k) := fun k =>
    itemAt_of_rest h (le_metaAt i k)
  simp only [blockMetadata, declAt, stampAt, Nat.add_assoc, q, q0, w]

private theorem recordItem_of_rest (h : rest B' = rest B) (i : Nat) :
    recordItem B' i = recordItem B i := by
  have q : ∀ k, qwordAt B' (recordItemAt i + k) = qwordAt B (recordItemAt i + k) := fun k =>
    qwordAt_of_rest h (le_recordItemAt i k)
  have q0 : qwordAt B' (recordItemAt i) = qwordAt B (recordItemAt i) := q 0
  have o : ∀ k, optionAt B' (recordItemAt i + k) = optionAt B (recordItemAt i + k) := fun k =>
    optionAt_of_rest h (le_recordItemAt i k)
  simp only [recordItem, Nat.add_assoc, q, q0, o]

/-- The abstract value of a concrete state with all its parts, when the rest of the concrete state
is the same: only the attestations can differ. -/
theorem absNodeValue_of_rest (n : Nat) (h : rest B' = rest B) :
    absNodeValue n B' = { absNodeValue n B with
      sigma := { absValue n B with atts := atts n B' } } := by
  have q : ∀ {j}, attQwords ≤ j → qwordAt B' j = qwordAt B j := fun hj => qwordAt_of_rest h hj
  have qp : ∀ i k, qwordAt B' (poolAt i + k) = qwordAt B (poolAt i + k) := fun i k =>
    q (le_poolAt i k)
  have qp0 : ∀ i, qwordAt B' (poolAt i) = qwordAt B (poolAt i) := fun i => qp i 0
  have ql : ∀ k, qwordAt B' (locksAt + k) = qwordAt B (locksAt + k) := fun k =>
    q (Nat.le_trans (by decide : attQwords ≤ locksAt) (Nat.le_add_right _ _))
  have ql0 : qwordAt B' locksAt = qwordAt B locksAt := ql 0
  have os : ∀ k, optionAt B' (savedAt + k) = optionAt B (savedAt + k) := fun k =>
    optionAt_of_rest h (Nat.le_trans (by decide : attQwords ≤ savedAt) (Nat.le_add_right _ _))
  have ec : ∀ i, blockChain n B' i = blockChain n B i := fun i => by
    unfold blockChain; rw [chainAt_of_rest h (le_blockAt i 3)]
  have eσ : absValue n B' = { absValue n B with atts := atts n B' } := by
    simp only [absValue, rootF, rootJ, heightJ, heightMax, blockCount_of_rest h,
      blockRoot_of_rest h, blockParent_of_rest h, ec, q (Nat.le_add_right attQwords _)]
  have em : currentSlot B' = currentSlot B := by
    simp only [currentSlot, q (by decide : attQwords ≤ acAt)]
  unfold absNodeValue
  rw [eσ, em]
  simp only [poolVotes, recordItems, savedRoots, lockItems, blockCount_of_rest h,
    funext (blockMetadata_of_rest n h), funext (recordItem_of_rest h), Nat.add_assoc, qp, qp0,
    ql, ql0, os, q (by decide : attQwords ≤ recordAt),
    q (by decide : attQwords ≤ latestConfirmedAt),
    optionAt_of_rest h (by decide : attQwords ≤ votedSlotAt),
    optionAt_of_rest h (by decide : attQwords ≤ restartTimeAt)]

/-- A change of the attestations alone that keeps the representation invariant of the part of `Σ`
keeps the representation invariant with all the parts of a concrete state. -/
theorem InvNode.of_rest {n : Nat} (hI : InvNode n B) (h : rest B' = rest B) (hσ : Inv n B') :
    InvNode n B' := by
  have q : ∀ {j}, attQwords ≤ j → qwordAt B' j = qwordAt B j := fun hj => qwordAt_of_rest h hj
  have qm : ∀ i k, qwordAt B' (metaAt i + k) = qwordAt B (metaAt i + k) := fun i k =>
    q (le_metaAt i k)
  have w : ∀ i k, itemAt B' (metaAt i + k) = itemAt B (metaAt i + k) := fun i k =>
    itemAt_of_rest h (le_metaAt i k)
  have qr : ∀ i k, qwordAt B' (recordItemAt i + k) = qwordAt B (recordItemAt i + k) := fun i k =>
    q (le_recordItemAt i k)
  have qp : ∀ i k, qwordAt B' (poolAt i + k) = qwordAt B (poolAt i + k) := fun i k =>
    q (le_poolAt i k)
  have qp0 : ∀ i, qwordAt B' (poolAt i) = qwordAt B (poolAt i) := fun i => qp i 0
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  refine ⟨hσ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold DeclSlots
    rw [absNodeValue_of_rest n h]; exact h2
  · simpa only [blockCount_of_rest h, Nat.add_assoc, qm, w] using h3
  · simpa only [blockCount_of_rest h, Nat.add_assoc, qm] using h4
  · rw [q (by decide)]; exact h5
  · simpa only [q (by decide : attQwords ≤ recordAt), qr] using h6
  · simpa only [Nat.add_assoc, qp, qp0] using h7
  · rw [q (by decide)]; exact h8

/-- The abstraction relation with the node state follows the node handler of an attestation: if
`B'` has the rest of `B`, and its part of `Σ` is in the abstraction relation with the store after
`Store.onAttestation`, then `B'` is in the abstraction relation with the node state
`Node.onAttestation` returns. -/
theorem AbsNode.onAttestation {sp : AC.ACParams}
    {st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))} {a : FG.Att sp.n}
    (hA : AbsNode sp B st) (h : rest B' = rest B)
    (hσ : Abs B' (Store.onAttestation st.fg a)) :
    AbsNode sp B' (Node.onAttestation st a).1 := by
  have hb : (Store.onAttestation st.fg a).blocks = st.fg.blocks := by
    unfold Store.onAttestation; split <;> rfl
  obtain ⟨-, hm, hr, hac⟩ := hA
  refine ⟨hσ, ?_, ?_, ?_⟩
  · show AbsMeta (absNodeValue sp.n B') (Store.onAttestation st.fg a)
    rw [absNodeValue_of_rest sp.n h]
    unfold AbsMeta
    rw [hb]; exact hm
  · rw [absNodeValue_of_rest sp.n h]; exact hr
  · rw [absNodeValue_of_rest sp.n h]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hac
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

end GoldilocksAsm
