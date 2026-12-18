module

public import GoldilocksAsm.Common.ConcreteState.Basic

/-! # The abstraction relation

`Common/ConcreteState/Basic.lean` reads the attestations of a concrete state, and the `root` and
`parent` of its blocks. This file reads the rest of it as values of the abstract specification: the
roots of `F` and `J`, `hj`, `hmax`, and the chain state of each block (the layout is in
`Common/Layout.lean`). With that it defines the abstraction relation between the contents of a
concrete state and the stores of the abstract specification (`Abs`), and proves that a change of the
attestations alone keeps the rest of the relation (`Abs.of_rest`, `Abs.onAttestation`). Nothing here
depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## Reading the rest of a concrete state -/

/-- The root of `F` in a concrete state. -/
def rootF (B : List UInt8) : Nat := (qwordAt B (attQwords + 1)).toNat

/-- The root of `J` in a concrete state. -/
def rootJ (B : List UInt8) : Nat := (qwordAt B (attQwords + 2)).toNat

/-- `hj` in a concrete state: the height of `J`. -/
def heightJ (B : List UInt8) : Nat := (qwordAt B (attQwords + 3)).toNat

/-- `hmax` in a concrete state: the greatest height of the chain states of its blocks. -/
def heightMax (B : List UInt8) : Nat := (qwordAt B (attQwords + 4)).toNat

/-- The set of validators that the quadwords from index `j` on stand for: validator `v` is in it
when bit `v % 64` of the quadword at `j + v / 64` is set. -/
def bitSet (n : Nat) (B : List UInt8) (j : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun v => (qwordAt B (j + v.val / 64)).getLsbD (v.val % 64)

/-- The chain state that the quadwords from index `c` on stand for: nine quadwords, the number of
pending pairs (zero, or else one), the pending pair, and three sets of validators. The set `fin`
is kept for the height of the pending pair only; at every other height it reads as empty. -/
def chainAt (n : Nat) (B : List UInt8) (c : Nat) : FG.ChainState n where
  L := (qwordAt B c).toNat
  s := (qwordAt B (c + 1)).toNat
  h := (qwordAt B (c + 2)).toNat
  Th := (qwordAt B (c + 3)).toNat
  ThSlot := (qwordAt B (c + 4)).toNat
  J := (qwordAt B (c + 5)).toNat
  hj := (qwordAt B (c + 6)).toNat
  F := (qwordAt B (c + 7)).toNat
  hF := (qwordAt B (c + 8)).toNat
  pending :=
    if qwordAt B (c + 9) = 0#64 then []
      else [((qwordAt B (c + 10)).toNat, (qwordAt B (c + 11)).toNat)]
  target := bitSet n B (c + 12)
  prog := bitSet n B (c + 12 + setQwords)
  fin := fun j =>
    if qwordAt B (c + 9) ≠ 0#64 ∧ j = (qwordAt B (c + 10)).toNat then
      bitSet n B (c + 12 + 2 * setQwords)
    else ∅

/-- The chain state of the block at index `i` of a concrete state. -/
def blockChain (n : Nat) (B : List UInt8) (i : Nat) : FG.ChainState n := chainAt n B (blockAt i + 3)

/-! ## The abstraction relation -/

/-- Two chain states are the same as far as a concrete state keeps them: every field but `fin` is
equal, and `fin` is equal at the heights of the pending pairs. -/
def SameChain {n : Nat} (σ τ : FG.ChainState n) : Prop :=
  { σ with fin := τ.fin } = τ ∧ ∀ p ∈ σ.pending, σ.fin p.1 = τ.fin p.1

/-- **The abstraction relation**, between the contents of a concrete state and a store of the
abstract specification.

The other parts of the store are not constrained: the `slot`, `proposer`, `input` and payloads of
its blocks, `σ` at the roots that have no block, and `fin` at the heights that are not pending. -/
structure Abs {P : Params} {ACP : Type} (B : List UInt8) (st : Store P ACP) : Prop where
  /-- The abstract value of the attestations of the concrete state is the `atts` of the store. -/
  atts_eq : atts P.n B = st.atts
  /-- The roots of the blocks of the concrete state are exactly the roots at which `blocks` of the
  store has a block. -/
  roots : ∀ r, (st.blocks r).isSome ↔ ∃ i, i < blockCount B ∧ blockRoot B i = r
  /-- The block the store has at the root of each block of the concrete state has that `root` and
  the `parent` the concrete state gives it, and the chain state of the block in the concrete state
  and `σ` of the store at its root are the same as far as a concrete state keeps them
  (`SameChain`). -/
  blocks : ∀ i, i < blockCount B → ∃ X, st.blocks (blockRoot B i) = some X ∧
    X.root = blockRoot B i ∧ X.parent = blockParent B i ∧
    SameChain (blockChain P.n B i) (st.σ (blockRoot B i))
  /-- The root of `F` in the concrete state is that of `F` of the store, a block `blocks` of the
  store has. -/
  finalized : rootF B = st.F.root ∧ st.blocks st.F.root = some st.F
  /-- The root of `J` in the concrete state is that of `J` of the store, a block `blocks` of the
  store has. -/
  justified : rootJ B = st.J.root ∧ st.blocks st.J.root = some st.J
  /-- `hj` in the concrete state is that of the store. -/
  hj_eq : heightJ B = st.hj
  /-- `hmax` in the concrete state is that of the store. -/
  hmax_eq : heightMax B = st.hmax

/-! ## The rest of a concrete state decides all but the attestations -/

theorem bitSet_of_rest {n : Nat} {B B' : List UInt8} (h : rest B' = rest B) {j : Nat}
    (hj : attQwords ≤ j) : bitSet n B' j = bitSet n B j := by
  unfold bitSet
  refine Finset.filter_congr fun v _ => ?_
  rw [qwordAt_of_rest h (Nat.le_trans hj (Nat.le_add_right _ _))]

theorem chainAt_of_rest {n : Nat} {B B' : List UInt8} (h : rest B' = rest B) {c : Nat}
    (hc : attQwords ≤ c) : chainAt n B' c = chainAt n B c := by
  have q : ∀ k, qwordAt B' (c + k) = qwordAt B (c + k) := fun k =>
    qwordAt_of_rest h (Nat.le_trans hc (Nat.le_add_right _ _))
  have q0 : qwordAt B' c = qwordAt B c := qwordAt_of_rest h hc
  have b : ∀ k, bitSet n B' (c + k) = bitSet n B (c + k) := fun k =>
    bitSet_of_rest h (Nat.le_trans hc (Nat.le_add_right _ _))
  simp only [chainAt, q, q0, b, Nat.add_assoc]

/-- The abstraction relation, but for the attestations, depends only on the rest of the concrete
state and on the fields of the store other than `atts`. -/
theorem Abs.of_rest {P : Params} {ACP : Type} {B B' : List UInt8} {st st' : Store P ACP}
    (hA : Abs B st) (hr : rest B' = rest B) (ha : atts P.n B' = st'.atts)
    (hb : st'.blocks = st.blocks) (hσ : st'.σ = st.σ) (hF : st'.F = st.F) (hJ : st'.J = st.J)
    (hhj : st'.hj = st.hj) (hm : st'.hmax = st.hmax) : Abs B' st' := by
  have eC := blockCount_of_rest hr
  have eR := blockRoot_of_rest hr
  have eP := blockParent_of_rest hr
  have eS : ∀ i, blockChain P.n B' i = blockChain P.n B i := fun i => by
    unfold blockChain; rw [chainAt_of_rest hr (le_blockAt i 3)]
  have e1 : rootF B' = rootF B := by
    unfold rootF; rw [qwordAt_of_rest hr (Nat.le_add_right _ _)]
  have e2 : rootJ B' = rootJ B := by
    unfold rootJ; rw [qwordAt_of_rest hr (Nat.le_add_right _ _)]
  have e3 : heightJ B' = heightJ B := by
    unfold heightJ; rw [qwordAt_of_rest hr (Nat.le_add_right _ _)]
  have e4 : heightMax B' = heightMax B := by
    unfold heightMax; rw [qwordAt_of_rest hr (Nat.le_add_right _ _)]
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := hA
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eC, eR, eP, eS, e1, e2, e3, e4, hb, hσ, hF, hJ, hhj, hm] <;> assumption

/-- The abstraction relation follows the step of the abstract specification for an attestation: if
`B'` has the rest of `B`, and the abstract value of the attestations of `B'` is the `atts` after
`Store.onAttestation` from the store whose `atts` is the abstract value of the attestations of `B`,
then `B'` is related to `Store.onAttestation st a` for every store `st` that `B` is related to. -/
theorem Abs.onAttestation {P : Params} {ACP : Type} (acp₀ : ACP) {B B' : List UInt8}
    {st : Store P ACP} {a : FG.Att P.n} (hA : Abs B st) (hr : rest B' = rest B)
    (h : atts P.n B' = (Store.onAttestation (absStore (P := P) acp₀ B) a).atts) :
    Abs B' (Store.onAttestation st a) := by
  rw [atts_onAttestation] at h
  have hat : atts P.n B = st.atts := hA.atts_eq
  unfold Store.onAttestation
  by_cases hm : a ∈ st.atts
  · have hm' : a ∈ atts P.n B := by rw [hat]; exact hm
    rw [ite_eq_left hm'] at h
    rw [ite_eq_left hm]
    exact hA.of_rest hr (h.trans hat) rfl rfl rfl rfl rfl rfl
  · have hm' : ¬ a ∈ atts P.n B := by rw [hat]; exact hm
    rw [ite_eq_right hm'] at h
    rw [ite_eq_right hm]
    exact hA.of_rest hr (by rw [h, hat]) rfl rfl rfl rfl rfl rfl

end GoldilocksAsm
