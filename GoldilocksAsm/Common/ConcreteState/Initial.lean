module

public import GoldilocksAsm.Common.ConcreteState.Abstraction

/-! # The initial concrete state

The concrete state every run starts from (`initState`): genesis alone, no attestations, an empty
record, and the initial state of the AC. It satisfies the representation invariant (`Inv_init`) and
is in the abstraction relation with the initial store of the abstract specification (`Abs_init`).
Its six megabytes are zeros but for eleven quadwords, and the proofs read it through those eleven
(`qwordAt_initBytes`), never by evaluating the bytes. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The quadwords of the initial concrete state that are not zero, for the genesis root `g`: one
block, which is genesis, with the initial chain state (`L`, `Th`, `J` and `F` are `g`, and `h` is
1); `F` and `J` are `g`; `hmax` is 1; and `latest_confirmed` is `g`. Everything else is zero: the
metadata of genesis (the slot 0, no attestations, no declared head votes, received at −∞), no
heights of the record, `m`, the pools, `saved`, the locks, and neither a `voted_slot` nor a
`restart_time`. -/
def initQwords (g : BitVec 64) : List (Nat × BitVec 64) :=
  [(attQwords, 1#64), (attQwords + 1, g), (attQwords + 2, g), (attQwords + 4, 1#64),
   (blockAt 0, g), (blockAt 0 + 3, g), (blockAt 0 + 3 + 2, 1#64), (blockAt 0 + 3 + 3, g),
   (blockAt 0 + 3 + 5, g), (blockAt 0 + 3 + 7, g), (latestConfirmedAt, g)]

/-- The contents of the initial concrete state for the genesis root `g`: zeros but for
`initQwords`. -/
def initBytes (g : Nat) : List UInt8 :=
  writes (List.replicate stateBytes 0) (initQwords (BitVec.ofNat 64 g))

theorem initQwords_lt (g : BitVec 64) :
    ∀ e ∈ initQwords g, e.1 < blockAt 0 + 3 + 9 ∨ e.1 = latestConfirmedAt := by
  intro e he
  simp only [initQwords, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .inl (by dsimp only; decide) | exact .inr rfl

theorem initQwords_le (g : BitVec 64) :
    ∀ e ∈ initQwords g, 8 * e.1 + 8 ≤ (List.replicate stateBytes (0 : UInt8)).length := by
  intro e he
  have h := initQwords_lt g e he
  have h1 : blockAt 0 + 3 + 9 = 114 := rfl
  have h2 : stateBytes = 6310912 := rfl
  have h3 : latestConfirmedAt = 788859 := rfl
  rw [List.length_replicate, h2]
  omega

theorem length_initBytes (g : Nat) : (initBytes g).length = stateBytes := by
  rw [initBytes, length_writes _ (initQwords_le _), List.length_replicate]

/-- A quadword of the initial concrete state is the one `initQwords` gives for its index, and zero
when it gives none. -/
theorem qwordAt_initBytes (g i : Nat) :
    qwordAt (initBytes g) i = ((initQwords (BitVec.ofNat 64 g)).lookup i).getD 0#64 := by
  rw [initBytes, qwordAt_writes i _ (initQwords_le _), qwordAt_zeros]

theorem qwordAt_initBytes_zero (g : Nat) {i : Nat} (hi : blockAt 0 + 3 + 9 ≤ i)
    (hl : i ≠ latestConfirmedAt) : qwordAt (initBytes g) i = 0#64 := by
  have hn : (initQwords (BitVec.ofNat 64 g)).lookup i = none := by
    rw [List.lookup_eq_none_iff]
    intro e he
    have := initQwords_lt _ e he
    have h : i ≠ e.1 := by omega
    simp [h]
  rw [qwordAt_initBytes, hn]; rfl

theorem bitSet_initBytes {n : Nat} (hn : n ≤ validatorLimit) (g : Nat) {j : Nat}
    (hj : blockAt 0 + 3 + 9 ≤ j) (hl : j + setQwords ≤ latestConfirmedAt) :
    bitSet n (initBytes g) j = ∅ := by
  unfold bitSet
  refine Finset.filter_eq_empty_iff.2 fun v _ => ?_
  have hv : v.val / 64 < setQwords := by
    have h1 : validatorLimit = 1048576 := rfl
    have h2 : setQwords = 16384 := rfl
    have := v.isLt
    omega
  rw [qwordAt_initBytes_zero g (Nat.le_trans hj (Nat.le_add_right _ _)) (by omega)]
  simp only [BitVec.getLsbD_zero, Bool.false_eq_true, not_false_eq_true]

/-- **The initial concrete state** for the genesis root `g`: it holds genesis alone (the root `g`,
no parent, the initial chain state), `F` and `J` are `g`, `hj` is 0, `hmax` is 1, and it has no
attestations. The metadata of genesis is the slot 0, no attestations, no declared head votes, and −∞
as the time it was received. The record has no heights. In the part of `𝒜`, `m` is 0, the pools are
empty, there is no `saved` and no lock, `latest_confirmed` is `g`, and there is neither a
`voted_slot` nor a `restart_time`. -/
def initState (g : Nat) : ConcreteState := ⟨initBytes g, length_initBytes g⟩

/-- The initial concrete state has no attestations. -/
theorem attCount_initBytes (g : Nat) : attCount (initBytes g) = 0 := by
  rw [attCount, qwordAt_initBytes]; rfl

/-- The initial concrete state has one block. -/
theorem blockCount_initBytes (g : Nat) : blockCount (initBytes g) = 1 := by
  rw [blockCount, qwordAt_initBytes]; rfl

/-- **The initial concrete state satisfies the representation invariant**: it has no attestations,
and its one block has no parent, empty sets and the height 1. -/
theorem Inv_init (n g : Nat) : Inv n (initBytes g) := by
  have hp : blockParent (initBytes g) 0 = none := by
    have h0 : qwordAt (initBytes g) (blockAt 0 + 1) = 0#64 := by rw [qwordAt_initBytes]; rfl
    rw [blockParent, ite_eq_left h0]
  refine ⟨by rw [attCount_initBytes]; exact Nat.zero_le _,
    fun i hi => by rw [attCount_initBytes] at hi; exact absurd hi (Nat.not_lt_zero i),
    by rw [blockCount_initBytes]; decide, ?_, fun i hi => ?_⟩
  · rw [tree, blockCount_initBytes]
    show ParentsFirst [(blockRoot (initBytes g) 0, blockParent (initBytes g) 0)]
    rw [hp]
    exact ⟨List.not_mem_nil, fun q hq => absurd hq (by simp), trivial⟩
  · rw [blockCount_initBytes] at hi
    have : i = 0 := by omega
    subst this
    have h3 : latestConfirmedAt = 788859 := rfl
    have h4 : setQwords = 16384 := rfl
    have h5 : blockAt 0 = 102 := rfl
    have hw : ∀ j, blockAt 0 + 3 + 9 ≤ j → j + setQwords ≤ latestConfirmedAt →
        Within n (initBytes g) j := fun j hj hl d hd b _ hbit => by
      rw [qwordAt_initBytes_zero g (Nat.le_trans hj (Nat.le_add_right _ _)) (by omega)] at hbit
      simp only [BitVec.getLsbD_zero, Bool.false_eq_true] at hbit
    refine ⟨⟨hw _ (by omega) (by omega), hw _ (by omega) (by omega),
      hw _ (by omega) (by omega)⟩, ?_⟩
    have h2 : qwordAt (initBytes g) (blockAt 0 + 3 + 2) = 1#64 := by rw [qwordAt_initBytes]; rfl
    rw [h2]; decide

/-- **The initial concrete state is in the abstraction relation with the initial store**, when the
genesis root fits in 64 bits and `n` is at most the upper bound on the number of validators. -/
theorem Abs_init (P : Params) (hn : P.n ≤ validatorLimit) (hg : P.genesisRoot < 2 ^ 64)
    {ACP : Type} (acp₀ : ACP) :
    Abs (initBytes P.genesisRoot) (Store.init (P := P) acp₀) := by
  have hG : (BitVec.ofNat 64 P.genesisRoot).toNat = P.genesisRoot := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hg
  have q : ∀ i v, ((initQwords (BitVec.ofNat 64 P.genesisRoot)).lookup i).getD 0#64 = v →
      qwordAt (initBytes P.genesisRoot) i = v := fun i v h => by rw [qwordAt_initBytes]; exact h
  have hc : blockCount (initBytes P.genesisRoot) = 1 := by
    rw [blockCount, q _ 1#64 rfl]; rfl
  have hr : blockRoot (initBytes P.genesisRoot) 0 = P.genesisRoot := by
    rw [blockRoot, q _ (.ofNat 64 P.genesisRoot) rfl, hG]
  have hblk : (Store.init (P := P) acp₀).blocks P.genesisRoot = some (P.genesisBlock acp₀) := by
    show (if P.genesisRoot = P.genesisRoot then _ else _) = _
    rw [ite_eq_left rfl]
  refine ⟨?_, ?_, ?_, ⟨?_, hblk⟩, ⟨?_, hblk⟩, ?_, ?_⟩
  · unfold atts; rw [attCount_initBytes]; rfl
  · intro r
    rw [hc]
    show (if r = P.genesisRoot then some (P.genesisBlock acp₀) else none).isSome ↔ _
    constructor
    · intro h
      by_cases hrg : r = P.genesisRoot
      · exact ⟨0, Nat.zero_lt_one, by rw [hr, hrg]⟩
      · rw [ite_eq_right hrg] at h; exact absurd h Bool.false_ne_true
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := by omega
      subst this
      rw [hr, ite_eq_left rfl]; rfl
  · intro i hi
    rw [hc] at hi
    have : i = 0 := by omega
    subst this
    refine ⟨P.genesisBlock acp₀, by rw [hr]; exact hblk, by rw [hr]; rfl, ?_, ?_⟩
    · rw [blockParent, q _ 0#64 rfl, ite_eq_left rfl]; rfl
    · rw [hr]
      have h3 : latestConfirmedAt = 788859 := rfl
      have h4 : setQwords = 16384 := rfl
      have h5 : blockAt 0 = 102 := rfl
      have z0 : bitSet P.n (initBytes P.genesisRoot) (blockAt 0 + 3 + 12) = ∅ :=
        bitSet_initBytes hn _ (by omega) (by omega)
      have z1 : bitSet P.n (initBytes P.genesisRoot) (blockAt 0 + 3 + 12 + setQwords) = ∅ :=
        bitSet_initBytes hn _ (by omega) (by omega)
      have z2 : bitSet P.n (initBytes P.genesisRoot) (blockAt 0 + 3 + 12 + 2 * setQwords) = ∅ :=
        bitSet_initBytes hn _ (by omega) (by omega)
      simp only [SameChain, blockChain, chainAt, z0, z1, z2,
        q (blockAt 0 + 3) (.ofNat 64 P.genesisRoot) rfl,
        q (blockAt 0 + 3 + 1) 0#64 rfl, q (blockAt 0 + 3 + 2) 1#64 rfl,
        q (blockAt 0 + 3 + 3) (.ofNat 64 P.genesisRoot) rfl,
        q (blockAt 0 + 3 + 4) 0#64 rfl, q (blockAt 0 + 3 + 5) (.ofNat 64 P.genesisRoot) rfl,
          q (blockAt 0 + 3 + 6) 0#64 rfl,
        q (blockAt 0 + 3 + 7) (.ofNat 64 P.genesisRoot) rfl, q (blockAt 0 + 3 + 8) 0#64 rfl,
          q (blockAt 0 + 3 + 9) 0#64 rfl,
        hG, ↓reduceIte]
      exact ⟨rfl, fun p hp => absurd hp List.not_mem_nil⟩
  · rw [rootF, q _ (.ofNat 64 P.genesisRoot) rfl, hG]; rfl
  · rw [rootJ, q _ (.ofNat 64 P.genesisRoot) rfl, hG]; rfl
  · rw [heightJ, q _ 0#64 rfl]; rfl
  · rw [heightMax, q _ 1#64 rfl]; rfl

end GoldilocksAsm
