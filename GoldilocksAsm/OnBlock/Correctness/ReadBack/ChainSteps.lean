module

public import GoldilocksAsm.OnBlock.Correctness.ReadBack.ConcreteState

/-! # The steps of the state transition, on the quadwords of a chain state

The block procedure writes the chain state of a new block in steps (`OnBlock/Correctness/Model/`): a
copy of the chain state of the parent with the latest block and the slot set, the votes of the
attestations the block carries (`voteItems`), the finality step and the prune (`finalChain`), and
the justification step and the timeout step (`eventChain`). This file reads the quadwords after each
step as a chain state of the abstract specification (`chainAt`), and shows it is what the
corresponding part of `stateTransition` gives. Nothing here depends on the machine.

Two conditions on the quadwords are needed. The procedure counts the validators of a set as the
bits set in its quadwords, so no bit may be set for an index that is not a validator (`Within`).
And it adds one to the height `h` in 64 bits, so `h` must be below the greatest quadword. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## Sets of validators as bits -/

/-- `Within` reads only the quadwords of the set. -/
theorem Within.congr {n : Nat} {X Y : List UInt8} {j : Nat} (h : Within n X j)
    (e : ∀ d, d < setQwords → qwordAt Y (j + d) = qwordAt X (j + d)) : Within n Y j :=
  fun d hd b hb hbit => h d hd b hb (by rw [← e d hd]; exact hbit)

/-- A bit of a quadword with one more bit set. -/
theorem getLsbD_or_one_shiftLeft (x : BitVec 64) {k b : Nat} (hk : k < 64) (hb : b < 64) :
    (x ||| 1#64 <<< k).getLsbD b = (x.getLsbD b || decide (b = k)) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases e : b = k
  · subst e
    simp [hb]
  · by_cases l : b < k
    · simp [e, l]
    · simp [e, hb, show ¬ b - k = 0 by omega]

section
variable {n : Nat} {X : List UInt8} {j : Nat} {v : BitVec 64}

/-- A validator is in the set when its bit is set. -/
theorem mem_bitSet (u : Fin n) :
    u ∈ bitSet n X j ↔ (qwordAt X (j + u.val / 64)).getLsbD (u.val % 64) = true := by
  simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Setting the bit of a validator adds the validator to the set. -/
theorem bitSet_setBit (hv : v.toNat < n) (hX : 8 * (j + v.toNat / 64) + 8 ≤ X.length) :
    bitSet n (setBit X j v) j = insert ⟨v.toNat, hv⟩ (bitSet n X j) := by
  ext u
  rw [Finset.mem_insert, mem_bitSet, mem_bitSet, setBit, Fin.ext_iff]
  change _ ↔ (u.val = v.toNat ∨ _)
  by_cases e : u.val / 64 = v.toNat / 64
  · rw [e, qwordAt_setQword_self _ hX,
      getLsbD_or_one_shiftLeft _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h)
      · exact .inr h
      · exact .inl (by omega)
    · rintro (h | h)
      · exact .inr (by rw [h])
      · exact .inl h
  · rw [qwordAt_setQword_ne _ hX (fun x => e (by omega))]
    constructor
    · exact fun h => .inr h
    · rintro (h | h)
      · exact absurd (by rw [h]) e
      · exact h

/-- Setting the bit of a validator keeps the bits within the validators. -/
theorem within_setBit (h : Within n X j) (hv : v.toNat < n)
    (hX : 8 * (j + v.toNat / 64) + 8 ≤ X.length) : Within n (setBit X j v) j := by
  intro d hd b hb hbit
  unfold setBit at hbit
  by_cases e : d = v.toNat / 64
  · subst e
    rw [qwordAt_setQword_self _ hX, getLsbD_or_one_shiftLeft _ (Nat.mod_lt _ (by decide)) hb,
      Bool.or_eq_true, decide_eq_true_eq] at hbit
    rcases hbit with hbit | hbit
    · exact h _ hd b hb hbit
    · omega
  · rw [qwordAt_setQword_ne _ hX (by omega)] at hbit
    exact h d hd b hb hbit

end

/-! ## Counting the bits of a set -/

/-- The number of the first `m` bits of a quadword that are set. -/
def lowBits (x : BitVec 64) : Nat → Nat
  | 0 => 0
  | m + 1 => lowBits x m + (x.getLsbD m).toNat

private theorem cpopNatRec_eq_lowBits (x : BitVec 64) :
    ∀ m acc, x.cpopNatRec m acc = acc + lowBits x m
  | 0, acc => rfl
  | m + 1, acc => by
    rw [BitVec.cpopNatRec, cpopNatRec_eq_lowBits x m, lowBits]
    omega

/-- The population count of a quadword is the number of its 64 bits that are set. -/
theorem toNat_cpop_eq_lowBits (x : BitVec 64) : x.cpop.toNat = lowBits x 64 := by
  rw [BitVec.toNat_cpop, cpopNatRec_eq_lowBits, Nat.zero_add]

/-- The number of indices below `m` whose bit is set, in the set that starts at the quadword `j`
of `X`. -/
def setCount (X : List UInt8) (j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => setCount X j m + ((qwordAt X (j + m / 64)).getLsbD (m % 64)).toNat

private theorem setCount_add (X : List UInt8) (j k : Nat) :
    ∀ m, m ≤ 64 → setCount X j (64 * k + m) = setCount X j (64 * k) + lowBits (qwordAt X (j + k)) m
  | 0, _ => rfl
  | m + 1, h => by
    rw [← Nat.add_assoc, setCount, setCount_add X j k m (by omega), lowBits,
      show (64 * k + m) / 64 = k by omega, show (64 * k + m) % 64 = m by omega, Nat.add_assoc]

/-- The count of bits of `k` quadwords is the number of indices below `64 * k` whose bit is set. -/
theorem bitCount_eq_setCount (X : List UInt8) (j : Nat) :
    ∀ k, bitCount X j k = setCount X j (64 * k)
  | 0 => rfl
  | k + 1 => by
    rw [bitCount, bitCount_eq_setCount X j k, toNat_cpop_eq_lowBits,
      show 64 * (k + 1) = 64 * k + 64 from rfl, setCount_add X j k 64 (Nat.le_refl _)]

/-- The number of indices below `m` whose bit is set is the number of elements of the set of those
indices. -/
theorem setCount_eq_card (X : List UInt8) (j : Nat) :
    ∀ m, setCount X j m =
      ((Finset.range m).filter fun u => (qwordAt X (j + u / 64)).getLsbD (u % 64) = true).card
  | 0 => rfl
  | m + 1 => by
    rw [setCount, setCount_eq_card X j m, Finset.range_add_one, Finset.filter_insert]
    by_cases hb : (qwordAt X (j + m / 64)).getLsbD (m % 64) = true
    · rw [ite_eq_left hb, Finset.card_insert_of_notMem (by simp), hb]
      rfl
    · rw [ite_eq_right hb]
      simp only [Bool.not_eq_true] at hb
      rw [hb]
      rfl

/-- The count of bits of `k` quadwords is the number of elements of the set of the indices below
`64 * k` whose bit is set. -/
theorem bitCount_eq_card_range (X : List UInt8) (j k : Nat) :
    bitCount X j k =
      ((Finset.range (64 * k)).filter fun u =>
        (qwordAt X (j + u / 64)).getLsbD (u % 64) = true).card := by
  rw [bitCount_eq_setCount, setCount_eq_card]

/-- **The count of bits is the number of validators of the set**, when no bit is set for an index
that is not a validator. -/
theorem bitCount_eq_card {n : Nat} {X : List UInt8} {j : Nat} (hN : n ≤ validatorLimit)
    (h : Within n X j) : bitCount X j setQwords = (bitSet n X j).card := by
  have h2 : setQwords = 16384 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  rw [bitCount_eq_card_range, bitSet, ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  refine congrArg Finset.card (Finset.ext fun u => ?_)
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hu, hbit⟩
    have := h (u / 64) (by omega) (u % 64) (Nat.mod_lt _ (by decide)) hbit
    exact ⟨⟨u, by omega⟩, hbit, rfl⟩
  · rintro ⟨w, hbit, rfl⟩
    exact ⟨by have := w.isLt; omega, hbit⟩

/-! ## Chain states after a bit is set -/

section
variable {n : Nat} {X : List UInt8} {j : Nat} {v : BitVec 64}

/-- Setting a bit of one set leaves the other sets as they were. -/
theorem bitSet_setBit_of_disjoint (hN : n ≤ validatorLimit) (hv : v.toNat < validatorLimit)
    (hX : 8 * (j + v.toNat / 64) + 8 ≤ X.length) {j' : Nat}
    (hj : j' + setQwords ≤ j ∨ j + setQwords ≤ j') :
    bitSet n (setBit X j v) j' = bitSet n X j' := by
  have h1 : setQwords = 16384 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  exact bitSet_congr hN fun d hd => qwordAt_setQword_ne _ hX (by omega)

/-- Setting a bit of one set leaves the bits of the other sets within the validators. -/
theorem within_setBit_of_disjoint {j' : Nat} (h : Within n X j') (hv : v.toNat < validatorLimit)
    (hX : 8 * (j + v.toNat / 64) + 8 ≤ X.length)
    (hj : j' + setQwords ≤ j ∨ j + setQwords ≤ j') : Within n (setBit X j v) j' := by
  have h1 : setQwords = 16384 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  exact h.congr fun d hd => qwordAt_setQword_ne _ hX (by omega)

end

section
variable {n : Nat} {X : List UInt8} {c : Nat} {v : BitVec 64}

/-- What setting a bit in one of the three sets of a chain state leaves as it was: the quadwords
before the sets, the length, and the two other sets. -/
private theorem setBit_frame (hN : n ≤ validatorLimit) (hv : v.toNat < n)
    (hX : 8 * (c + chainQwords) ≤ X.length) {j : Nat}
    (hj : j = c + 12 ∨ j = c + 12 + setQwords ∨ j = c + 12 + 2 * setQwords) :
    (setBit X j v).length = X.length ∧
    (∀ k, k < c + 12 → qwordAt (setBit X j v) k = qwordAt X k) ∧
    bitSet n (setBit X j v) j = insert ⟨v.toNat, hv⟩ (bitSet n X j) ∧
    (∀ j', (j' = c + 12 ∨ j' = c + 12 + setQwords ∨ j' = c + 12 + 2 * setQwords) → j' ≠ j →
      bitSet n (setBit X j v) j' = bitSet n X j') ∧
    (SetsWithin n X c → SetsWithin n (setBit X j v) c) := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have h3 : validatorLimit = 1048576 := rfl
  have hl : 8 * (j + v.toNat / 64) + 8 ≤ X.length := by omega
  have hd : ∀ j', (j' = c + 12 ∨ j' = c + 12 + setQwords ∨ j' = c + 12 + 2 * setQwords) → j' ≠ j →
      j' + setQwords ≤ j ∨ j + setQwords ≤ j' := by omega
  refine ⟨length_setBit hl, fun k hk => qwordAt_setBit_of_lt hl (by omega), bitSet_setBit hv hl,
    fun j' h1 h2 => bitSet_setBit_of_disjoint hN (by omega) hl (hd j' h1 h2), ?_⟩
  have key : ∀ j', (j' = c + 12 ∨ j' = c + 12 + setQwords ∨ j' = c + 12 + 2 * setQwords) →
      Within n X j' → Within n (setBit X j v) j' := by
    intro j' hj' hw
    by_cases e : j' = j
    · subst e
      exact within_setBit hw hv hl
    · exact within_setBit_of_disjoint hw (by omega) hl (hd j' hj' e)
  exact fun hs => ⟨key _ (.inl rfl) hs.1, key _ (.inr (.inl rfl)) hs.2.1,
    key _ (.inr (.inr rfl)) hs.2.2⟩

end

/-! ## Chain states, field by field -/

theorem chain_ext {n : Nat} {σ τ : FG.ChainState n} (h1 : σ.L = τ.L) (h2 : σ.s = τ.s)
    (h3 : σ.h = τ.h) (h4 : σ.Th = τ.Th) (h5 : σ.ThSlot = τ.ThSlot) (h6 : σ.target = τ.target)
    (h7 : σ.prog = τ.prog) (h8 : σ.pending = τ.pending) (h9 : σ.fin = τ.fin) (h10 : σ.J = τ.J)
    (h11 : σ.hj = τ.hj) (h12 : σ.F = τ.F) (h13 : σ.hF = τ.hF) : σ = τ := by
  cases σ
  cases τ
  simp only [FG.ChainState.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- The chain state of a sequence of bytes whose quadwords before the sets are those of `X`: only
the sets can differ. -/
theorem chainAt_of_frame {n : Nat} {X Y : List UInt8} {c : Nat}
    (q : ∀ k, k < c + 12 → qwordAt Y k = qwordAt X k) :
    chainAt n Y c =
      { chainAt n X c with
        target := bitSet n Y (c + 12), prog := bitSet n Y (c + 12 + setQwords),
        fin := fun j =>
          if qwordAt X (c + 9) ≠ 0#64 ∧ j = (qwordAt X (c + 10)).toNat then
            bitSet n Y (c + 12 + 2 * setQwords)
          else ∅ } := by
  simp only [chainAt, q c (by omega), q (c + 1) (by omega), q (c + 2) (by omega),
    q (c + 3) (by omega), q (c + 4) (by omega), q (c + 5) (by omega), q (c + 6) (by omega),
    q (c + 7) (by omega), q (c + 8) (by omega), q (c + 9) (by omega), q (c + 10) (by omega),
    q (c + 11) (by omega)]

/-! ## The votes -/

/-- The first part of `processAtt` of the abstract specification: the finality vote. -/
def finVote {n : Nat} (σ : FG.ChainState n) (a : FG.Att n) : FG.ChainState n :=
  match a.fin with
  | some p =>
    if p ∈ σ.pending then
      { σ with fin := Function.update σ.fin p.1 (insert a.val (σ.fin p.1)) }
    else σ
  | none => σ

theorem processAtt_eq {n : Nat} (σ : FG.ChainState n) (a : FG.Att n) :
    σ.processAtt a =
      if a.h = σ.h ∧ a.T = σ.Th then
        { finVote σ a with
          prog := insert a.val (finVote σ a).prog,
          target := if a.timeout then (finVote σ a).target else insert a.val (finVote σ a).target }
      else finVote σ a := rfl

theorem finVote_h {n : Nat} (σ : FG.ChainState n) (a : FG.Att n) : (finVote σ a).h = σ.h := by
  unfold finVote
  split
  · split <;> rfl
  · rfl

theorem finVote_Th {n : Nat} (σ : FG.ChainState n) (a : FG.Att n) : (finVote σ a).Th = σ.Th := by
  unfold finVote
  split
  · split <;> rfl
  · rfl

/-- The abstract value of an item. -/
theorem eq_of_absItem? {n : Nat} {w : Item} {a : FG.Att n} (hd : absItem? n w = some a) :
    ∃ hv : w.val.toNat < n, a =
      { val := ⟨w.val.toNat, hv⟩, h := w.h.toNat, T := w.T.toNat,
        timeout := decide (w.flags.toNat % 2 = 1),
        fin := if w.flags.toNat / 2 % 2 = 1 then some (w.f1.toNat, w.f2.toNat) else none } := by
  unfold absItem? at hd
  by_cases hv : w.val.toNat < n
  · simp only [hv, ↓reduceDIte, Option.some.injEq] at hd
    exact ⟨hv, hd.symm⟩
  · simp only [hv, ↓reduceDIte, reduceCtorEq] at hd

theorem and_one_eq_zero_iff (f : BitVec 64) : f &&& 1#64 = 0#64 ↔ ¬ f.toNat % 2 = 1 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  simp only [show (1#64).toNat = 1 from rfl, show (0#64).toNat = 0 from rfl, Nat.and_one_is_mod]
  omega

section
variable {n : Nat} {X : List UInt8} {c : Nat} {w : Item} {a : FG.Att n}

/-- **The finality vote on the quadwords is that of `processAtt`.** -/
theorem chainAt_voteFin (hN : n ≤ validatorLimit) (hX : 8 * (c + chainQwords) ≤ X.length)
    (hd : absItem? n w = some a) :
    chainAt n (voteFin X c w) c = finVote (chainAt n X c) a ∧
    (SetsWithin n X c → SetsWithin n (voteFin X c w) c) := by
  obtain ⟨hv, rfl⟩ := eq_of_absItem? hd
  have fr := setBit_frame hN hv hX (j := c + 12 + 2 * setQwords) (.inr (.inr rfl))
  have h1 : setQwords = 16384 := rfl
  unfold voteFin
  by_cases hc : ¬ w.flags &&& 2#64 = 0#64 ∧ ¬ qwordAt X (c + 9) = 0#64 ∧ qwordAt X (c + 10) = w.f1 ∧
      qwordAt X (c + 11) = w.f2
  · rw [ite_eq_left hc]
    refine ⟨?_, fr.2.2.2.2⟩
    have ht : w.flags.toNat / 2 % 2 = 1 := by
      have := (and_two_eq_zero_iff w.flags).not.1 hc.1
      omega
    have hmem : (w.f1.toNat, w.f2.toNat) ∈ (chainAt n X c).pending := by
      simp only [chainAt, hc.2.1, ↓reduceIte, hc.2.2.1, hc.2.2.2, List.mem_singleton]
    rw [chainAt_of_frame fr.2.1, fr.2.2.1, fr.2.2.2.1 _ (.inl rfl) (by omega),
      fr.2.2.2.1 _ (.inr (.inl rfl)) (by omega)]
    simp only [finVote, ht, ↓reduceIte, hmem]
    refine chain_ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
    funext j
    by_cases hj : j = w.f1.toNat
    · subst hj
      simp [chainAt, hc.2.1, hc.2.2.1]
    · simp [chainAt, hc.2.1, hc.2.2.1, hj]
  · rw [ite_eq_right hc]
    refine ⟨?_, id⟩
    unfold finVote
    split
    · rename_i p hp
      split
      · rename_i hmem
        exfalso
        by_cases ht : w.flags.toNat / 2 % 2 = 1
        · simp only [ht, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          by_cases h9 : qwordAt X (c + 9) = 0#64
          · simp [chainAt, h9] at hmem
          · simp only [chainAt, h9, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
            exact hc ⟨fun h => ((and_two_eq_zero_iff w.flags).1 h) ht, h9,
              (BitVec.eq_of_toNat_eq hmem.1).symm, (BitVec.eq_of_toNat_eq hmem.2).symm⟩
        · simp only [ht, ↓reduceIte, reduceCtorEq] at hp
      · rfl
    · rfl

/-- **The vote for the entry on the quadwords is that of `processAtt`.** -/
theorem chainAt_voteOwn (hN : n ≤ validatorLimit) (hX : 8 * (c + chainQwords) ≤ X.length)
    (hd : absItem? n w = some a) :
    chainAt n (voteOwn X c w) c =
      (if a.h = (chainAt n X c).h ∧ a.T = (chainAt n X c).Th then
        { chainAt n X c with
          prog := insert a.val (chainAt n X c).prog,
          target := if a.timeout then (chainAt n X c).target
            else insert a.val (chainAt n X c).target }
      else chainAt n X c) ∧
    (SetsWithin n X c → SetsWithin n (voteOwn X c w) c) := by
  obtain ⟨hv, rfl⟩ := eq_of_absItem? hd
  have fr := setBit_frame hN hv hX (j := c + 12 + setQwords) (.inr (.inl rfl))
  have h1 : setQwords = 16384 := rfl
  unfold voteOwn
  by_cases hc : qwordAt X (c + 2) = w.h ∧ qwordAt X (c + 3) = w.T
  · have hr : w.h.toNat = (chainAt n X c).h ∧ w.T.toNat = (chainAt n X c).Th :=
      ⟨by rw [← hc.1]; rfl, by rw [← hc.2]; rfl⟩
    rw [ite_eq_left hc]
    by_cases hflag : w.flags &&& 1#64 = 0#64
    · have fr2 := setBit_frame (X := setBit X (c + 12 + setQwords) w.val) hN hv
        (by rw [fr.1]; exact hX) (j := c + 12) (.inl rfl)
      have ht : ¬ w.flags.toNat % 2 = 1 := (and_one_eq_zero_iff w.flags).1 hflag
      rw [ite_eq_left hflag]
      refine ⟨Eq.trans ?_ (ite_eq_left hr).symm, fun hs => fr2.2.2.2.2 (fr.2.2.2.2 hs)⟩
      rw [chainAt_of_frame fun k hk => (fr2.2.1 k hk).trans (fr.2.1 k hk), fr2.2.2.1,
        fr.2.2.2.1 _ (.inl rfl) (by omega), fr2.2.2.2.1 _ (.inr (.inl rfl)) (by omega), fr.2.2.1,
        fr2.2.2.2.1 _ (.inr (.inr rfl)) (by omega), fr.2.2.2.1 _ (.inr (.inr rfl)) (by omega)]
      simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have ht : w.flags.toNat % 2 = 1 := by
        have := (and_one_eq_zero_iff w.flags).not.1 hflag
        omega
      rw [ite_eq_right hflag]
      refine ⟨Eq.trans ?_ (ite_eq_left hr).symm, fr.2.2.2.2⟩
      rw [chainAt_of_frame fr.2.1, fr.2.2.1, fr.2.2.2.1 _ (.inl rfl) (by omega),
        fr.2.2.2.1 _ (.inr (.inr rfl)) (by omega)]
      simp only [ht, decide_true, ↓reduceIte]
      rfl
  · have hr : ¬ (w.h.toNat = (chainAt n X c).h ∧ w.T.toNat = (chainAt n X c).Th) := fun h =>
      hc ⟨(BitVec.eq_of_toNat_eq h.1).symm, (BitVec.eq_of_toNat_eq h.2).symm⟩
    rw [ite_eq_right hc]
    exact ⟨(ite_eq_right hr).symm, id⟩

/-- **The votes of an item on the quadwords are `processAtt` of its abstract value.** -/
theorem chainAt_voteItem (hN : n ≤ validatorLimit) (hX : 8 * (c + chainQwords) ≤ X.length)
    (hd : absItem? n w = some a) :
    chainAt n (voteItem X c w) c = (chainAt n X c).processAtt a ∧
    (voteItem X c w).length = X.length ∧
    (SetsWithin n X c → SetsWithin n (voteItem X c w) c) := by
  obtain ⟨hv, -⟩ := eq_of_absItem? hd
  have hv' : w.val.toNat < validatorLimit := Nat.lt_of_lt_of_le hv hN
  have f := chainAt_voteFin hN hX hd
  have o := chainAt_voteOwn (X := voteFin X c w) hN (by rw [length_voteFin hv' hX]; exact hX) hd
  refine ⟨?_, length_voteItem hv' hX, fun hs => o.2 (f.2 hs)⟩
  rw [voteItem, o.1, f.1, processAtt_eq, finVote_h, finVote_Th]

end

/-! ## The votes of a list of items -/

section
variable {n : Nat} {c : Nat}

/-- The votes of a list of items are `processAtt` folded over their abstract values. -/
theorem chainAt_foldl_voteItem (hN : n ≤ validatorLimit) {ws : List Item} {as : List (FG.Att n)}
    (hf : List.Forall₂ (fun w a => absItem? n w = some a) ws as) :
    ∀ X : List UInt8, 8 * (c + chainQwords) ≤ X.length →
      chainAt n (ws.foldl (fun Y w => voteItem Y c w) X) c =
        as.foldl FG.ChainState.processAtt (chainAt n X c) ∧
      (ws.foldl (fun Y w => voteItem Y c w) X).length = X.length ∧
      (SetsWithin n X c → SetsWithin n (ws.foldl (fun Y w => voteItem Y c w) X) c) := by
  induction hf with
  | nil => exact fun X _ => ⟨rfl, rfl, id⟩
  | cons hd _ ih =>
    intro X hX
    have v := chainAt_voteItem hN hX hd
    have r := ih (voteItem X c _) (by rw [v.2.1]; exact hX)
    exact ⟨by rw [List.foldl_cons, List.foldl_cons, r.1, v.1],
      by rw [List.foldl_cons, r.2.1, v.2.1], fun hs => r.2.2 (v.2.2 hs)⟩

/-- The votes of the first `k` items of a block argument, as a fold over the items. -/
theorem voteItems_eq_foldl (A X : List UInt8) (c : Nat) :
    ∀ k, voteItems A X c k = ((List.range k).map (argItem A)).foldl (fun Y w => voteItem Y c w) X
  | 0 => rfl
  | k + 1 => by
    rw [voteItems, voteItems_eq_foldl A X c k, List.range_succ, List.map_append, List.foldl_append]
    rfl

/-- `processAtt` does not read the latest block. -/
theorem foldl_processAtt_L (r : Nat) (as : List (FG.Att n)) :
    ∀ σ : FG.ChainState n, as.foldl FG.ChainState.processAtt { σ with L := r } =
      { as.foldl FG.ChainState.processAtt σ with L := r } := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih =>
    intro σ
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    unfold FG.ChainState.processAtt
    dsimp only
    split <;> split <;> (try split) <;> rfl

end

/-! ## Chain states after quadwords before the sets are written -/

section
variable {n : Nat} {X Y : List UInt8} {c : Nat}

/-- The chain state of a sequence of bytes whose sets are those of `X`. -/
theorem chainAt_of_sets (hN : n ≤ validatorLimit)
    (q : ∀ k, c + 12 ≤ k → qwordAt Y k = qwordAt X k) :
    chainAt n Y c =
      { L := (qwordAt Y c).toNat, s := (qwordAt Y (c + 1)).toNat, h := (qwordAt Y (c + 2)).toNat,
        Th := (qwordAt Y (c + 3)).toNat, ThSlot := (qwordAt Y (c + 4)).toNat,
        J := (qwordAt Y (c + 5)).toNat, hj := (qwordAt Y (c + 6)).toNat,
        F := (qwordAt Y (c + 7)).toNat, hF := (qwordAt Y (c + 8)).toNat,
        pending :=
          if qwordAt Y (c + 9) = 0#64 then []
          else [((qwordAt Y (c + 10)).toNat, (qwordAt Y (c + 11)).toNat)]
        target := bitSet n X (c + 12), prog := bitSet n X (c + 12 + setQwords)
        fin := fun j =>
          if qwordAt Y (c + 9) ≠ 0#64 ∧ j = (qwordAt Y (c + 10)).toNat then
            bitSet n X (c + 12 + 2 * setQwords)
          else ∅ } := by
  have b : ∀ j, c + 12 ≤ j → bitSet n Y j = bitSet n X j := fun j hj =>
    bitSet_congr hN fun d _ => q _ (by omega)
  simp only [chainAt, b (c + 12) (by omega), b (c + 12 + setQwords) (by omega),
    b (c + 12 + 2 * setQwords) (by omega)]

/-- `SetsWithin` reads only the quadwords of the sets. -/
theorem SetsWithin.congr (h : SetsWithin n X c)
    (q : ∀ k, c + 12 ≤ k → qwordAt Y k = qwordAt X k) : SetsWithin n Y c :=
  ⟨h.1.congr fun _ _ => q _ (by omega), h.2.1.congr fun _ _ => q _ (by omega),
    h.2.2.congr fun _ _ => q _ (by omega)⟩

/-- **The chain state with the latest block and the slot written.** -/
theorem chainAt_setHead (hN : n ≤ validatorLimit) (hX : 8 * (c + chainQwords) ≤ X.length)
    (l s : BitVec 64) :
    chainAt n (setQword (setQword X c l) (c + 1) s) c =
      { chainAt n X c with L := l.toNat, s := s.toNat } ∧
    (setQword (setQword X c l) (c + 1) s).length = X.length ∧
    (SetsWithin n X c → SetsWithin n (setQword (setQword X c l) (c + 1) s) c) := by
  have h2 : chainQwords = 49164 := rfl
  have l1 : (setQword X c l).length = X.length := length_setQword _ (by omega)
  have q : ∀ k, k ≠ c → k ≠ c + 1 →
      qwordAt (setQword (setQword X c l) (c + 1) s) k = qwordAt X k := fun k h0 h1 => by
    rw [qwordAt_setQword_ne _ (by omega) h1, qwordAt_setQword_ne _ (by omega) h0]
  have q0 : qwordAt (setQword (setQword X c l) (c + 1) s) c = l := by
    rw [qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  have q1 : qwordAt (setQword (setQword X c l) (c + 1) s) (c + 1) = s :=
    qwordAt_setQword_self _ (by omega)
  have sets : ∀ k, c + 12 ≤ k →
      qwordAt (setQword (setQword X c l) (c + 1) s) k = qwordAt X k := fun k hk =>
    q k (by omega) (by omega)
  refine ⟨?_, by rw [length_setQword _ (by omega), l1], fun hs => hs.congr sets⟩
  rw [chainAt_of_sets hN sets, q0, q1, q (c + 2) (by omega) (by omega),
    q (c + 3) (by omega) (by omega), q (c + 4) (by omega) (by omega),
    q (c + 5) (by omega) (by omega), q (c + 6) (by omega) (by omega),
    q (c + 7) (by omega) (by omega), q (c + 8) (by omega) (by omega),
    q (c + 9) (by omega) (by omega), q (c + 10) (by omega) (by omega),
    q (c + 11) (by omega) (by omega)]
  rfl

end

/-! ## The finality step and the prune -/

section
variable {q : Nat} {X : List UInt8} {c : Nat}

/-- The quadwords the finality step and the prune write. -/
theorem finalChain_reads (hl : 8 * (c + 12) ≤ X.length) :
    qwordAt (finalChain q X c) (c + 7) =
      (if ¬ qwordAt X (c + 9) = 0#64 ∧ q ≤ bitCount X (c + 12 + 2 * setQwords) setQwords then
        qwordAt X (c + 11) else qwordAt X (c + 7)) ∧
    qwordAt (finalChain q X c) (c + 8) =
      (if ¬ qwordAt X (c + 9) = 0#64 ∧ q ≤ bitCount X (c + 12 + 2 * setQwords) setQwords then
        qwordAt X (c + 10) else qwordAt X (c + 8)) ∧
    qwordAt (finalChain q X c) (c + 9) =
      (if ¬ qwordAt X (c + 9) = 0#64 ∧
          ¬ (if ¬ qwordAt X (c + 9) = 0#64 ∧ q ≤ bitCount X (c + 12 + 2 * setQwords) setQwords then
            qwordAt X (c + 10) else qwordAt X (c + 8)).toNat < (qwordAt X (c + 10)).toNat then
        0#64 else qwordAt X (c + 9)) := by
  have l1 := length_finalizeChain (q := q) hl
  have a7 : qwordAt (finalizeChain q X c) (c + 7) =
      (if ¬ qwordAt X (c + 9) = 0#64 ∧ q ≤ bitCount X (c + 12 + 2 * setQwords) setQwords then
        qwordAt X (c + 11) else qwordAt X (c + 7)) := by
    unfold finalizeChain
    split
    · rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) (by omega),
        qwordAt_setQword_self _ (by omega)]
    · rfl
  have a8 : qwordAt (finalizeChain q X c) (c + 8) =
      (if ¬ qwordAt X (c + 9) = 0#64 ∧ q ≤ bitCount X (c + 12 + 2 * setQwords) setQwords then
        qwordAt X (c + 10) else qwordAt X (c + 8)) := by
    unfold finalizeChain
    split
    · rw [qwordAt_setQword_self _ (by rw [length_setQword _ (by omega)]; omega)]
    · rfl
  have a9 := qwordAt_finalizeChain_of_ne (q := q) (j := c + 9) hl (by omega) (by omega)
  have a10 := qwordAt_finalizeChain_of_ne (q := q) (j := c + 10) hl (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [finalChain, qwordAt_pruneChain_of_ne (by rw [l1]; exact hl) (by omega), a7]
  · rw [finalChain, qwordAt_pruneChain_of_ne (by rw [l1]; exact hl) (by omega), a8]
  · rw [finalChain, pruneChain, a9, a8, a10, apply_ite (qwordAt · (c + 9)),
      qwordAt_setQword_self _ (by rw [l1]; omega), a9]

end

/-- **The finality step and the prune on the quadwords are `finalizePrune`**, as a concrete state
keeps a chain state. -/
theorem chainAt_finalChain (gp : FG.FGParams) (hN : gp.n ≤ validatorLimit) {X : List UInt8}
    {c : Nat} (hX : 8 * (c + chainQwords) ≤ X.length) (hs : SetsWithin gp.n X c) :
    chainAt gp.n (finalChain gp.q X c) c = kept (gp.finalizePrune (chainAt gp.n X c)) ∧
    SetsWithin gp.n (finalChain gp.q X c) c ∧
    qwordAt (finalChain gp.q X c) (c + 2) = qwordAt X (c + 2) := by
  have h2 : chainQwords = 49164 := rfl
  have hl : 8 * (c + 12) ≤ X.length := by omega
  have q : ∀ j, j ≠ c + 7 → j ≠ c + 8 → j ≠ c + 9 →
      qwordAt (finalChain gp.q X c) j = qwordAt X j := fun j a b d =>
    qwordAt_finalChain_of_ne hl a b d
  have sets : ∀ k, c + 12 ≤ k → qwordAt (finalChain gp.q X c) k = qwordAt X k := fun k hk =>
    q k (by omega) (by omega) (by omega)
  have r := finalChain_reads (q := gp.q) hl
  have card := bitCount_eq_card hN hs.2.2
  refine ⟨?_, hs.congr sets, q _ (by omega) (by omega) (by omega)⟩
  rw [chainAt_of_sets hN sets, q c (by omega) (by omega) (by omega),
    q (c + 1) (by omega) (by omega) (by omega), q (c + 2) (by omega) (by omega) (by omega),
    q (c + 3) (by omega) (by omega) (by omega), q (c + 4) (by omega) (by omega) (by omega),
    q (c + 5) (by omega) (by omega) (by omega), q (c + 6) (by omega) (by omega) (by omega),
    q (c + 10) (by omega) (by omega) (by omega), q (c + 11) (by omega) (by omega) (by omega),
    r.1, r.2.1, r.2.2, card]
  by_cases h9 : qwordAt X (c + 9) = 0#64
  · refine chain_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [kept, FG.FGParams.finalizePrune, FG.FGParams.bestFinal, chainAt, h9]
  · by_cases hq : gp.q ≤ (bitSet gp.n X (c + 12 + 2 * setQwords)).card
    · refine chain_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp [kept, FG.FGParams.finalizePrune, FG.FGParams.bestFinal, chainAt, h9, hq]
    · by_cases hp : (qwordAt X (c + 8)).toNat < (qwordAt X (c + 10)).toNat
      · refine chain_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [kept, FG.FGParams.finalizePrune, FG.FGParams.bestFinal, chainAt, h9, hq, hp]
        funext j
        by_cases hj : j = (qwordAt X (c + 10)).toNat
        · simp [hj]
        · simp [hj]
      · refine chain_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp [kept, FG.FGParams.finalizePrune, FG.FGParams.bestFinal, chainAt, h9, hq, hp]

/-! ## The justification step and the timeout step -/

/-- The justification step and the timeout step of `heightEvents` of the abstract specification:
what it does after the finality step and the prune. -/
def events (gp : FG.FGParams) (σ₁ : FG.ChainState gp.n) : FG.ChainState gp.n :=
  if gp.justifies σ₁ then
    let ps := σ₁.pending ++ [(σ₁.h, σ₁.Th)]
    FG.ChainState.advance
      { σ₁ with J := σ₁.Th, hj := σ₁.h, pending := ps.drop (ps.length - FG.FGParams.KW),
                fin := Function.update σ₁.fin σ₁.h ∅ }
  else if gp.timesOut σ₁ then FG.ChainState.advance σ₁
  else σ₁

theorem heightEvents_eq (gp : FG.FGParams) (σ : FG.ChainState gp.n) :
    gp.heightEvents σ = events gp (gp.finalizePrune σ) := rfl

private theorem drop_last {α : Type} (l : List α) (x : α) :
    (l ++ [x]).drop ((l ++ [x]).length - FG.FGParams.KW) = [x] := by
  simp [FG.FGParams.KW]

/-- The two steps read `fin` only where a concrete state keeps it. -/
theorem kept_events (gp : FG.FGParams) (τ : FG.ChainState gp.n) :
    kept (events gp (kept τ)) = kept (events gp τ) := by
  have e1 : events gp (kept τ) =
      if gp.justifies τ then
        FG.ChainState.advance
          { kept τ with J := τ.Th, hj := τ.h,
                        pending := (τ.pending ++ [(τ.h, τ.Th)]).drop
                          ((τ.pending ++ [(τ.h, τ.Th)]).length - FG.FGParams.KW),
                        fin := Function.update (kept τ).fin τ.h ∅ }
      else if gp.timesOut τ then FG.ChainState.advance (kept τ)
      else kept τ := rfl
  rw [e1]
  unfold events
  by_cases hj : gp.justifies τ
  · rw [ite_eq_left hj, ite_eq_left hj]
    refine chain_ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
    funext j
    simp only [kept, FG.ChainState.advance, drop_last]
    by_cases e : τ.h = j
    · simp [e]
    · simp [e]
  · rw [ite_eq_right hj, ite_eq_right hj]
    by_cases ht : gp.timesOut τ
    · rw [ite_eq_left ht, ite_eq_left ht]
      refine chain_ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
      funext j
      simp only [kept, FG.ChainState.advance]
      by_cases hp : ∃ p ∈ τ.pending, p.1 = j <;> simp only [hp, ↓reduceIte]
    · rw [ite_eq_right ht, ite_eq_right ht]
      refine chain_ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
      funext j
      simp only [kept]
      split <;> rfl

section
variable {n : Nat} {X : List UInt8} {c : Nat}

/-- The chain state a concrete state holds is one as a concrete state keeps it. -/
theorem kept_chainAt : kept (chainAt n X c) = chainAt n X c := by
  refine chain_ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
  funext j
  by_cases h9 : qwordAt X (c + 9) = 0#64
  · simp [kept, chainAt, h9]
  · by_cases hj : j = (qwordAt X (c + 10)).toNat
    · simp [kept, chainAt, h9, hj]
    · simp [kept, chainAt, h9, hj]

/-- A set whose quadwords are zero is empty. -/
theorem bitSet_of_zero (hN : n ≤ validatorLimit) {j : Nat}
    (h : ∀ d, d < setQwords → qwordAt X (j + d) = 0#64) : bitSet n X j = ∅ := by
  have h1 : validatorLimit = 1048576 := rfl
  have h2 : setQwords = 16384 := rfl
  unfold bitSet
  refine Finset.filter_eq_empty_iff.2 fun v _ => ?_
  have := v.isLt
  rw [h (v.val / 64) (by omega)]
  simp only [BitVec.getLsbD_zero, Bool.false_eq_true, not_false_eq_true]

/-- A set whose quadwords are zero has no bit set. -/
theorem within_of_zero {j : Nat} (h : ∀ d, d < setQwords → qwordAt X (j + d) = 0#64) :
    Within n X j := by
  intro d hd b _ hbit
  rw [h d hd] at hbit
  simp only [BitVec.getLsbD_zero, Bool.false_eq_true] at hbit

private theorem beq_false {x y : Nat} (h : x ≠ y) : (x == y) = false := by simpa using h

/-- The quadwords the justification writes. -/
theorem justifyChain_reads (h : 8 * (c + 12) ≤ X.length) :
    (∀ i, i ≠ c + 5 → i ≠ c + 6 → i ≠ c + 9 → i ≠ c + 10 → i ≠ c + 11 →
      qwordAt (justifyChain X c) i = qwordAt X i) ∧
    qwordAt (justifyChain X c) (c + 5) = qwordAt X (c + 3) ∧
    qwordAt (justifyChain X c) (c + 6) = qwordAt X (c + 2) ∧
    qwordAt (justifyChain X c) (c + 9) = 1#64 ∧
    qwordAt (justifyChain X c) (c + 10) = qwordAt X (c + 2) ∧
    qwordAt (justifyChain X c) (c + 11) = qwordAt X (c + 3) := by
  have e : justifyChain X c = writes X [(c + 9, 1#64), (c + 10, qwordAt X (c + 2)),
      (c + 6, qwordAt X (c + 2)), (c + 11, qwordAt X (c + 3)), (c + 5, qwordAt X (c + 3))] := rfl
  have w := fun i => qwordAt_writes (B := X) i [(c + 9, 1#64), (c + 10, qwordAt X (c + 2)),
      (c + 6, qwordAt X (c + 2)), (c + 11, qwordAt X (c + 3)), (c + 5, qwordAt X (c + 3))] (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
  rw [e]
  refine ⟨fun i h5 h6 h9 h10 h11 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w]
    simp only [List.lookup_cons, beq_false h5, beq_false h6, beq_false h9, beq_false h10,
      beq_false h11, List.lookup_nil, Option.getD_none]
  · rw [w]
    simp only [List.lookup_cons, beq_false (show c + 5 ≠ c + 9 by omega),
      beq_false (show c + 5 ≠ c + 10 by omega), beq_false (show c + 5 ≠ c + 6 by omega),
      beq_false (show c + 5 ≠ c + 11 by omega), beq_self_eq_true, Option.getD_some]
  · rw [w]
    simp only [List.lookup_cons, beq_false (show c + 6 ≠ c + 9 by omega),
      beq_false (show c + 6 ≠ c + 10 by omega), beq_self_eq_true, Option.getD_some]
  · rw [w]
    simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some]
  · rw [w]
    simp only [List.lookup_cons, beq_false (show c + 10 ≠ c + 9 by omega), beq_self_eq_true,
      Option.getD_some]
  · rw [w]
    simp only [List.lookup_cons, beq_false (show c + 11 ≠ c + 9 by omega),
      beq_false (show c + 11 ≠ c + 10 by omega), beq_false (show c + 11 ≠ c + 6 by omega),
      beq_self_eq_true, Option.getD_some]

/-- The quadwords the next height writes. -/
theorem advanceChain_reads {k : Nat} (h : 8 * (c + 12 + k) ≤ X.length) :
    (∀ i, i < c + 12 → i ≠ c + 2 → i ≠ c + 3 → i ≠ c + 4 →
      qwordAt (advanceChain X c k) i = qwordAt X i) ∧
    qwordAt (advanceChain X c k) (c + 2) = qwordAt X (c + 2) + 1#64 ∧
    qwordAt (advanceChain X c k) (c + 3) = qwordAt X c ∧
    qwordAt (advanceChain X c k) (c + 4) = qwordAt X (c + 1) ∧
    (∀ d, d < k → qwordAt (advanceChain X c k) (c + 12 + d) = 0#64) ∧
    (∀ i, c + 12 + k ≤ i → qwordAt (advanceChain X c k) i = qwordAt X i) := by
  have l1 : (setQword X (c + 2) (qwordAt X (c + 2) + 1#64)).length = X.length :=
    length_setQword _ (by omega)
  have l2 : (setQword (setQword X (c + 2) (qwordAt X (c + 2) + 1#64)) (c + 3)
      (qwordAt X c)).length = X.length := by rw [length_setQword _ (by omega), l1]
  have l3 : (setQword (setQword (setQword X (c + 2) (qwordAt X (c + 2) + 1#64)) (c + 3)
      (qwordAt X c)) (c + 4) (qwordAt X (c + 1))).length = X.length := by
    rw [length_setQword _ (by omega), l2]
  unfold advanceChain
  refine ⟨fun i hi h2 h3 h4 => ?_, ?_, ?_, ?_, fun d hd => qwordAt_wipe (by omega) hd,
    fun i hi => ?_⟩
  · rw [qwordAt_wipe_of_lt (by omega) hi, qwordAt_setQword_ne _ (by omega) h4,
      qwordAt_setQword_ne _ (by omega) h3, qwordAt_setQword_ne _ (by omega) h2]
  · rw [qwordAt_wipe_of_lt (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  · rw [qwordAt_wipe_of_lt (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_self _ (by omega)]
  · rw [qwordAt_wipe_of_lt (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  · rw [qwordAt_wipe_of_ge (by omega) hi, qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_ne _ (by omega) (by omega)]

end

/-- **The justification step and the timeout step on the quadwords are those of `heightEvents`**, as
a concrete state keeps a chain state. The height `h` must not be the greatest quadword, as the
procedure adds one to it. -/
theorem chainAt_eventChain (gp : FG.FGParams) (hN : gp.n ≤ validatorLimit) {X : List UInt8}
    {c : Nat} (hX : 8 * (c + chainQwords) ≤ X.length) (hs : SetsWithin gp.n X c)
    (hh : (qwordAt X (c + 2)).toNat + 1 < 2 ^ 64) :
    chainAt gp.n (eventChain gp.q gp.δt X c) c = kept (events gp (chainAt gp.n X c)) ∧
    SetsWithin gp.n (eventChain gp.q gp.δt X c) c ∧
    (qwordAt (eventChain gp.q gp.δt X c) (c + 2)).toNat ≤ (qwordAt X (c + 2)).toNat + 1 := by
  have h1 : setQwords = 16384 := rfl
  have h2 : chainQwords = 49164 := rfl
  have hl : 8 * (c + 12) ≤ X.length := by omega
  have cT := bitCount_eq_card hN hs.1
  have cP := bitCount_eq_card hN hs.2.1
  have hJ : Justifies gp.q X c ↔ gp.justifies (chainAt gp.n X c) := by
    show (gp.q ≤ bitCount X (c + 12) setQwords ∧
        (¬ (0 < (qwordAt X (c + 6)).toNat ∧
            (qwordAt X (c + 6)).toNat + 1 = (qwordAt X (c + 2)).toNat) ∨
          qwordAt X (c + 8) = qwordAt X (c + 6))) ↔
      (gp.q ≤ (bitSet gp.n X (c + 12)).card ∧
        (¬ (0 < (qwordAt X (c + 6)).toNat ∧
            (qwordAt X (c + 6)).toNat + 1 = (qwordAt X (c + 2)).toNat) ∨
          (qwordAt X (c + 8)).toNat = (qwordAt X (c + 6)).toNat))
    rw [cT, BitVec.toNat_inj]
  have hT : TimesOut gp.q gp.δt X c ↔ gp.timesOut (chainAt gp.n X c) := by
    show (gp.q ≤ bitCount X (c + 12 + setQwords) setQwords ∧
        (qwordAt X (c + 4)).toNat + gp.δt ≤ (qwordAt X (c + 1)).toNat) ↔
      (gp.q ≤ (bitSet gp.n X (c + 12 + setQwords)).card ∧
        (qwordAt X (c + 4)).toNat + gp.δt ≤ (qwordAt X (c + 1)).toNat)
    rw [cP]
  have hinc : (qwordAt X (c + 2) + 1#64).toNat = (qwordAt X (c + 2)).toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hh
  unfold eventChain events
  by_cases j : Justifies gp.q X c
  · rw [ite_eq_left j, ite_eq_left (hJ.1 j)]
    have lj := length_justifyChain (X := X) (c := c) hl
    have jr := justifyChain_reads (X := X) (c := c) hl
    have ar := advanceChain_reads (X := justifyChain X c) (c := c) (k := 3 * setQwords)
      (by rw [lj]; omega)
    have y : ∀ i, i < c + 12 → i ≠ c + 2 → i ≠ c + 3 → i ≠ c + 4 → i ≠ c + 5 → i ≠ c + 6 →
        i ≠ c + 9 → i ≠ c + 10 → i ≠ c + 11 →
        qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) i = qwordAt X i :=
      fun i hi a2 a3 a4 a5 a6 a9 a10 a11 => by rw [ar.1 i hi a2 a3 a4, jr.1 i a5 a6 a9 a10 a11]
    have y2 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 2) =
        qwordAt X (c + 2) + 1#64 := by
      rw [ar.2.1, jr.1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have y3 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 3) =
        qwordAt X c := by
      rw [ar.2.2.1, jr.1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have y4 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 4) =
        qwordAt X (c + 1) := by
      rw [ar.2.2.2.1, jr.1 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    have y5 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 5) =
        qwordAt X (c + 3) := by
      rw [ar.1 _ (by omega) (by omega) (by omega) (by omega), jr.2.1]
    have y6 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 6) =
        qwordAt X (c + 2) := by
      rw [ar.1 _ (by omega) (by omega) (by omega) (by omega), jr.2.2.1]
    have y9 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 9) = 1#64 := by
      rw [ar.1 _ (by omega) (by omega) (by omega) (by omega), jr.2.2.2.1]
    have y10 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 10) =
        qwordAt X (c + 2) := by
      rw [ar.1 _ (by omega) (by omega) (by omega) (by omega), jr.2.2.2.2.1]
    have y11 : qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (c + 11) =
        qwordAt X (c + 3) := by
      rw [ar.1 _ (by omega) (by omega) (by omega) (by omega), jr.2.2.2.2.2]
    have z : ∀ j', (j' = c + 12 ∨ j' = c + 12 + setQwords ∨ j' = c + 12 + 2 * setQwords) →
        ∀ d, d < setQwords →
          qwordAt (advanceChain (justifyChain X c) c (3 * setQwords)) (j' + d) = 0#64 :=
      fun j' hj' d hd => by
        have := ar.2.2.2.2.1 (j' + d - (c + 12)) (by omega)
        rwa [show c + 12 + (j' + d - (c + 12)) = j' + d by omega] at this
    refine ⟨?_, ⟨within_of_zero (z _ (.inl rfl)), within_of_zero (z _ (.inr (.inl rfl))),
      within_of_zero (z _ (.inr (.inr rfl)))⟩, by rw [y2, hinc]⟩
    simp only [drop_last]
    simp only [chainAt, y c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega),
      y (c + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega),
      y (c + 7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega),
      y (c + 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega), y2, y3, y4, y5, y6, y9, y10, y11, hinc,
      bitSet_of_zero hN (z _ (.inl rfl)), bitSet_of_zero hN (z _ (.inr (.inl rfl))),
      bitSet_of_zero hN (z _ (.inr (.inr rfl)))]
    refine chain_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [kept, FG.ChainState.advance]
    funext i
    by_cases hi : (qwordAt X (c + 2)).toNat = i
    · subst hi
      simp
    · simp [hi]
  · rw [ite_eq_right j, ite_eq_right (fun h => j (hJ.2 h))]
    by_cases t : TimesOut gp.q gp.δt X c
    · rw [ite_eq_left t, ite_eq_left (hT.1 t)]
      have ar := advanceChain_reads (X := X) (c := c) (k := 2 * setQwords) (by omega)
      have z : ∀ j', (j' = c + 12 ∨ j' = c + 12 + setQwords) → ∀ d, d < setQwords →
          qwordAt (advanceChain X c (2 * setQwords)) (j' + d) = 0#64 := fun j' hj' d hd => by
        have := ar.2.2.2.2.1 (j' + d - (c + 12)) (by omega)
        rwa [show c + 12 + (j' + d - (c + 12)) = j' + d by omega] at this
      have f : ∀ d, d < setQwords →
          qwordAt (advanceChain X c (2 * setQwords)) (c + 12 + 2 * setQwords + d) =
            qwordAt X (c + 12 + 2 * setQwords + d) := fun d _ => ar.2.2.2.2.2 _ (by omega)
      refine ⟨?_, ⟨within_of_zero (z _ (.inl rfl)), within_of_zero (z _ (.inr rfl)),
        hs.2.2.congr f⟩, by rw [ar.2.1, hinc]⟩
      simp only [chainAt, ar.1 c (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 1) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 5) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 6) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 7) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 8) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 9) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 10) (by omega) (by omega) (by omega) (by omega),
        ar.1 (c + 11) (by omega) (by omega) (by omega) (by omega), ar.2.1, ar.2.2.1, ar.2.2.2.1,
        hinc, bitSet_of_zero hN (z _ (.inl rfl)), bitSet_of_zero hN (z _ (.inr rfl)),
        bitSet_congr hN f]
      refine chain_ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl
      funext i
      by_cases h9 : qwordAt X (c + 9) = 0#64
      · simp [kept, FG.ChainState.advance, h9]
      · by_cases hi : i = (qwordAt X (c + 10)).toNat
        · simp [kept, FG.ChainState.advance, h9, hi]
        · simp [kept, FG.ChainState.advance, h9, hi]
    · rw [ite_eq_right t, ite_eq_right (fun h => t (hT.2 h))]
      exact ⟨kept_chainAt.symm, hs, Nat.le_succ _⟩

end GoldilocksAsm
