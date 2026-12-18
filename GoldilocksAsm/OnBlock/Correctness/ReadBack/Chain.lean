module

public import GoldilocksAsm.OnBlock.Correctness.ReadBack.ChainSteps

/-! # The chain state of the new block after a block is accepted

`OnBlock/Correctness/ReadBack/ConcreteState.lean` reads back the concrete state the block procedure
leaves when it accepts, for everything but the chain state of the new block. This file reads that
chain state: it is the one `stateTransition` of the abstract specification gives from the chain
state of the parent, as a concrete state keeps a chain state (`blockChain_acceptedState_new`). The
steps are those of `OnBlock/Correctness/ReadBack/ChainSteps.lean`, put together on the item of the
new block. Nothing here depends on the machine.

The theorem takes two conditions on the chain state of the parent in the concrete state: the bits of
its sets are within the validators (`SetsWithin`), and its height `h` is not the greatest quadword.
It gives the first back for the new block, and bounds the height of the new block by one more than
that of the parent. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## Chain states at two places -/

section
variable {n : Nat} {X Y : List UInt8} {c c' : Nat}

/-- A set reads only its own quadwords, wherever it is. -/
theorem bitSet_shift {j j' : Nat} (hN : n ≤ validatorLimit)
    (h : ∀ d, d < setQwords → qwordAt Y (j' + d) = qwordAt X (j + d)) :
    bitSet n Y j' = bitSet n X j := by
  have h1 : validatorLimit = 1048576 := rfl
  have h2 : setQwords = 16384 := rfl
  unfold bitSet
  refine Finset.filter_congr fun v _ => ?_
  have := v.isLt
  rw [h (v.val / 64) (by omega)]

/-- A chain state reads only its own quadwords, wherever it is. -/
theorem chainAt_shift (hN : n ≤ validatorLimit)
    (h : ∀ d, d < chainQwords → qwordAt Y (c' + d) = qwordAt X (c + d)) :
    chainAt n Y c' = chainAt n X c := by
  have h1 : chainQwords = 49164 := rfl
  have h2 : setQwords = 16384 := rfl
  have q : ∀ d, d < 12 → qwordAt Y (c' + d) = qwordAt X (c + d) := fun d hd => h d (by omega)
  have q0 : qwordAt Y c' = qwordAt X c := h 0 (by omega)
  have b0 : bitSet n Y (c' + 12) = bitSet n X (c + 12) :=
    bitSet_shift hN fun d hd => by rw [Nat.add_assoc, Nat.add_assoc]; exact h _ (by omega)
  have b1 : bitSet n Y (c' + 12 + setQwords) = bitSet n X (c + 12 + setQwords) :=
    bitSet_shift hN fun d hd => by
      have := h (12 + setQwords + d) (by omega)
      rwa [show c' + (12 + setQwords + d) = c' + 12 + setQwords + d by omega,
        show c + (12 + setQwords + d) = c + 12 + setQwords + d by omega] at this
  have b2 : bitSet n Y (c' + 12 + 2 * setQwords) = bitSet n X (c + 12 + 2 * setQwords) :=
    bitSet_shift hN fun d hd => by
      have := h (12 + 2 * setQwords + d) (by omega)
      rwa [show c' + (12 + 2 * setQwords + d) = c' + 12 + 2 * setQwords + d by omega,
        show c + (12 + 2 * setQwords + d) = c + 12 + 2 * setQwords + d by omega] at this
  simp only [chainAt, q0, q 1 (by omega), q 2 (by omega), q 3 (by omega), q 4 (by omega),
    q 5 (by omega), q 6 (by omega), q 7 (by omega), q 8 (by omega), q 9 (by omega),
    q 10 (by omega), q 11 (by omega), b0, b1, b2]

/-- `SetsWithin` reads only the quadwords of the sets, wherever they are. -/
theorem SetsWithin.shift (hs : SetsWithin n X c)
    (h : ∀ d, d < chainQwords → qwordAt Y (c' + d) = qwordAt X (c + d)) : SetsWithin n Y c' := by
  have h1 : chainQwords = 49164 := rfl
  have h2 : setQwords = 16384 := rfl
  have key : ∀ t, t + setQwords ≤ 3 * setQwords → Within n X (c + 12 + t) →
      Within n Y (c' + 12 + t) := fun t ht hw d hd b hb hbit =>
    hw d hd b hb (by
      rw [show c' + 12 + t + d = c' + (12 + t + d) by omega, h _ (by omega)] at hbit
      rwa [show c + 12 + t + d = c + (12 + t + d) by omega])
  exact ⟨key 0 (by omega) hs.1, key setQwords (by omega) hs.2.1,
    key (2 * setQwords) (by omega) hs.2.2⟩

end

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ b ∈ l₂, ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => exact fun b hb => absurd hb List.not_mem_nil
  | cons hr _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

/-! ## The chain state of the new block after the height events -/

section
variable (gp : FG.FGParams) {A B : List UInt8} {i : Nat} {a : BlockArg gp.n}

/-- **The chain state of the new block after the height events** is the one `stateTransition` gives
from the chain state of the block at index `i`, as a concrete state keeps a chain state. The bits of
its sets are within the validators, and its height is at most one more than that of the block at
index `i`. -/
theorem chainAt_eventState (hN : gp.n ≤ validatorLimit) (hB : B.length = stateBytes)
    (h : Accepts gp.n A B i) (hd : absArg gp.n A = some a)
    (hs : SetsWithin gp.n B (blockAt i + 3))
    (hh : (qwordAt B (blockAt i + 3 + 2)).toNat + 1 < 2 ^ 64) :
    ∃ σ, gp.stateTransition (blockChain gp.n B i) ⟨a.root, a.slot, a.proposer, a.atts⟩ = some σ ∧
      chainAt gp.n (eventState gp.n gp.δt A B i) (blockAt (blockCount B) + 3) = kept σ ∧
      SetsWithin gp.n (eventState gp.n gp.δt A B i) (blockAt (blockCount B) + 3) ∧
      (qwordAt (eventState gp.n gp.δt A B i) (blockAt (blockCount B) + 3 + 2)).toNat ≤
        (qwordAt B (blockAt i + 3 + 2)).toNat + 1 := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have h1 : chainQwords = 49164 := rfl
  have h2 : stateQwords = 788864 := rfl
  have h3 : blockCapacity = 16 := rfl
  have ec : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  obtain ⟨hroot, -, hslot, -, hf⟩ := absArg_eq_some hd
  have hcount : min (argCount A) blockAttCapacity = argCount A := Nat.min_eq_left h.1.1
  rw [argItems, hcount] at hf
  -- the assertions of the state transition
  have hassert : (blockChain gp.n B i).s < a.slot ∧
      ∀ x ∈ a.atts, x.WellFormed ∧ (blockChain gp.n B i).validAtt x := by
    refine ⟨by rw [hslot]; exact h.2.2.2.2.1.1, fun x hx => ?_⟩
    obtain ⟨w, hw, hwx⟩ := forall₂_mem_right hf x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    exact (attAsserted_iff A B (blockAt i + 3) k hwx).1
      (h.2.2.2.2.1.2 k (List.mem_range.1 hk))
  refine ⟨_, ite_eq_left hassert, ?_⟩
  -- the item of the new block, with the latest block and the slot
  have lS := length_startState (A := A) (i := i) hB' hc
  have hS : ∀ d, d < chainQwords → qwordAt (startState A B i) (blockAt (blockCount B) + 3 + d) =
      qwordAt B (blockAt i + 3 + d) := fun d hd => qwordAt_startState_chain hB' hc hd
  have hX : 8 * (blockAt (blockCount B) + 3 + chainQwords) ≤ (startState A B i).length := by
    rw [lS]; omega
  have m := chainAt_setHead (n := gp.n) hN hX (qwordAt A 0) (qwordAt A 3)
  rw [chainAt_shift hN hS] at m
  -- the votes
  have v := chainAt_foldl_voteItem (c := blockAt (blockCount B) + 3) hN hf _
    (by rw [m.2.1]; exact hX)
  rw [← voteItems_eq_foldl, m.1] at v
  have q2 : qwordAt (voteState A B i) (blockAt (blockCount B) + 3 + 2) =
      qwordAt B (blockAt i + 3 + 2) := by
    rw [voteState, qwordAt_voteItems_of_lt hv (by rw [m.2.1]; exact hX) (by omega),
      qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega), hS 2 (by omega)]
  have lV : 8 * (blockAt (blockCount B) + 3 + chainQwords) ≤ (voteState A B i).length := by
    rw [length_voteState hB' hc hv]; omega
  have sV : SetsWithin gp.n (voteState A B i) (blockAt (blockCount B) + 3) :=
    v.2.2 (m.2.2 (hs.shift hS))
  -- the height events
  have f := chainAt_finalChain gp hN lV sV
  have e := chainAt_eventChain gp hN (X := finalState gp.n A B i)
    (c := blockAt (blockCount B) + 3)
    (by rw [length_finalState hB' hc hv]; omega) f.2.1 (by
      rw [show qwordAt (finalState gp.n A B i) (blockAt (blockCount B) + 3 + 2) = _ from f.2.2, q2]
      exact hh)
  refine ⟨?_, e.2.1, ?_⟩
  · refine e.1.trans ?_
    rw [show chainAt gp.n (finalState gp.n A B i) (blockAt (blockCount B) + 3) = _ from f.1,
      kept_events, ← heightEvents_eq]
    refine congrArg (fun τ => kept (gp.heightEvents τ)) ?_
    refine (show chainAt gp.n (voteState A B i) (blockAt (blockCount B) + 3) = _ from v.1).trans ?_
    rw [hroot, hslot]
    exact foldl_processAtt_L (n := gp.n) (argRoot A) a.atts
      { blockChain gp.n B i with s := argSlot A }
  · refine Nat.le_trans e.2.2 ?_
    rw [show qwordAt (finalState gp.n A B i) (blockAt (blockCount B) + 3 + 2) = _ from f.2.2, q2]

/-- **The chain state of the new block after a block is accepted** is the one `stateTransition`
gives from the chain state of the block at index `i`, as a concrete state keeps a chain state. The
bits of its sets are within the validators, and its height is at most one more than that of the
block at index `i`. -/
theorem blockChain_acceptedState_new (hN : gp.n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (h : Accepts gp.n A B i) (hd : absArg gp.n A = some a)
    (hs : SetsWithin gp.n B (blockAt i + 3))
    (hh : (blockChain gp.n B i).h + 1 < 2 ^ 64) :
    ∃ σ, gp.stateTransition (blockChain gp.n B i) ⟨a.root, a.slot, a.proposer, a.atts⟩ = some σ ∧
      blockChain gp.n (acceptedState gp.n gp.δt A B i) (blockCount B) = kept σ ∧
      SetsWithin gp.n (acceptedState gp.n gp.δt A B i) (blockAt (blockCount B) + 3) ∧
      (blockChain gp.n (acceptedState gp.n gp.δt A B i) (blockCount B)).h ≤
        (blockChain gp.n B i).h + 1 := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have ha : attQwords = 97 := rfl
  have ec : blockAt (blockCount B) = 102 + 49167 * blockCount B := rfl
  have r : ∀ d, d < chainQwords →
      qwordAt (acceptedState gp.n gp.δt A B i) (blockAt (blockCount B) + 3 + d) =
        qwordAt (eventState gp.n gp.δt A B i) (blockAt (blockCount B) + 3 + d) := fun d _ => by
    rw [qwordAt_acceptedState_of_lt hN hB hcB h (by omega),
      qwordAt_cachedState_of_ne hB' hc hv (by omega),
      qwordAt_justState_of_ne hB' hc hv (by omega) (by omega) (by omega)]
  obtain ⟨σ, h1, h2, h3, h4⟩ := chainAt_eventState gp hN hB h hd hs hh
  refine ⟨σ, h1, (chainAt_shift hN r).trans h2, h3.shift r, ?_⟩
  show (qwordAt (acceptedState gp.n gp.δt A B i) (blockAt (blockCount B) + 3 + 2)).toNat ≤ _
  rw [r 2 (by decide)]
  exact h4

/-- **The representation invariant holds after a block is accepted.** The blocks the concrete state
had are as they were; the sets of the new block are within the validators and its height is at most
one more than that of its parent, which is an older block. -/
theorem Inv_acceptedState (hN : gp.n ≤ validatorLimit) (hB : B.length = stateBytes)
    (hI : Inv gp.n B) (h : Accepts gp.n A B i) : Inv gp.n (acceptedState gp.n gp.δt A B i) := by
  obtain ⟨a, hd⟩ := absArg_of_argChecked h.1
  obtain ⟨-, e2, e3⟩ := atts_acceptedState (δt := gp.δt) hN hB hI h hd
  obtain ⟨e4, e5⟩ := parentsFirst_acceptedState (δt := gp.δt) hN hB hI h
  have hi : i < blockCount B := h.2.2.1.1
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  have h3 : blockCapacity = 16 := rfl
  have h2 : setQwords = 16384 := rfl
  have eb : ∀ k, blockAt k = 102 + 49167 * k := fun _ => rfl
  obtain ⟨hs, hh⟩ := hI.chains i hi
  obtain ⟨σ, -, -, n3, n4⟩ := blockChain_acceptedState_new gp hN hB hI.attCount_le h hd hs
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ hh) (by omega))
  refine ⟨e2, e3, e4, e5, fun k hk => ?_⟩
  rw [blockCount_acceptedState hN hB hI.attCount_le h] at hk
  by_cases hkc : k < blockCount B
  · have q : ∀ j, blockAt k + 3 ≤ j → j < blockAt (k + 1) →
        qwordAt (acceptedState gp.n gp.δt A B i) j = qwordAt B j := fun j h1 h2 =>
      qwordAt_acceptedState_old hN hB hI.attCount_le h (by rw [eb] at h1; omega)
        (by rw [eb] at h2 ⊢; omega)
    obtain ⟨⟨s1, s2, s3⟩, hk1⟩ := hI.chains k hkc
    refine ⟨⟨s1.congr fun d hd => q _ (by omega) (by rw [eb, eb]; omega),
      s2.congr fun d hd => q _ (by omega) (by rw [eb, eb]; omega),
      s3.congr fun d hd => q _ (by omega) (by rw [eb, eb]; omega)⟩, ?_⟩
    rw [q _ (by omega) (by rw [eb, eb]; omega)]; exact hk1
  · have : k = blockCount B := by omega
    subst this
    exact ⟨n3, Nat.le_trans n4 (Nat.succ_le_succ (Nat.le_trans hh (by omega)))⟩

end

/-- The concrete state after a block is accepted has the size of a concrete state. -/
theorem length_acceptedState {n δt : Nat} {A B : List UInt8} {i : Nat} (hN : n ≤ validatorLimit)
    (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity) (h : Accepts n A B i) :
    (acceptedState n δt A B i).length = stateBytes := by
  have hB' : 8 * stateQwords ≤ B.length := by rw [hB]; exact Nat.le_refl _
  have hc := h.1.2.2.2.1
  have hv := vals_of_argChecked hN h.1
  have hX : (cachedState n δt A B i).length = stateBytes := by
    rw [length_cachedState hB' hc hv, hB]
  have hf := fits_of_room hX (room_cachedState (n := n) (δt := δt) (i := i) hB' hc hv
    hcB h.2.2.2.2.2)
  exact length_raiseBlocks (length_addItems hX hf _ (Nat.le_refl _))

/-- The representation invariant after a block is accepted, for the parameters `P` of the abstract
specification. -/
theorem Inv_acceptedState_params (P : Params) {A B : List UInt8} {i : Nat}
    (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes) (hI : Inv P.n B)
    (h : Accepts P.n A B i) : Inv P.n (acceptedState P.n P.δt A B i) :=
  Inv_acceptedState P.fg hN hB hI h

/-- The same for the parameters `P` of the abstract specification, with `chainStep`. -/
theorem chainStep_acceptedState (P : Params) {A B : List UInt8} {i : Nat} {a : BlockArg P.n}
    (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes) (hcB : attCount B ≤ attCapacity)
    (h : Accepts P.n A B i) (hd : absArg P.n A = some a)
    (hs : SetsWithin P.n B (blockAt i + 3)) (hh : (blockChain P.n B i).h + 1 < 2 ^ 64) :
    ∃ σ : FG.ChainState P.n,
      chainStep P (blockChain P.n B i) ⟨a.root, a.slot, a.proposer, a.atts⟩ = some σ ∧
      blockChain P.n (acceptedState P.n P.δt A B i) (blockCount B) = kept σ ∧
      SetsWithin P.n (acceptedState P.n P.δt A B i) (blockAt (blockCount B) + 3) ∧
      (blockChain P.n (acceptedState P.n P.δt A B i) (blockCount B)).h ≤
        (blockChain P.n B i).h + 1 :=
  blockChain_acceptedState_new P.fg hN hB hcB h hd hs hh

end GoldilocksAsm
