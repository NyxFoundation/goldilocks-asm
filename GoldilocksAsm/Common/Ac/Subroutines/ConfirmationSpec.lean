module

public import GoldilocksAsm.Common.Ac.Subroutines.Confirmation
public import GoldilocksAsm.Common.Ac.Subroutines.OptimisticSpec
public import GoldilocksAsm.AcOnTick.Executable
import GoldilocksAsm.OnBlock.ExecutableSpec
import GoldilocksAsm.Common.Ac.BasicSpec

/-! # What `.Lconfirmation` leaves and the confirmation update of the abstract values

`.Lconfirmation` reads the votes of the pool as quadwords and the blocks by their indices, and
leaves what `ConfirmationLeft` says (`Common/Ac/Subroutines/Confirmation.lean`). The functions on
abstract values state the confirmation update by roots and by lists of validators
(`updateConfirmationValue`, `AcOnTick/Executable.lean`). This file proves that the two agree
(`confirmation_value`): with the locks of the lock table in place of those of the concrete state,
the concrete state the subroutine leaves has the value of `updateConfirmationValue`.

The subroutine does not test that the block with a majority is in the tree of the frame, and the
function does. The two agree because the supporters of a block outside that tree are supporters of
`F`, which is deeper (`IsDeepest.framed`). Nothing here depends on the machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-! ## The confirmation update, by its result -/

section
variable {sp : AC.ACParams} {v : AbsNodeValue sp.n} {u : Nat}

theorem updateConfirmationValue_none (h : confirmationValue sp v u = none) :
    updateConfirmationValue sp v u =
      { v with
        saved := (List.range lockWindowLimit).map fun i =>
          if i + 1 = lockWindowLimit then none else v.saved[i]?.join } := by
  unfold updateConfirmationValue
  rw [h]

theorem updateConfirmationValue_some {c : Nat} {dfo dso : Option Nat}
    (h : confirmationValue sp v u = some c)
    (hf : deepestValue v.sigma ((((v.sigma.tree.map Prod.fst).filter fun r =>
        inFrame v.sigma r && decide (r ≠ sp.genesisRoot) && anc v.sigma.tree r c &&
          !conflictsValue v.sigma v.locks (u + 1) r)).filter fun r =>
        decide (sp.committeeSize ≤ 2 * confirmationScoreValue sp v u r)) = dfo)
    (hs : deepestValue v.sigma ((((v.sigma.tree.map Prod.fst).filter fun r =>
        inFrame v.sigma r && decide (r ≠ sp.genesisRoot) && anc v.sigma.tree r c &&
          !conflictsValue v.sigma v.locks (u + 1) r)).filter (slowValue sp v)) = dso) :
    updateConfirmationValue sp v u =
      { (if conflictsValue v.sigma v.locks (u + 1) c = true then
          ({ v with
            saved := (List.range lockWindowLimit).map fun i =>
              if i + 1 = lockWindowLimit then some c else v.saved[i]?.join } : AbsNodeValue sp.n)
        else updateLatestValue
          { v with
            saved := (List.range lockWindowLimit).map fun i =>
              if i + 1 = lockWindowLimit then some c else v.saved[i]?.join } c) with
        locks := liveLocksValue v.sigma (v.locks ++
          ((dfo.map fun b =>
              (⟨b, u, true, fastExpiryAtValue sp v.sigma v.locks (u + 1) u⟩ : AC.Lock)).toList ++
            (dso.map fun b => (⟨b, u, false, u + sp.k⟩ : AC.Lock)).toList)) (u + 1) } := by
  subst hf hs
  unfold updateConfirmationValue
  rw [h]

end

/-! ## Lists and counts -/

/-- The one member a function keeps of a list of one. -/
private theorem filterMap_one {α β : Type} (f : α → Option β) {x : α} {y : β}
    (h : f x = some y) : [x].filterMap f = [y] := by
  rw [List.filterMap_cons, h]
  rfl

/-- The move of `latest_confirmed` does not read the locks. -/
private theorem updateLatest_locks {n : Nat} (w : AbsNodeValue n) (X : List AC.Lock) (c : Nat) :
    ({ updateLatestValue w c with locks := X } : AbsNodeValue n) =
      updateLatestValue { w with locks := X } c := by
  show ({ (if (inFrame w.sigma w.latestConfirmed &&
      anc w.sigma.tree c w.latestConfirmed) = true then w
        else { w with latestConfirmed := c }) with locks := X } : AbsNodeValue n) =
    if (inFrame w.sigma w.latestConfirmed && anc w.sigma.tree c w.latestConfirmed) = true then
      { w with locks := X }
    else { w with locks := X, latestConfirmed := c }
  by_cases hC : (inFrame w.sigma w.latestConfirmed && anc w.sigma.tree c w.latestConfirmed) = true
  · rw [ite_eq_left hC, ite_eq_left hC]
  · rw [ite_eq_right hC, ite_eq_right hC]

/-- A count above 0 counts an index. -/
private theorem countTo_exists {φ : Nat → Prop} [DecidablePred φ] : ∀ {k : Nat},
    0 < countTo φ k → ∃ i, i < k ∧ φ i
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | k + 1, h => by
    by_cases hp : φ k
    · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rw [countTo_neg hp] at h
      obtain ⟨i, hi, hpi⟩ := countTo_exists h
      exact ⟨i, by omega, hpi⟩

/-- A property that holds of more indices counts more. -/
private theorem countTo_mono {φ ψ : Nat → Prop} [DecidablePred φ] [DecidablePred ψ] : ∀ {k : Nat},
    (∀ i, i < k → φ i → ψ i) → countTo φ k ≤ countTo ψ k
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    have ih := countTo_mono (k := k) fun i hi => h i (by omega)
    by_cases hp : φ k
    · rw [countTo_pos hp, countTo_pos (h k (Nat.lt_succ_self k) hp)]; omega
    · rw [countTo_neg hp]
      by_cases hq : ψ k
      · rw [countTo_pos hq]; omega
      · rw [countTo_neg hq]; exact ih

/-- A vote of a pool has the time the pool accepted it. -/
private theorem voteStamp_lt_top {n : Nat} : ∀ (E : List (AC.Vote n × Time)) {x : AC.Vote n},
    x ∈ E.map Prod.fst → voteStampValue E x < ⊤
  | [], _, h => nomatch h
  | (a, t) :: E, x, h => by
    unfold voteStampValue
    rw [List.lookup_cons]
    by_cases e : x = a
    · rw [show (x == a) = true from beq_iff_eq.2 e]
      exact WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)
    · rw [show (x == a) = false from beq_eq_false_iff_ne.2 e]
      exact voteStamp_lt_top E ((List.mem_cons.1 h).resolve_left e)

/-! ## A concrete state with the same part of `Σ` -/

section
variable {n : Nat} {B B' : List UInt8}

-- The root of `F`, in the part of `Σ`.
example : attQwords + 1 = 97 + 1 ∧ sigmaQwords = 786774 := ⟨rfl, rfl⟩

private theorem rootF_of_sigma (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) :
    rootF B' = rootF B := by
  unfold rootF; rw [h (attQwords + 1) (by decide)]

private theorem ancOf_of_sigma (hc : blockCount B ≤ 16)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {a i : Nat} (ha : a < 16)
    (hi : i < 16) : AncOf B' a i ↔ AncOf B a i := by
  unfold AncOf
  rw [tree_of_sigma hc h, blockRoot_of_sigma h ha, blockRoot_of_sigma h hi]

private theorem frameAt_of_sigma (hc : blockCount B ≤ 16)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {a : Nat} (ha : a < 16) :
    FrameAt B' a ↔ FrameAt B a := by
  unfold FrameAt
  rw [tree_of_sigma hc h, blockRoot_of_sigma h ha, rootF_of_sigma h]

/-- The deepest block of a concrete state with the same part of `Σ`. -/
private theorem IsDeepest.of_sigma (hn : n ≤ validatorLimit) (hI : Inv n B)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {φ : Nat → Prop} {d : Nat}
    (hd : IsDeepest n B' φ d) : IsDeepest n B φ d := by
  have hc : blockCount B ≤ 16 := hI.blockCount_le
  unfold IsDeepest IsDeepestTo at hd ⊢
  rw [blockCount_of_sigma h] at hd
  rcases hd with h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · refine .inr ⟨h1, h2, fun a ha hp => (h3 a ha hp).imp id fun hde => ?_⟩
    unfold Deeper depthAt at hde ⊢
    rw [absValue_of_sigma hn hI h, blockRoot_of_sigma h (show d < 16 by omega),
      blockRoot_of_sigma h (show a < 16 by omega)] at hde
    exact hde

/-- The deepest block of a property is that of a property the blocks have alike. -/
private theorem IsDeepest.congr {φ ψ : Nat → Prop} {d : Nat}
    (h : ∀ a, a < blockCount B → (φ a ↔ ψ a)) (hd : IsDeepest n B φ d) : IsDeepest n B ψ d := by
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1, fun a ha hp => h2 a ha ((h a ha).2 hp)⟩
  · exact .inr ⟨h1, (h d h1).1 h2, fun a ha hp => h3 a ha ((h a ha).2 hp)⟩

/-- The index of the deepest block is 16 or that of a block. -/
private theorem IsDeepest.index {φ : Nat → Prop} {d : Nat} (hd : IsDeepest n B φ d) :
    d = 16 ∨ d < blockCount B := by
  rcases hd with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact .inl h1
  · exact .inr h1

/-- The root of the block at an index, in a concrete state with the same part of `Σ`. -/
private theorem rootOption_of_sigma (hc : blockCount B ≤ 16)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) (d : Nat) :
    rootOption B' d = rootOption B d := by
  unfold rootOption
  rw [blockCount_of_sigma h]
  by_cases hd : d < blockCount B
  · rw [ite_eq_left hd, ite_eq_left hd, blockRoot_of_sigma h (show d < 16 by omega)]
  · rw [ite_eq_right hd, ite_eq_right hd]

end

/-! ## The view of the update -/

section
variable (sp : AC.ACParams) {D : Nat} {B : List UInt8} {σ : BitVec 64} {u : Nat}

/-- The quadword of the time the support of the update of the slot `u` is resolved before. -/
private theorem confirmationFreeze_toNat (hu : σ.toNat = u + 1)
    (hb : 4 * (D * σ.toNat) + 2 * D < 2 ^ 64) :
    (confirmationFreeze D σ).toNat = 4 * (D * u) + 2 * D := by
  unfold confirmationFreeze
  rw [hu, Nat.mul_succ] at *
  rw [toNat_small (by omega)]
  omega

/-- **The view of the confirmation update**: the votes `.Lconfirmation` has `.LpoolView` take, in a
concrete state whose current slot is the slot `u + 1` of the call, stand for the view of the update
of the slot `u` (`confirmationViewValue`). -/
theorem confirmationView_viewOf (hD : sp.Δ = (D : Int)) (L : List AC.Lock)
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16) (hσ : σ.toNat = currentSlot B)
    (hu : σ.toNat = u + 1) (hb : 4 * (D * σ.toNat) + 2 * D < 2 ^ 64) (uq : BitVec 64) :
    ViewOf sp.n B (u : Int) (confirmationView D sp.n B σ uq)
      (confirmationViewValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        u) := by
  have h1 : ∀ t : BitVec 64, ((1#64 : BitVec 64) &&& 1#64 ≠ 0#64 ∨ t.toNat < uq.toNat) ↔
      AC.ETime.of (t.toNat : Int) < ⊤ := fun t =>
    ⟨fun _ => WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _), fun _ => .inl (by decide)⟩
  have h2 : ∀ t : BitVec 64, ((1#64 : BitVec 64) &&& 2#64 ≠ 0#64 ∨
      t.toNat < (confirmationFreeze D σ).toNat) ↔
      AC.ETime.of (t.toNat : Int) < AC.ETime.of (4 * sp.Δ * (u : Int) + 2 * sp.Δ) := fun t => by
    have e : 4 * sp.Δ * (u : Int) + 2 * sp.Δ = ((4 * (D * u) + 2 * D : Nat) : Int) := by
      rw [hD]
      push_cast
      rw [Int.mul_assoc]
    rw [confirmationFreeze_toNat hu hb, e]
    unfold AC.ETime.of
    rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe, Int.ofNat_lt]
    exact ⟨fun h => h.resolve_left (by decide), .inr⟩
  have key := poolView_cutoffs (n := sp.n) (c₁ := uq) hw hc hσ h1 h2 (WithBot.bot_lt_coe _)
  rw [ite_eq_right (show ¬ currentSlot B = 0 by omega),
    show ((currentSlot B : Int) - 1) = (u : Int) by omega] at key
  have eP : cutViewValue (absNodeValue sp.n B) (absNodeValue sp.n B).poolBefore ⊤
      (AC.ETime.of (4 * sp.Δ * (u : Int) + 2 * sp.Δ)) =
      confirmationViewValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        u := by
    unfold cutViewValue confirmationViewValue
    rw [List.filter_eq_self.2 fun x hx => decide_eq_true (voteStamp_lt_top _ hx)]
    rfl
  rw [eP] at key
  exact key

end

/-! ## The result is in the tree of the frame -/

section
variable {n : Nat} {B : List UInt8} {j : Int} {V : List ViewVote}
  {P : List (AC.Vote n) × List (AC.Vote n)}

/-- The root of a block of the concrete state is a root of the tree. -/
private theorem root_mem {i : Nat} (hi : i < blockCount B) :
    blockRoot B i ∈ (tree B).map Prod.fst := by
  refine List.mem_map.2 ⟨(blockRoot B i, blockParent B i), ?_, rfl⟩
  rw [tree, List.mem_reverse]
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- The head of a vote that counts as a supporter of a block is a block of the tree of the frame
that has the block as an ancestor. -/
private theorem supports_head (hc : blockCount B ≤ 16) (hV : ViewOf n B j V P) {a i : Nat}
    (hi : i < V.length) (hs : SupportsAt B V a i) :
    indexOf B (voteAt V i).2.1 < blockCount B ∧ FrameAt B (indexOf B (voteAt V i).2.1) ∧
      AncOf B a (indexOf B (voteAt V i).2.1) := by
  obtain ⟨hf, -, -, he, hanc⟩ := hs
  obtain ⟨x, -, -, hxh, -, hsup⟩ := hV.vote_mem hi
  have hfr := hV.framed x (hsup hf)
  rw [← hxh] at hfr
  exact ⟨he, ((anc_index_right hc _).1 hfr).2, hanc⟩

/-- **The result of the update is in the tree of the frame**: the deepest block with a majority in
a view is the deepest one of the tree of the frame with a majority. The supporters of a block
outside that tree are supporters of `F`, which is deeper. -/
theorem IsDeepest.framed (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hV : ViewOf n B j V P) {d : Nat} (h : IsDeepest n B (MajorityAt B V) d) :
    IsDeepest n B (fun a => FrameAt B a ∧ MajorityAt B V a) d := by
  rcases h with ⟨rfl, h⟩ | ⟨hd, hp, h⟩
  · exact .inl ⟨rfl, fun a ha hpa => h a ha hpa.2⟩
  · suffices hf : FrameAt B d from .inr ⟨hd, ⟨hf, hp⟩, fun a ha hpa => h a ha hpa.2⟩
    have hp' : countTo (FirstAt V) V.length < 2 * countTo (SupportsAt B V d) V.length := hp
    obtain ⟨i, hi, hs⟩ := countTo_exists (φ := SupportsAt B V d) (k := V.length) (by omega)
    obtain ⟨he, hfe, hanc⟩ := supports_head hc hV hi hs
    have hfe' : anc (tree B) (rootF B) (blockRoot B (indexOf B (voteAt V i).2.1)) = true := hfe
    rcases anc_chain _ hw hanc hfe' with h1 | h1
    · obtain ⟨f, hf, ef⟩ := mem_tree_root (anc_mem_left hfe')
      have hff : FrameAt B f := by
        show anc (tree B) (rootF B) (blockRoot B f) = true
        rw [ef]; exact anc_refl _ (anc_mem_left hfe')
      by_cases e : d = f
      · rw [e]; exact hff
      · exfalso
        have hmono := countTo_mono (φ := SupportsAt B V d) (ψ := SupportsAt B V f) (k := V.length)
          fun i hi hs => by
            obtain ⟨he', hfe2, -⟩ := supports_head hc hV hi hs
            refine ⟨hs.1, hs.2.1, hf, he', ?_⟩
            show anc (tree B) (blockRoot B f) _ = true
            rw [ef]; exact hfe2
        have hmaj : MajorityAt B V f := by
          show countTo (FirstAt V) V.length < 2 * countTo (SupportsAt B V f) V.length
          omega
        have hdf : AncOf B d f := by
          show anc (tree B) (blockRoot B d) (blockRoot B f) = true
          rw [ef]; exact h1
        have hlt := depthAt_lt (n := n) hw hf hff hdf e hd
        rcases h f hf hmaj with e' | hde
        · exact e e'.symm
        · rcases hde with x | ⟨x, -⟩ <;> omega
    · exact h1

end

/-! ## The last place of `saved` and the new locks -/

section
variable {n : Nat} {B B' : List UInt8}

/-- **The value after the result of the update is saved**: the last place of `saved` has the root
of the block at the index `d`, none for the index 16. -/
theorem absNodeValue_saved (hn : n ≤ validatorLimit) (hI : InvNode n B) (hB : B.length = 6310912)
    (d : Nat) :
    absNodeValue n (savedBytes B d) =
      { absNodeValue n B with
        saved := (List.range lockWindowLimit).map fun i =>
          if i + 1 = lockWindowLimit then (if d = 16 then none else some (blockRoot B d))
          else (absNodeValue n B).saved[i]?.join } := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hw8 : lockWindowLimit = 8 := rfl
  have hsa : savedAt = 788778 := rfl
  have hq : ∀ j, j ≠ 788792 → j ≠ 788793 → qwordAt (savedBytes B d) j = qwordAt B j :=
    fun j h1 h2 => qwordAt_savedBytes hB d h1 h2
  have em : ((List.range (blockCount B)).map fun i =>
      ({ blockMetadata n B i with
        stamp := stampAt (savedBytes B d) (metaAt i + metaStampAt) } : BlockMetadata n)) =
      (List.range (blockCount B)).map (blockMetadata n B) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hm : metaAt i = 786774 + 117 * i := rfl
    have hs : metaStampAt = 115 := rfl
    unfold stampAt
    rw [hq (metaAt i + metaStampAt) (by omega) (by omega),
      hq (metaAt i + metaStampAt + 1) (by omega) (by omega)]
    rfl
  have hv : optionAt (savedBytes B d) votedSlotAt = optionAt B votedSlotAt := by
    unfold optionAt
    rw [hq votedSlotAt (by decide) (by decide), hq (votedSlotAt + 1) (by decide) (by decide)]
  have hr : optionAt (savedBytes B d) restartTimeAt = optionAt B restartTimeAt := by
    unfold optionAt
    rw [hq restartTimeAt (by decide) (by decide), hq (restartTimeAt + 1) (by decide) (by decide)]
  have es : savedRoots (savedBytes B d) = (List.range lockWindowLimit).map fun i =>
      if i + 1 = lockWindowLimit then (if d = 16 then none else some (blockRoot B d))
      else (absNodeValue n B).saved[i]?.join := by
    unfold savedRoots
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    by_cases e : i + 1 = lockWindowLimit
    · rw [ite_eq_left e, show savedAt + 2 * i = 788792 by omega]
      unfold optionAt savedBytes
      by_cases h16 : d = 16
      · rw [ite_eq_left h16, ite_eq_left h16, qwordAt_setQword_self _ (by omega)]
        rfl
      · rw [ite_eq_right h16, ite_eq_right h16, qwordAt_setQword_self _ (by qword_bound),
          qwordAt_setQword_ne _ (by qword_bound) (by omega),
          qwordAt_setQword_self _ (by qword_bound), ite_eq_right (by decide), ← blockAt_eq]
        rfl
    · rw [ite_eq_right e]
      have e2 : (absNodeValue n B).saved[i]?.join = optionAt B (savedAt + 2 * i) := by
        show (savedRoots B)[i]?.join = _
        unfold savedRoots
        rw [List.getElem?_map, List.getElem?_range hi']
        rfl
      rw [e2]
      unfold optionAt
      rw [hq (savedAt + 2 * i) (by omega) (by omega),
        hq (savedAt + 2 * i + 1) (by omega) (by omega)]
  rw [absNodeValue_lastSaved hn hI fun j _ _ h1 h2 => hq j h1 h2, em, hv, hr, es,
    hq 788859 (by omega) (by omega)]
  rfl

/-- **The lock a new lock gives the lock table is the live lock of the abstract values**: for a
concrete state `B'` with the part of `Σ` of `B`, a block of the tree of the frame, and an expiry
not before the slot `s`. -/
private theorem addedLock_live (hn : n ≤ validatorLimit) (hI : Inv n B)
    (h : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j) {e sl ex s : Nat} {fa : Bool}
    (hfe : e < blockCount B → FrameAt B e) (hex : s ≤ ex) {Ls : List AC.Lock}
    (hA : AddedLock B' e (fun r => { block := r, slot := sl, fast := fa, expiry := ex }) Ls) :
    Ls = liveLocksValue (absValue n B)
      ((rootOption B e).map fun b =>
        ({ block := b, slot := sl, fast := fa, expiry := ex } : AC.Lock)).toList s := by
  have hc : blockCount B ≤ 16 := hI.blockCount_le
  have hbc := blockCount_of_sigma h
  have hc' : blockCount B' ≤ 16 := by rw [hbc]; exact hc
  have hw' : ParentsFirst (tree B') := by rw [tree_of_sigma hc h]; exact hI.parentsFirst
  rcases hA with ⟨rfl, rfl⟩ | ⟨hlt, a, ha, rfl⟩
  · rw [show rootOption B 16 = none from ite_eq_right (by omega)]
    rfl
  · have hlt0 : e < blockCount B := by rw [← hbc]; exact hlt
    have hfe1 : FrameAt B' e := (frameAt_of_sigma hc h (by omega)).2 (hfe hlt0)
    have ha' : IsNewestTo (fun y => AncOf B' y e ∧ CandidateAt B' y) (blockCount B') a := by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, fun y hy hp => h2 y hy ⟨hlt, hp⟩⟩
      · exact .inr ⟨h1, h2.2, fun y hy hp => h3 y hy ⟨hlt, hp⟩⟩
    have halt : a < blockCount B' := by
      rcases ha' with ⟨-, hno⟩ | ⟨h1, -⟩
      · have hfe' : anc (tree B') (rootF B') (blockRoot B' e) = true := hfe1
        obtain ⟨f, hf, ef⟩ := mem_tree_root (anc_mem_left hfe')
        refine absurd ⟨?_, .inl ?_⟩ (hno f hf)
        · show anc (tree B') (blockRoot B' f) (blockRoot B' e) = true
          rw [ef]; exact hfe'
        · rw [ef]; exact anc_refl _ (anc_mem_left hfe')
      · exact h1
    have hva : viableAncestorValue (absValue n B') (blockRoot B' e) = some (blockRoot B' a) :=
      (ha'.value (n := n) hc' hw').trans (ite_eq_left halt)
    rw [absValue_of_sigma hn hI h, blockRoot_of_sigma h (show e < 16 by omega)] at hva
    rw [show rootOption B e = some (blockRoot B e) from ite_eq_left hlt0]
    show _ = liveLocksValue (absValue n B)
      [({ block := blockRoot B e, slot := sl, fast := fa, expiry := ex } : AC.Lock)] s
    unfold liveLocksValue
    refine (filterMap_one _ ?_).symm
    rw [ite_eq_left ⟨inFrame_iff.2 (hfe hlt0), hex⟩, hva]
    rfl

/-- A new lock is one lock at most. -/
private theorem AddedLock.length {e : Nat} {lock : Nat → AC.Lock} {Ls : List AC.Lock}
    (h : AddedLock B' e lock Ls) : Ls.length ≤ 1 := by
  rcases h with ⟨-, rfl⟩ | ⟨-, a, -, rfl⟩
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

end

/-! ## What `.Lconfirmation` leaves -/

/-- The value of a concrete state with the locks of a lock table in place of its own. -/
private abbrev lockedValue (n : Nat) (B : List UInt8) (L : List AC.Lock) : AbsNodeValue n :=
  { absNodeValue n B with locks := L }

set_option maxHeartbeats 1600000 in
/-- **The value after `.Lconfirmation`**: for a concrete state `B` that satisfies the
representation invariant and whose current slot is the slot `σ` of the call, a slot after 0, with
the locks of the lock table in place of those of the concrete state. The concrete state the
subroutine leaves satisfies the representation invariant and has the quadwords of `B` but the last
place of `saved` and `latest_confirmed`, and what the subroutine leaves is the value of
`updateConfirmationValue` for the slot before, with at most two more locks in the lock table. -/
theorem confirmation_value (sp : AC.ACParams) {D : Nat} (hD : sp.Δ = (D : Int))
    (hn : sp.n ≤ validatorLimit) (hg : sp.genesisRoot < 2 ^ 64) {B T B' T' : List UInt8}
    (hI : InvNode sp.n B) (hB : B.length = 6310912) {L : List AC.Lock} {σ : BitVec 64}
    (hσ : σ.toNat = currentSlot B) (hσ0 : σ ≠ 0#64) (hb : 4 * (D * σ.toNat) + 2 * D < 2 ^ 64)
    (h : ConfirmationLeft D sp.n sp.committeeSize sp.k sp.c sp.genesisRoot B T L σ B' T') :
    InvNode sp.n B' ∧ B'.length = B.length ∧
      (∀ j, j ≠ 788792 → j ≠ 788793 → j ≠ 788859 → qwordAt B' j = qwordAt B j) ∧
      ∃ L', LockTable T' L' ∧ L'.length ≤ L.length + 2 ∧
        ({ absNodeValue sp.n B' with locks := L' } : AbsNodeValue sp.n) =
          updateConfirmationValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
            (σ.toNat - 1) := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hw := hI.sigma.parentsFirst
  have hsq : sigmaQwords = 786774 := rfl
  have hw8 : lockWindowLimit = 8 := rfl
  obtain ⟨u, hu⟩ : ∃ u, σ.toNat = u + 1 :=
    ⟨σ.toNat - 1, by
      have := Nat.pos_of_ne_zero fun e => hσ0 (BitVec.eq_of_toNat_eq e)
      omega⟩
  rw [show σ.toNat - 1 = u by omega]
  obtain ⟨-, -, uq, d, hd, hcase⟩ := h
  simp only [hu, Nat.add_sub_cancel] at hcase
  have hview : ViewOf sp.n B (u : Int) (confirmationView D sp.n B σ uq)
      (confirmationViewValue sp (lockedValue sp.n B L) u) :=
    confirmationView_viewOf sp hD L hw hc hσ hu hb uq
  generalize confirmationView D sp.n B σ uq = V at hd hcase hview
  have hscore : ∀ a, a < blockCount B → confirmationScoreAt B V a =
      confirmationScoreValue sp (lockedValue sp.n B L) u (blockRoot B a) :=
    fun a ha => hview.supporters (v := lockedValue sp.n B L) hc rfl ha
  have hvoters : countTo (FirstAt V) V.length =
      ((confirmationViewValue sp (lockedValue sp.n B L) u).1.map fun x => x.val).dedup.length :=
    hview.voters
  have hframed := hd.framed hw hc hview
  -- The result.
  have hconf : confirmationValue sp (lockedValue sp.n B L) u = rootOption B d := by
    show deepestValue (absValue sp.n B) (((absValue sp.n B).tree.map Prod.fst).filter fun r =>
      inFrame (absValue sp.n B) r &&
        decide (((confirmationViewValue sp (lockedValue sp.n B L) u).1.map
          fun x => x.val).dedup.length <
            2 * confirmationScoreValue sp (lockedValue sp.n B L) u r)) = _
    refine hframed.value hc fun r => ?_
    rw [List.mem_filter, tree_absValue]
    constructor
    · rintro ⟨hr, hp⟩
      obtain ⟨a, ha, rfl⟩ := mem_tree_root hr
      rw [Bool.and_eq_true, decide_eq_true_eq, inFrame_iff] at hp
      refine ⟨a, ha, ⟨hp.1, ?_⟩, rfl⟩
      show countTo (FirstAt V) V.length < 2 * confirmationScoreAt B V a
      rw [hvoters, hscore a ha]
      exact hp.2
    · rintro ⟨a, ha, ⟨h1, h2⟩, rfl⟩
      refine ⟨root_mem ha, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, inFrame_iff]
      have h2' : countTo (FirstAt V) V.length < 2 * confirmationScoreAt B V a := h2
      rw [hvoters, hscore a ha] at h2'
      exact ⟨h1, h2'⟩
  -- The value with the result saved.
  have hsaved : ∀ (X : List AC.Lock) (o : Option Nat), rootOption B d = o →
      lockedValue sp.n (savedBytes B d) X =
        ({ lockedValue sp.n B X with
          saved := (List.range lockWindowLimit).map fun i =>
            if i + 1 = lockWindowLimit then o
            else (absNodeValue sp.n B).saved[i]?.join } : AbsNodeValue sp.n) := by
    intro X o ho
    have e : (if d = 16 then none else some (blockRoot B d)) = o := by
      rw [← ho]
      unfold rootOption
      rcases IsDeepest.index hd with e | e
      · rw [ite_eq_left e, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left e]
    show ({ absNodeValue sp.n (savedBytes B d) with locks := X } : AbsNodeValue sp.n) = _
    rw [absNodeValue_saved hn hI hB d, e]
  have hq1 : ∀ j, j ≠ 788792 → j ≠ 788793 → qwordAt (savedBytes B d) j = qwordAt B j :=
    fun j h1 h2 => qwordAt_savedBytes hB d h1 h2
  have hl1 := length_savedBytes hB d
  have hI1 : InvNode sp.n (savedBytes B d) := InvNode_lastSaved hI fun j _ _ h1 h2 => hq1 j h1 h2
  rcases hcase with ⟨rfl, rfl, hT'⟩ |
    ⟨hlt, B₁, dl, rfl, hdl, hlat, df, ds, Lf, Ls, hdf, hds, hLf, hLs, hT'⟩
  · refine ⟨hI1, hl1, fun j h1 h2 _ => hq1 j h1 h2, L, hT', Nat.le_add_right _ _, ?_⟩
    have hnone : rootOption B 16 = none := ite_eq_right (by omega)
    rw [updateConfirmationValue_none (hconf.trans hnone)]
    exact hsaved L none hnone
  have hroot : rootOption B d = some (blockRoot B d) := ite_eq_left hlt
  have hfd : FrameAt B d := by
    rcases hframed with ⟨e16, -⟩ | ⟨-, hp, -⟩
    · omega
    · exact hp.1
  have hB1 : (savedBytes B d).length = 6310912 := hl1.trans hB
  have hs1 : ∀ j, j < sigmaQwords → qwordAt (savedBytes B d) j = qwordAt B j :=
    fun j hj => hq1 j (by omega) (by omega)
  have hV1 := fun X => hsaved X _ hroot
  generalize savedBytes B d = B₁ at hV1 hq1 hl1 hI1 hB1 hs1 hdl hlat hdf hds
  clear hsaved
  -- The concrete state the subroutine leaves.
  have hq' : ∀ j, j ≠ 788859 → qwordAt B' j = qwordAt B₁ j := by
    rcases hlat with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact fun _ _ => rfl
    · exact fun j hj => qwordAt_latestBytes hB1 d hj
  have hl' : B'.length = B₁.length := by
    rcases hlat with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact length_latestBytes hB1 d
  have hI' : InvNode sp.n B' := by
    rcases hlat with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hI1
    · exact InvNode_latest hI1 hB1 d
  have hs' : ∀ j, j < sigmaQwords → qwordAt B' j = qwordAt B j :=
    fun j hj => (hq' j (by omega)).trans (hs1 j hj)
  -- The deepest block of the live locks, and the veto.
  have hdl0 : IsDeepest sp.n B (LockSetAt sp.n B L (u + 1) False) dl :=
    (hdl.of_sigma hn hI.sigma hs1).congr fun a ha => by
      unfold LockSetAt OnLock
      rw [absValue_of_sigma hn hI.sigma hs1, blockRoot_of_sigma hs1 (show a < 16 by omega)]
  have hdli := IsDeepest.index hdl0
  have hunv : ∀ a, a < blockCount B → (UnvetoedAt B₁ dl a ↔
      FrameAt B a ∧ conflictsValue (absValue sp.n B) L (u + 1) (blockRoot B a) = false) :=
    fun a ha => by
      unfold UnvetoedAt
      rw [frameAt_of_sigma hc hs1 (show a < 16 by omega), ← unvetoed_iff hc hw hdl0]
      refine and_congr_right fun _ => ?_
      rcases hdli with e | e
      · exact ⟨fun _ => .inl e, fun _ => .inl e⟩
      · rw [ancOf_of_sigma hc hs1 (show a < 16 by omega) (show dl < 16 by omega),
          ancOf_of_sigma hc hs1 (show dl < 16 by omega) (show a < 16 by omega)]
  have hgen : ∀ a, a < blockCount B → (a ≠ indexOf B₁ (BitVec.ofNat 64 sp.genesisRoot) ↔
      blockRoot B a ≠ sp.genesisRoot) := fun a ha => by
    rw [indexOf_of_sigma hc hs1]
    constructor
    · intro hne e
      apply hne
      have e' : qwordAt B (blockAt a) = BitVec.ofNat 64 sp.genesisRoot :=
        BitVec.eq_of_toNat_eq (by rw [toNat_small hg]; exact e)
      rw [← e']
      exact (indexOf_blockRoot hw ha).symm
    · intro hne e
      apply hne
      rcases indexTo_spec B (BitVec.ofNat 64 sp.genesisRoot) (blockCount B) with
        ⟨h16, -⟩ | ⟨-, hr⟩
      · have : indexOf B (BitVec.ofNat 64 sp.genesisRoot) = 16 := h16
        omega
      · have hr' : qwordAt B (blockAt (indexOf B (BitVec.ofNat 64 sp.genesisRoot))) =
            BitVec.ofNat 64 sp.genesisRoot := hr
        rw [← e] at hr'
        show (qwordAt B (blockAt a)).toNat = _
        rw [hr', toNat_small hg]
  have hpath : ∀ a, a < blockCount B → (OnPath sp.genesisRoot B₁ dl d a ↔
      (inFrame (absValue sp.n B) (blockRoot B a) && decide (blockRoot B a ≠ sp.genesisRoot) &&
        anc (tree B) (blockRoot B a) (blockRoot B d) &&
        !conflictsValue (absValue sp.n B) L (u + 1) (blockRoot B a)) = true) := fun a ha => by
    unfold OnPath
    rw [hunv a ha, hgen a ha, ancOf_of_sigma hc hs1 (show a < 16 by omega) (show d < 16 by omega),
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, inFrame_iff,
      Bool.not_eq_true']
    exact ⟨fun ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ => ⟨⟨⟨a1, a4⟩, a3⟩, a2⟩,
      fun ⟨⟨⟨a1, a4⟩, a3⟩, a2⟩ => ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩⟩
  have hmemP : ∀ r, r ∈ ((absValue sp.n B).tree.map Prod.fst).filter (fun r =>
      inFrame (absValue sp.n B) r && decide (r ≠ sp.genesisRoot) &&
        anc (absValue sp.n B).tree r (blockRoot B d) &&
        !conflictsValue (absValue sp.n B) L (u + 1) r) ↔
      ∃ a, a < blockCount B ∧ OnPath sp.genesisRoot B₁ dl d a ∧ blockRoot B a = r := fun r => by
    rw [List.mem_filter, tree_absValue]
    constructor
    · rintro ⟨hr, hp⟩
      obtain ⟨a, ha, rfl⟩ := mem_tree_root hr
      exact ⟨a, ha, (hpath a ha).2 hp, rfl⟩
    · rintro ⟨a, ha, hp, rfl⟩
      exact ⟨root_mem ha, (hpath a ha).1 hp⟩
  have hpf : ∀ a, a < blockCount B → OnPath sp.genesisRoot B₁ dl d a → FrameAt B a :=
    fun a ha hp => ((hunv a ha).1 hp.1.1).1
  -- The block of the fast lock.
  have hdf0 := hdf.of_sigma hn hI.sigma hs'
  have hfast : deepestValue (absValue sp.n B)
      ((((absValue sp.n B).tree.map Prod.fst).filter fun r =>
        inFrame (absValue sp.n B) r && decide (r ≠ sp.genesisRoot) &&
          anc (absValue sp.n B).tree r (blockRoot B d) &&
          !conflictsValue (absValue sp.n B) L (u + 1) r).filter fun r =>
        decide (sp.committeeSize ≤ 2 * confirmationScoreValue sp (lockedValue sp.n B L) u r)) =
      rootOption B df := by
    refine hdf0.value hc fun r => ?_
    rw [List.mem_filter, hmemP, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, ha, hp, rfl⟩, hh⟩
      refine ⟨a, ha, ⟨?_, hp⟩, rfl⟩
      show sp.committeeSize ≤ 2 * confirmationScoreAt B V a
      rw [hscore a ha]
      exact hh
    · rintro ⟨a, ha, ⟨hh, hp⟩, rfl⟩
      have hh' : sp.committeeSize ≤ 2 * confirmationScoreAt B V a := hh
      rw [hscore a ha] at hh'
      exact ⟨⟨a, ha, hp, rfl⟩, hh'⟩
  -- The block of the lock that is not fast.
  have hq7 : ∀ j, j ≠ 788792 → j ≠ 788793 → j ≠ 788859 → qwordAt B' j = qwordAt B j :=
    fun j h1 h2 h3 => (hq' j h3).trans (hq1 j h1 h2)
  have hsl : ∀ a, a < blockCount B → FrameAt B a →
      ((∀ i, 8 - sp.k ≤ i → i < 7 → SavedAnc B' i a) ↔
        slowValue sp (lockedValue sp.n B L) (blockRoot B a) = true) := by
    intro a ha hfa
    have hsv : ∀ i, i < 8 → (lockedValue sp.n B L).saved[i]?.join =
        optionAt B (788778 + 2 * i) := fun i hi => by
      show (savedRoots B)[i]?.join = _
      unfold savedRoots
      rw [List.getElem?_map, List.getElem?_range (show i < lockWindowLimit from hi)]
      rfl
    have hSA : ∀ i, i < 7 → (SavedAnc B' i a ↔ qwordAt B (788778 + 2 * i) ≠ 0#64 ∧
        anc (tree B) (blockRoot B a) (qwordAt B (788778 + 2 * i + 1)).toNat = true) :=
      fun i hi => by
        unfold SavedAnc
        rw [show 788779 + 2 * i = 788778 + 2 * i + 1 by omega,
          hq7 (788778 + 2 * i) (by omega) (by omega) (by omega),
          hq7 (788778 + 2 * i + 1) (by omega) (by omega) (by omega), indexOf_of_sigma hc hs',
          blockCount_of_sigma hs', anc_index_right hc]
        refine and_congr_right fun _ => and_congr_right fun hlt' => ?_
        exact ancOf_of_sigma hc hs' (show a < 16 by omega) (by omega)
    unfold slowValue
    rw [List.all_eq_true]
    constructor
    · intro hall i hi
      have hi8 : i < 8 := List.mem_range.1 hi
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      by_cases h1 : i + sp.k < lockWindowLimit
      · exact .inl (.inl h1)
      · by_cases h2 : lockWindowLimit ≤ i + 1
        · exact .inl (.inr h2)
        · refine .inr ?_
          have hsa := (hSA i (by omega)).1 (hall i (by omega) (by omega))
          rw [hsv i hi8]
          unfold optionAt
          rw [ite_eq_right hsa.1]
          show (inFrame (absValue sp.n B) _ && anc (absValue sp.n B).tree _ _) = true
          rw [Bool.and_eq_true, tree_absValue]
          refine ⟨?_, hsa.2⟩
          unfold inFrame
          rw [tree_absValue]
          exact anc_trans _ hw hfa hsa.2
    · intro hall i h1 h2
      have hthis := hall i (List.mem_range.2 (by omega))
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hthis
      have h3 := hthis.resolve_left fun h => by omega
      rw [hsv i (by omega)] at h3
      unfold optionAt at h3
      refine (hSA i h2).2 ?_
      by_cases h0 : qwordAt B (788778 + 2 * i) = 0#64
      · rw [ite_eq_left h0] at h3
        exact absurd h3 Bool.false_ne_true
      · rw [ite_eq_right h0] at h3
        have h3' : (inFrame (absValue sp.n B) (qwordAt B (788778 + 2 * i + 1)).toNat &&
            anc (absValue sp.n B).tree (blockRoot B a) (qwordAt B (788778 + 2 * i + 1)).toNat) =
              true := h3
        rw [Bool.and_eq_true, tree_absValue] at h3'
        exact ⟨h0, h3'.2⟩
  have hds0 := hds.of_sigma hn hI.sigma hs'
  have hslow : deepestValue (absValue sp.n B)
      ((((absValue sp.n B).tree.map Prod.fst).filter fun r =>
        inFrame (absValue sp.n B) r && decide (r ≠ sp.genesisRoot) &&
          anc (absValue sp.n B).tree r (blockRoot B d) &&
          !conflictsValue (absValue sp.n B) L (u + 1) r).filter
        (slowValue sp (lockedValue sp.n B L))) = rootOption B ds := by
    refine hds0.value hc fun r => ?_
    rw [List.mem_filter, hmemP]
    constructor
    · rintro ⟨⟨a, ha, hp, rfl⟩, hh⟩
      exact ⟨a, ha, ⟨hp, (hsl a ha (hpf a ha hp)).2 hh⟩, rfl⟩
    · rintro ⟨a, ha, ⟨hp, hh⟩, rfl⟩
      exact ⟨⟨a, ha, hp, rfl⟩, (hsl a ha (hpf a ha hp)).1 hh⟩
  -- The locks.
  have hk2 := sp.two_le_k
  have hc2 := sp.two_le_c
  have hlive' : liveLocksValue (absValue sp.n B') L (u + 1) =
      liveLocksValue (absValue sp.n B) L (u + 1) := by
    rw [absValue_of_sigma hn hI.sigma hs']
  have hexp : tableExpiry sp.k sp.c (liveLocksValue (absValue sp.n B) L (u + 1)) u =
      fastExpiryAtValue sp (absValue sp.n B) L (u + 1) u :=
    tableExpiry_eq fun l hl => by
      have := liveLocks_expiry hl
      omega
  have hge : u + 1 ≤ tableExpiry sp.k sp.c (liveLocksValue (absValue sp.n B) L (u + 1)) u := by
    have h0 := le_tableExpiry 0 0 (liveLocksValue (absValue sp.n B) L (u + 1)) u
    unfold tableExpiry at h0 ⊢
    omega
  rw [hlive', hexp] at hLf
  have hLf' := addedLock_live hn hI.sigma hs' (s := u + 1) (fun hlt' => by
    rcases hdf0 with ⟨e16, -⟩ | ⟨-, hp, -⟩
    · omega
    · exact hpf df hlt' hp.2) (hge.trans (Nat.le_of_eq hexp)) hLf
  have hLs' := addedLock_live hn hI.sigma hs' (s := u + 1) (fun hlt' => by
    rcases hds0 with ⟨e16, -⟩ | ⟨-, hp, -⟩
    · omega
    · exact hpf ds hlt' hp.1) (by omega) hLs
  have hlocks : liveLocksValue (absValue sp.n B') L (u + 1) ++ Lf ++ Ls =
      liveLocksValue (absValue sp.n B) (L ++
        (((rootOption B df).map fun b =>
          ({ block := b, slot := u, fast := true
             expiry := fastExpiryAtValue sp (absValue sp.n B) L (u + 1) u } : AC.Lock)).toList ++
          ((rootOption B ds).map fun b =>
            ({ block := b, slot := u, fast := false, expiry := u + sp.k } : AC.Lock)).toList))
        (u + 1) := by
    rw [hlive', hLf', hLs']
    unfold liveLocksValue
    rw [List.filterMap_append, List.filterMap_append, List.append_assoc]
  have hlen : (liveLocksValue (absValue sp.n B') L (u + 1) ++ Lf ++ Ls).length ≤
      L.length + 2 := by
    rw [List.length_append, List.length_append]
    have h1 := List.length_filterMap_le (fun l : AC.Lock =>
      if inFrame (absValue sp.n B') l.block = true ∧ u + 1 ≤ l.expiry then
        (viableAncestorValue (absValue sp.n B') l.block).map fun x => { l with block := x }
      else none) L
    have h1' : (liveLocksValue (absValue sp.n B') L (u + 1)).length ≤ L.length := h1
    have h2 := hLf.length
    have h3 := hLs.length
    omega
  -- The value.
  obtain ⟨V1, hV1e⟩ : ∃ V1 : AbsNodeValue sp.n, V1 =
      ({ lockedValue sp.n B L with
        saved := (List.range lockWindowLimit).map fun i =>
          if i + 1 = lockWindowLimit then some (blockRoot B d)
          else (absNodeValue sp.n B).saved[i]?.join } : AbsNodeValue sp.n) := ⟨_, rfl⟩
  have hV1' : ∀ X, lockedValue sp.n B₁ X = ({ V1 with locks := X } : AbsNodeValue sp.n) :=
    fun X => by rw [hV1e]; exact hV1 X
  obtain ⟨W, hW, hval⟩ : ∃ W : AbsNodeValue sp.n,
      W = (if conflictsValue (absValue sp.n B) L (u + 1) (blockRoot B d) = true then V1
        else updateLatestValue V1 (blockRoot B d)) ∧
      ∀ X, lockedValue sp.n B' X = ({ W with locks := X } : AbsNodeValue sp.n) := by
    refine ⟨_, rfl, fun X => ?_⟩
    rcases hlat with ⟨hnu, rfl⟩ | ⟨hun, rfl⟩
    · have hcf : conflictsValue (absValue sp.n B) L (u + 1) (blockRoot B d) = true := by
        cases hcv : conflictsValue (absValue sp.n B) L (u + 1) (blockRoot B d) with
        | true => rfl
        | false => exact absurd ((hunv d hlt).2 ⟨hfd, hcv⟩) hnu
      rw [ite_eq_left hcf]
      exact hV1' X
    · have hcf : ¬ conflictsValue (absValue sp.n B) L (u + 1) (blockRoot B d) = true := by
        rw [((hunv d hlt).1 hun).2]
        exact Bool.false_ne_true
      rw [ite_eq_right hcf]
      have e1 : absNodeValue sp.n (latestBytes B₁ d) =
          updateLatestValue (absNodeValue sp.n B₁) (blockRoot B d) := by
        rw [absNodeValue_latest hn hI1 hB1 ((frameAt_of_sigma hc hs1 (show d < 16 by omega)).2 hfd),
          blockRoot_of_sigma hs1 (show d < 16 by omega)]
      exact (congrArg (fun w : AbsNodeValue sp.n => ({ w with locks := X } : AbsNodeValue sp.n))
        e1).trans ((updateLatest_locks (absNodeValue sp.n B₁) X _).trans
          ((congrArg (fun w => updateLatestValue w (blockRoot B d)) (hV1' X)).trans
            (updateLatest_locks V1 X _).symm))
  refine ⟨hI', hl'.trans hl1, hq7, _, hT', hlen, ?_⟩
  rw [updateConfirmationValue_some (hconf.trans hroot) hfast hslow]
  refine (hval _).trans ((congrArg (fun X => ({ W with locks := X } : AbsNodeValue sp.n))
    hlocks).trans ?_)
  rw [hW, hV1e]
  rfl

end GoldilocksAsm
