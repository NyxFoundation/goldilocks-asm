module

public import GoldilocksAsm.Common.Ac.Subroutines.TryVote
public import GoldilocksAsm.Common.Ac.Subroutines.ViewDeclaredSpec
import GoldilocksAsm.OnBlock.ExecutableSpec
import GoldilocksAsm.Common.Ac.BasicSpec

/-! # What `.LtryVote` leaves and the voting transition of the abstract values

`.LtryVote` reads the view, the locks and the head as quadwords and indices, and leaves what
`TryVoteLeft` says (`Common/Ac/Subroutines/TryVote.lean`). The functions on abstract values state
the voting transition by roots and by lists of votes (`tryVoteValue`, `Common/Ac/Vote.lean`). This
file proves that the two agree (`tryVote_value`): with the locks of the lock table in place of
those of the concrete state, the concrete state the subroutine leaves has the value of
`tryVoteValue`, the value of `rax` says whether a vote is emitted, and the subroutine gives 0
exactly when the own vote does not fit in the pool of the slot. Nothing here depends on the
machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The times of the slot -/

section
variable (sp : AC.ACParams) {D : Nat}

private theorem delta_pos (hD : sp.Δ = (D : Int)) : 0 < D := by
  have : (0 : Int) < sp.Δ := sp.toParams.hΔ
  rw [hD] at this
  exact Int.ofNat_lt.1 this

/-- The time `4Δ·s + Δ` of the abstract values, as a natural number. -/
private theorem vote_time (hD : sp.Δ = (D : Int)) (s : Nat) :
    4 * sp.Δ * (s : Int) + sp.Δ = ((4 * (D * s) + D : Nat) : Int) := by
  rw [hD]
  push_cast
  rw [Int.mul_assoc]

/-- A time is before the vote freeze of a slot after 0 when it is before `4Δ·s − Δ`. -/
private theorem freeze_lt (hD : sp.Δ = (D : Int)) {s : Nat} (hs : 0 < s) (x : Nat) :
    AC.ETime.of ((x : Nat) : Int) < freezeValue sp s ↔ x < 4 * (D * s) - D := by
  have e2 : (AC.ETime.of ((x : Nat) : Int) <
      AC.ETime.of (4 * sp.Δ * ((s : Int) - 1) + 3 * sp.Δ)) ↔
      ((x : Nat) : Int) < 4 * sp.Δ * ((s : Int) - 1) + 3 * sp.Δ := by
    unfold AC.ETime.of
    rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe]
  have e3 : 4 * sp.Δ * ((s : Int) - 1) + 3 * sp.Δ = 4 * (((D * s : Nat) : Int)) - (D : Int) := by
    rw [hD]
    show (4 * (D : Int) * ((s : Int) - 1) + 3 * (D : Int) : Int) = _
    rw [Int.mul_assoc, Int.mul_sub, Int.mul_one, Int.natCast_mul]
    omega
  show AC.ETime.of _ < AC.ETime.of _ ↔ _
  rw [e2, e3]
  have hle : D ≤ D * s := Nat.le_mul_of_pos_right _ hs
  constructor <;> intro h <;> omega

/-- The quadword of the vote freeze of a slot after 0. -/
private theorem voteFreeze_toNat {σ : BitVec 64} (hs : 0 < σ.toNat)
    (hb : 4 * (D * σ.toNat) + 2 * D < 2 ^ 64) :
    (voteFreeze D σ).toNat = 4 * (D * σ.toNat) - D := by
  have hle : D ≤ D * σ.toNat := Nat.le_mul_of_pos_right _ hs
  unfold voteFreeze
  rw [BitVec.toNat_sub, toNat_small (by omega), toNat_small (by omega)]
  generalize D * σ.toNat = X at hle hb
  omega

end

/-! ## The parts of the voting transition -/

section
variable {n : Nat} {B : List UInt8}

/-- The root of a block of the concrete state is a root of the tree. -/
private theorem root_mem {i : Nat} (hi : i < blockCount B) :
    blockRoot B i ∈ (tree B).map Prod.fst := by
  refine List.mem_map.2 ⟨(blockRoot B i, blockParent B i), ?_, rfl⟩
  rw [tree, List.mem_reverse]
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- **The anchor is in the tree of the frame**, when a block has the root of `F`. -/
theorem anchor_frame (hw : ParentsFirst (tree B))
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B) (L : List AC.Lock) (s : Nat) :
    anc (tree B) (rootF B) (anchorValue (absValue n B) L s) = true := by
  have hFF : anc (tree B) (rootF B) (rootF B) = true := by
    obtain ⟨i, hi, e⟩ := hF
    rw [← e]
    exact anc_refl _ (root_mem hi)
  unfold anchorValue
  cases hd : deepestValue (absValue n B)
      ((liveLocksValue (absValue n B) L s).map fun l => l.block) with
  | none => exact hFF
  | some r =>
    show anc (tree B) (rootF B) r = true
    have hr : r ∈ (liveLocksValue (absValue n B) L s).map fun l => l.block := by
      unfold deepestValue at hd
      exact List.mem_of_find?_eq_some hd
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hr
    unfold liveLocksValue at hl'
    obtain ⟨l, -, h⟩ := List.mem_filterMap.1 hl'
    by_cases hc : inFrame (absValue n B) l.block = true ∧ s ≤ l.expiry
    · rw [ite_eq_left hc] at h
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      unfold viableAncestorValue at hx
      rw [tree_absValue] at hx
      have hin : anc (tree B) (rootF B) l.block = true := by
        have := hc.1
        unfold inFrame at this
        rw [tree_absValue] at this
        exact this
      refine (firstAncestor_some _ _ hw _ _ hx).2.2 (rootF B) hin ?_
      show (anc (absValue n B).tree (rootF B) (absValue n B).F ||
        inViableTree (absValue n B) (rootF B)) = true
      rw [tree_absValue, Bool.or_eq_true]
      exact .inl hFF
    · rw [ite_eq_right hc] at h
      exact nomatch h

/-- The walk through the viable tree of the vote domain stays in the tree of the frame. -/
private theorem walkTo_frame {Δ s : Nat} {V : List ViewVote} {c σ : BitVec 64}
    (hw : ParentsFirst (tree B)) (hc : blockCount B ≤ 16)
    (hcv : BlockSet B c (VoteDomainAt B Δ s)) :
    ∀ fuel x, x < blockCount B → FrameAt B x → FrameAt B (walkTo B V c σ fuel x)
  | 0, _, _, hf => hf
  | fuel + 1, x, hx, hf => by
    rcases bestTo_spec hw (ChildAt B V c σ x) V (blockCount B) (Nat.le_refl _) hc with
      ⟨h1, -⟩ | ⟨h1, h2, -⟩
    · rw [walkTo_stop h1]; exact hf
    · have hlt : childOf B V c σ x < blockCount B := h1
      have hch : ChildAt B V c σ x (childOf B V c σ x) := h2
      rw [walkTo_go (by omega)]
      exact walkTo_frame hw hc hcv fuel _ hlt ((hcv _ (by omega)).1 hch.1).2.1.1

/-- The number of the votes of a pool whose votes all have a `val` below `n`. -/
theorem length_poolVotes {k : Nat}
    (hvals : ∀ i, i < (qwordAt B (poolAt k)).toNat →
      (qwordAt B (poolAt k + 1 + voteQwords * i)).toNat < n) (s : Nat) :
    (poolVotes n B k s).length = (qwordAt B (poolAt k)).toNat := by
  unfold poolVotes
  generalize (qwordAt B (poolAt k)).toNat = N at hvals
  induction N with
  | zero => rfl
  | succ N ih =>
    have hN := hvals N (Nat.lt_succ_self N)
    rw [List.range_succ, List.filterMap_append, List.length_append,
      ih fun i hi => hvals i (by omega), List.filterMap_cons, dite_eq_left hN]
    rfl

/-- The optimistic confirmation does not write the pool of the slot `m`. -/
theorem optimistic_pool (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :
    (optimisticValue sp v t s).pool = v.pool := by
  have hu : ∀ (w : AbsNodeValue sp.n) (c : Nat), (updateLatestValue w c).pool = w.pool :=
    fun w c => by
      unfold updateLatestValue
      split <;> rfl
  unfold optimisticValue
  split
  · rfl
  · exact hu _ _

/-- **The value with `voted_slot` the slot `σ`.** -/
theorem absNodeValue_voted (hn : n ≤ validatorLimit) (hI : InvNode n B)
    (hB : B.length = 6310912) (σ : BitVec 64) :
    absNodeValue n (votedBytes B σ) =
      { absNodeValue n B with votedSlot := some σ.toNat } := by
  have h1 : qwordAt (votedBytes B σ) 788860 = 1#64 := by
    unfold votedBytes
    rw [qwordAt_setQword_ne _ (by rw [length_setQword _ (by omega)]; omega) (by decide),
      qwordAt_setQword_self _ (by omega)]
  have h2 : qwordAt (votedBytes B σ) 788861 = σ := by
    unfold votedBytes
    rw [qwordAt_setQword_self _ (by rw [length_setQword _ (by omega)]; omega)]
  have e : optionAt (votedBytes B σ) votedSlotAt = some σ.toNat := by
    show (if qwordAt (votedBytes B σ) 788860 = 0#64 then none
      else some (qwordAt (votedBytes B σ) 788861).toNat) = _
    rw [h1, h2]
    rfl
  rw [absNodeValue_votedSlot hn hI fun j j1 j2 => qwordAt_votedBytes hB σ j1 j2, e]

/-- **The representation invariant with `voted_slot` the slot `σ`.** -/
theorem InvNode_voted (hI : InvNode n B) (hB : B.length = 6310912) (σ : BitVec 64) :
    InvNode n (votedBytes B σ) :=
  InvNode_tail hI fun j _ hj => qwordAt_votedBytes hB σ (by omega) (by omega)

/-- **The admission of the own vote**: for a concrete state whose current slot is the slot `σ` of
the vote, with the locks `K` in place of its own, what `.LadmitVote` leaves has the value of
`admitOwnValue`; it gives 0 exactly when the vote should enter the pool of the slot and the pool
is full, and then the pool of `admitOwnValue` is above the capacity. -/
theorem admitOwn_value (hn : n ≤ validatorLimit) {C C₁ : List UInt8} (hI : InvNode n C)
    (hC : C.length = 6310912) (K : List AC.Lock) {v r τ σ a : BitVec 64}
    (hσ : σ.toNat = currentSlot C) (hv : v.toNat < n) (h : Admits C C₁ v r τ σ a) :
    (a = 0#64 ∧ C₁ = C ∧
      voteCapacity < (admitOwnValue ({ absNodeValue n C with locks := K } : AbsNodeValue n)
        ⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ τ.toNat).pool.length) ∨
    (a = 1#64 ∧ InvNode n C₁ ∧
      ({ absNodeValue n C₁ with locks := K } : AbsNodeValue n) =
        admitOwnValue ({ absNodeValue n C with locks := K } : AbsNodeValue n)
          ⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ τ.toNat) := by
  have hvals := (hI.pools 1 (by decide)).2
  have hpool : (absNodeValue n C).pool = poolVotes n C 1 σ.toNat :=
    congrArg (poolVotes n C 1) hσ.symm
  have hcnt : PoolCounted C (poolAt 1) v r ↔
      ((⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ : AC.Vote n) ∈ (absNodeValue n C).pool.map Prod.fst ∨
        2 ≤ (((absNodeValue n C).pool.map Prod.fst).filter fun y =>
          decide (y.val = (⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ : AC.Vote n).val)).dedup.length) := by
    rw [hpool]
    exact poolCounted_iff hvals ⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ rfl rfl
  have hap : admitPool C σ = some (poolAt 1) := by
    rw [admitPool_eq, ite_eq_left hσ]
  rcases h with ⟨hnone, -, -⟩ | ⟨a', ha', hcase⟩
  · rw [hap] at hnone
    exact nomatch hnone
  · obtain rfl : poolAt 1 = a' := Option.some.inj (hap.symm.trans ha')
    rcases hcase with ⟨hc, hC1, rfl⟩ | ⟨hnc, hfull, hC1, rfl⟩ | ⟨hnc, hroom, rfl, rfl⟩
    · rw [hC1]
      exact .inr ⟨rfl, hI, (ite_eq_left (hcnt.1 hc)).symm⟩
    · refine .inl ⟨rfl, hC1, ?_⟩
      have e : admitOwnValue ({ absNodeValue n C with locks := K } : AbsNodeValue n)
          ⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ τ.toNat =
          { ({ absNodeValue n C with locks := K } : AbsNodeValue n) with
            pool := (absNodeValue n C).pool ++
              [(⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩, ((τ.toNat : Nat) : Int))] } :=
        ite_eq_right fun hh => hnc (hcnt.2 hh)
      rw [e]
      show 16 < ((absNodeValue n C).pool ++ [_]).length
      rw [List.length_append, hpool, length_poolVotes hvals]
      have : (qwordAt C (poolAt 1)).toNat = (qwordAt C 788729).toNat := rfl
      show 16 < (qwordAt C (poolAt 1)).toNat + 1
      omega
    · refine .inr ⟨rfl, InvNode_admitted hI hC (by decide) hroom hv, ?_⟩
      have e : admitOwnValue ({ absNodeValue n C with locks := K } : AbsNodeValue n)
          ⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩ τ.toNat =
          { ({ absNodeValue n C with locks := K } : AbsNodeValue n) with
            pool := (absNodeValue n C).pool ++
              [(⟨⟨v.toNat, hv⟩, σ.toNat, r.toNat⟩, ((τ.toNat : Nat) : Int))] } :=
        ite_eq_right fun hh => hnc (hcnt.2 hh)
      rw [e, absNodeValue_admitted hn hI hC (k := 1) (by decide) hroom hv,
        ite_eq_right (by decide), ← hσ]

end

/-! ## The merged view and the locks of `.LtryVote` -/

section
variable (sp : AC.ACParams) {D : Nat} {B : List UInt8} {σ : BitVec 64}

/-- **The view of the pool at the vote freeze**: the votes `.LtryVote` has `.LpoolView` take stand
for the view of the pool of the slot before at the vote freeze. -/
private theorem freezeView (hD : sp.Δ = (D : Int)) (hw : ParentsFirst (tree B))
    (hc : blockCount B ≤ 16) (hσ : σ.toNat = currentSlot B)
    (hb : 4 * (D * σ.toNat) + 2 * D < 2 ^ 64) :
    ViewOf sp.n B ((currentSlot B : Int) - 1)
      (poolViewValue sp.n B σ (voteFreeze D σ) (voteFreeze D σ) 0#64)
      (voteViewValue (absNodeValue sp.n B)
        (if currentSlot B = 0 then [] else (absNodeValue sp.n B).poolBefore)
        (freezeValue sp (currentSlot B))) := by
  by_cases hs : currentSlot B = 0
  · have hσ0 : σ = 0#64 := BitVec.eq_of_toNat_eq (by rw [hσ, hs]; rfl)
    have hV : poolViewValue sp.n B σ (voteFreeze D σ) (voteFreeze D σ) 0#64 = [] := by
      unfold poolViewValue; rw [ite_eq_left hσ0]
    rw [hV, ite_eq_left hs]
    exact ⟨fun i i' hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
      .inl rfl,
      fun x => ⟨fun h => (List.not_mem_nil h).elim,
        fun ⟨_, i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩,
      fun x => ⟨fun h => (List.not_mem_nil h).elim,
        fun ⟨_, i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩,
      fun x h => (List.not_mem_nil h).elim⟩
  · have hpos : 0 < σ.toNat := by omega
    have h1 : ∀ t : BitVec 64, ((0#64 : BitVec 64) &&& 1#64 ≠ 0#64 ∨
        t.toNat < (voteFreeze D σ).toNat) ↔
        AC.ETime.of (t.toNat : Int) < freezeValue sp (currentSlot B) := fun t => by
      rw [← hσ, freeze_lt sp hD hpos, voteFreeze_toNat hpos hb]
      exact ⟨fun h => h.resolve_left (by decide), .inr⟩
    have h2 : ∀ t : BitVec 64, ((0#64 : BitVec 64) &&& 2#64 ≠ 0#64 ∨
        t.toNat < (voteFreeze D σ).toNat) ↔
        AC.ETime.of (t.toNat : Int) < freezeValue sp (currentSlot B) := fun t => by
      rw [← hσ, freeze_lt sp hD hpos, voteFreeze_toNat hpos hb]
      exact ⟨fun h => h.resolve_left (by decide), .inr⟩
    refine poolView_viewOf hw hc hσ h1 h2 ?_
    unfold freezeValue AC.ETime.of
    exact WithBot.bot_lt_coe _

end

/-! ## What `.LtryVote` leaves -/

/-- **The value after `.LtryVote`**: for a concrete state `B` that satisfies the representation
invariant, has a block with the root of `F`, and whose current slot is the slot `σ` of the call,
with the locks of the lock table in place of those of the concrete state. The concrete state the
subroutine leaves satisfies the representation invariant and has the quadwords of `B` before the
pools. When `rax` is 0, the pool of the slot after `tryVoteValue` is above its capacity. Else what
the subroutine leaves is the value of `tryVoteValue`, with at most one more lock in the lock table;
`rax` is 2 when a vote is emitted, with the root of its head in `rdx`, and 1 when none is. -/
theorem tryVote_value (sp : AC.ACParams) {D : Nat} (hD : sp.Δ = (D : Int))
    (hn : sp.n ≤ validatorLimit) {B T B' T' : List UInt8} (hI : InvNode sp.n B)
    (hB : B.length = 6310912) (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    {L : List AC.Lock} {σ τ v pm x hd : BitVec 64} (hσ : σ.toNat = currentSlot B)
    (hb : 4 * (D * σ.toNat) + 2 * D < 2 ^ 64) (hv : v.toNat < sp.n)
    (h : TryVoteLeft D sp.n sp.committeeSize sp.k sp.c sp.optimistic B T L σ τ v pm B' T' x hd) :
    InvNode sp.n B' ∧ B'.length = B.length ∧ (∀ j, j < 788680 → qwordAt B' j = qwordAt B j) ∧
      ∃ L', LockTable T' L' ∧ L'.length ≤ L.length + 1 ∧
        ((x = 0#64 ∧ voteCapacity <
            (tryVoteValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
              ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat σ.toNat).1.pool.length) ∨
          ∃ e, tryVoteValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
              ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat σ.toNat =
                (({ absNodeValue sp.n B' with locks := L' } : AbsNodeValue sp.n), e) ∧
            ((x = 1#64 ∧ e = none) ∨
              (x = 2#64 ∧ e = some ⟨⟨v.toNat, hv⟩, σ.toNat, hd.toNat⟩))) := by
  have hw := hI.sigma.parentsFirst
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  obtain ⟨-, -, hcase⟩ := h
  -- When the node is due to vote.
  have hdue : (joinedValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        σ.toNat = false ∨
      ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n).votedSlot = some σ.toNat ∨
      4 * sp.Δ * (σ.toNat : Int) + sp.Δ < (τ.toNat : Int)) ↔ ¬ VoteDue D B σ τ := by
    have ej : joinedValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        σ.toNat = joinedValue sp (absNodeValue sp.n B) σ.toNat := rfl
    have hj : joinedValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        σ.toNat = false ↔ ¬ JoinedAt D B σ.toNat := by
      rw [ej, ← joined_value sp hD]
      exact Bool.eq_false_iff
    have hvs : ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n).votedSlot =
        some σ.toNat ↔ (qwordAt B 788860 ≠ 0#64 ∧ qwordAt B 788861 = σ) := by
      show (if qwordAt B 788860 = 0#64 then none else some (qwordAt B 788861).toNat) = _ ↔ _
      by_cases h0 : qwordAt B 788860 = 0#64
      · rw [ite_eq_left h0]
        exact ⟨fun h => (nomatch h), fun h => absurd h0 h.1⟩
      · rw [ite_eq_right h0]
        exact ⟨fun h => ⟨h0, BitVec.eq_of_toNat_eq (Option.some.inj h)⟩, fun h => by rw [h.2]⟩
    have ht : 4 * sp.Δ * (σ.toNat : Int) + sp.Δ < (τ.toNat : Int) ↔
        4 * (D * σ.toNat) + D < τ.toNat := by
      rw [vote_time sp hD]
      exact Int.ofNat_lt
    rw [hj, hvs, ht]
    unfold VoteDue
    constructor
    · rintro (h | h | h) ⟨a, b, c⟩
      · exact h a
      · exact b h
      · omega
    · intro h
      by_cases a : JoinedAt D B σ.toNat
      · by_cases b : qwordAt B 788860 ≠ 0#64 ∧ qwordAt B 788861 = σ
        · exact .inr (.inl b)
        · exact .inr (.inr (Nat.lt_of_not_le fun c => h ⟨a, b, c⟩))
      · exact .inl a
  rcases hcase with ⟨hnd, rfl, hL', rfl⟩ | ⟨hdu, d, y, h, hanc, hy, rfl, hcase⟩
  · exact ⟨hI, rfl, fun _ _ => rfl, L, hL', Nat.le_succ _,
      .inr ⟨none, ite_eq_left (hdue.2 hnd), .inl ⟨rfl, rfl⟩⟩⟩
  -- The merged view.
  have hview : ViewOf sp.n B ((σ.toNat : Int) - 1) (tryVoteView D sp.n B σ)
      (mergedViewValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        σ.toNat) := by
    have := declaredView_viewOf sp hI hσ (freezeView sp hD hw hc hσ hb)
    rw [← hσ] at this
    exact this
  -- The unlocking.
  have hlocks : tryVoteLocks D sp.n sp.committeeSize B L σ =
      (if 0 < σ.toNat then
        unlockValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
          ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n).locks σ.toNat
          ((σ.toNat : Int) - 1)
          (mergedViewValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
            σ.toNat)
      else ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n).locks) := by
    by_cases h0 : σ = 0#64
    · exact (ite_eq_left h0).trans (ite_eq_right (by rw [h0]; decide)).symm
    · have hpos : 0 < σ.toNat :=
        Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq e)
      exact (ite_eq_right h0).trans
        ((hview.unlocked hw hc (c := 73#64) (by decide) rfl L).trans (ite_eq_left hpos).symm)
  have hlen : (tryVoteLocks D sp.n sp.committeeSize B L σ).length ≤ L.length := by
    unfold tryVoteLocks
    split
    · exact Nat.le_refl _
    · unfold unlockedLocks liveLocksValue
      rw [List.length_map]
      exact List.length_filterMap_le _ _
  have e1 : tryVoteValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
      ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat σ.toNat =
      castVoteValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        (tryVoteLocks D sp.n sp.committeeSize B L σ)
        (mergedViewValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
          σ.toNat) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat σ.toNat := by
    rw [hlocks]
    exact ite_eq_right fun hh => hdue.1 hh hdu
  generalize tryVoteLocks D sp.n sp.committeeSize B L σ = L₁ at hanc hcase hlen e1
  generalize mergedViewValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
    σ.toNat = M at hview e1
  generalize tryVoteView D sp.n B σ = V at hview hcase
  clear hlocks hdue hdu
  -- The head of the walk.
  obtain ⟨hd', ha⟩ : d < blockCount B ∧
      blockRoot B d = anchorValue (absValue sp.n B) L₁ σ.toNat := by
    rcases hanc with h | ⟨-, -, h3⟩
    · exact h
    · obtain ⟨i, hi, e⟩ := hF
      exact absurd e (h3 i hi)
  have hidx : headIndex B V y σ d = walkTo B V y σ (frameCount B) d :=
    ite_eq_right (by omega)
  have hlt : headIndex B V y σ d < blockCount B := by
    rw [hidx]; exact walkTo_lt hw hc _ _ hd'
  have hfr : FrameAt B (headIndex B V y σ d) := by
    rw [hidx]
    refine walkTo_frame hw hc hy _ _ hd' ?_
    show anc (tree B) (rootF B) (blockRoot B d) = true
    rw [ha]
    exact anchor_frame hw hF L₁ σ.toNat
  have hhead : headValueIn ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
      (viableIn ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n).sigma
        (voteDomainValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
          σ.toNat)) L₁ M ((σ.toNat : Int) - 1) σ.toNat =
      blockRoot B (headIndex B V y σ d) := by
    rw [hidx]
    show ghostValue _ _ (toFrameExecutable (absValue sp.n B)).tree.length
      (anchorValue (absValue sp.n B) L₁ σ.toNat) = _
    rw [frame_length, ← ha]
    exact hview.walk hw hc
      (inT := viableIn (absValue sp.n B) (voteDomainValue sp (absNodeValue sp.n B) σ.toNat))
      (hy.congr fun a _ => and_congr_right fun ha' => voteDomainAt_iff sp hD hw ha') rfl _ hd'
  generalize headIndex B V y σ d = i at hcase hlt hfr hhead
  have hroot : blockRoot B i = (qwordAt B (102 + 49167 * i)).toNat := rfl
  -- Whether the node is early for the head.
  have hearly : ((τ.toNat : Int) < 4 * sp.Δ * (σ.toNat : Int) + sp.Δ ∧ (σ.toNat = 0 ∨
      ((metaOf ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        (headValueIn ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
          (viableIn ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n).sigma
            (voteDomainValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
              σ.toNat)) L₁ M ((σ.toNat : Int) - 1) σ.toNat)).map fun f => f.slot) ≠
        some σ.toNat)) ↔ VoteEarly D B σ τ i := by
    have hm : metaOf ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        (blockRoot B i) = some (blockMetadata sp.n B i) :=
      (metaOf_at hw hlt).trans (ite_eq_left hfr)
    rw [hhead, hm, vote_time sp hD]
    unfold VoteEarly
    refine and_congr Int.ofNat_lt (or_congr
      ⟨fun e => BitVec.eq_of_toNat_eq e, fun e => by rw [e]; rfl⟩ (not_congr ?_))
    show some (qwordAt B (786774 + 117 * i)).toNat = some σ.toNat ↔ _
    exact ⟨fun e => BitVec.eq_of_toNat_eq (Option.some.inj e), fun e => by rw [e]⟩
  rcases hcase with ⟨he, rfl, hL', rfl⟩ | ⟨hne, hcast⟩
  · exact ⟨hI, rfl, fun _ _ => rfl, L, hL', Nat.le_succ _,
      .inr ⟨none, e1.trans (ite_eq_left (hearly.2 he)), .inl ⟨rfl, rfl⟩⟩⟩
  -- The vote.
  have hv0 := absNodeValue_voted hn hI hB σ
  have hI0 := InvNode_voted hI hB σ
  have hB0 : (votedBytes B σ).length = 6310912 := (length_votedBytes hB σ).trans hB
  have hq0 : ∀ j, j ≠ 788860 → j ≠ 788861 →
      qwordAt (votedBytes B σ) j = qwordAt B j := fun j => qwordAt_votedBytes hB σ
  have hU : ({ absNodeValue sp.n (votedBytes B σ) with locks := L₁ } : AbsNodeValue sp.n) =
      { ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n) with
        locks := L₁, votedSlot := some σ.toNat } :=
    congrArg (fun X : AbsNodeValue sp.n => ({ X with locks := L₁ } : AbsNodeValue sp.n)) hv0
  rcases hcast with ⟨hpm, rfl, hL', rfl⟩ | ⟨hpm, B₁, T₁, a, hadm, hL₁, hcase⟩
  · refine ⟨hI0, length_votedBytes hB σ, fun j hj => hq0 j (by omega) (by omega), L₁, hL',
      by omega, .inr ⟨none, ?_, .inl ⟨rfl, rfl⟩⟩⟩
    rw [hU]
    exact e1.trans ((ite_eq_right fun hh => hne (hearly.1 hh)).trans
      (ite_eq_right (by rw [hpm]; decide)))
  have hσ0 : σ.toNat = currentSlot (votedBytes B σ) := by
    show _ = (qwordAt (votedBytes B σ) acAt).toNat
    rw [hq0 acAt (by decide) (by decide)]
    exact hσ
  have hmv : decide (pm ≠ 0#64) = true := decide_eq_true hpm
  -- The value of the voting transition, by the admission of the own vote.
  have e2 : tryVoteValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
      ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64)) τ.toNat σ.toNat =
      (optimisticValue sp (admitOwnValue
        ({ absNodeValue sp.n (votedBytes B σ) with locks := L₁ } : AbsNodeValue sp.n)
        ⟨⟨v.toNat, hv⟩, σ.toNat, (qwordAt B (102 + 49167 * i)).toNat⟩ τ.toNat) τ.toNat σ.toNat,
        some ⟨⟨v.toNat, hv⟩, σ.toNat, (qwordAt B (102 + 49167 * i)).toNat⟩) := by
    rw [hU, ← hroot, ← hhead]
    exact e1.trans ((ite_eq_right fun hh => hne (hearly.1 hh)).trans (ite_eq_left hmv))
  obtain ⟨hlen1, hq1, -⟩ := hadm.state hB0 (hI0.pools 1 (by decide)).1
  rcases admitOwn_value hn hI0 hB0 L₁ hσ0 hv hadm with ⟨ha0, hB1e, hfull⟩ | ⟨ha1, hI1, hval⟩
  · rcases hcase with ⟨-, rfl, rfl, rfl⟩ | ⟨hne0, -⟩
    · rw [hB1e]
      refine ⟨hI0, length_votedBytes hB σ, fun j hj => hq0 j (by omega) (by omega), L₁, hL₁,
        by omega, .inl ⟨rfl, ?_⟩⟩
      rw [e2]
      show voteCapacity < (optimisticValue sp _ τ.toNat σ.toNat).pool.length
      rw [optimistic_pool]
      exact hfull
    · exact absurd ha0 hne0
  · rcases hcase with ⟨h0, -⟩ | ⟨-, hopt, rfl, rfl⟩
    · rw [ha1] at h0
      exact absurd h0 (by decide)
    · have hB1 : B₁.length = 6310912 := hlen1.trans hB0
      obtain ⟨L', hT', hL'len, hopv⟩ := optimistic_value sp hD hn hI1 hB1 hL₁ hopt
      obtain ⟨hlen2, hq2⟩ := hopt.state hB1
      refine ⟨hopt.inv hI1 hB1, hlen2.trans (hlen1.trans (length_votedBytes hB σ)),
        fun j hj => ?_, L', hT', by omega, .inr ⟨_, ?_, .inr ⟨rfl, rfl⟩⟩⟩
      · rw [hq2 j (by omega), hq1 j (.inl hj), hq0 j (by omega) (by omega)]
      · rw [e2, hopv, hval]

end GoldilocksAsm
