module

public import GoldilocksAsm.Common.Ac.Subroutines.Optimistic
public import GoldilocksAsm.Common.Ac.Subroutines.StampReadBack
public import GoldilocksAsm.Common.Ac.Subroutines.SlotReadBack
public import GoldilocksAsm.Common.Ac.Subroutines.ViewSpec
public import GoldilocksAsm.Common.Ac.Vote
import GoldilocksAsm.OnBlock.ExecutableSpec
import GoldilocksAsm.Common.Ac.BasicSpec

/-! # What `.Loptimistic` leaves and the optimistic confirmation of the abstract values

`.Loptimistic` reads the votes of the pool as quadwords and the blocks by their indices, and leaves
what `OptimisticLeft` says (`Common/Ac/Subroutines/Optimistic.lean`). The functions on abstract
values state the optimistic confirmation by roots and by lists of validators (`optimisticValue`,
`Common/Ac/Vote.lean`). This file proves that the two agree: the number of the voters of a block
(`votersAt_eq`), and the value of the concrete state it leaves, with the locks of the lock table in
place of those of the concrete state (`optimistic_value`). Nothing here depends on the machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The optimistic confirmation, by what the selection finds -/

section
variable {sp : AC.ACParams} {v : AbsNodeValue sp.n} {t s : Nat}

theorem optimisticValue_none (h : optimisticSelectValue sp v t s = none) :
    optimisticValue sp v t s = v := by
  unfold optimisticValue
  rw [h]

theorem optimisticValue_some {b : Nat} (h : optimisticSelectValue sp v t s = some b) :
    optimisticValue sp v t s =
      updateLatestValue { v with locks := liveLocksValue v.sigma (v.locks ++
        [⟨b, s, true, fastExpiryValue sp v.sigma v.locks s⟩]) s } b := by
  unfold optimisticValue
  rw [h]

end

section
variable {n : Nat} {B : List UInt8}

/-- The move of `latest_confirmed` does not read the locks. -/
private theorem updateLatest_locks (w : AbsNodeValue n) (X : List AC.Lock) (c : Nat) :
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

/-- The one member a function keeps of a list of one. -/
private theorem filterMap_one {α β : Type} (f : α → Option β) {x : α} {y : β}
    (h : f x = some y) : [x].filterMap f = [y] := by
  rw [List.filterMap_cons, h]
  rfl

/-- A live lock has not expired. -/
theorem liveLocks_expiry {v : AbsValue n} {L : List AC.Lock} {s : Nat} {l : AC.Lock}
    (h : l ∈ liveLocksValue v L s) : s ≤ l.expiry := by
  unfold liveLocksValue at h
  obtain ⟨l0, -, h0⟩ := List.mem_filterMap.1 h
  by_cases hc : inFrame v l0.block = true ∧ s ≤ l0.expiry
  · rw [ite_eq_left hc] at h0
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h0
    exact hc.2
  · rw [ite_eq_right hc] at h0
    exact nomatch h0

/-- The root of a block of the concrete state is a root of the tree. -/
private theorem root_mem {i : Nat} (hi : i < blockCount B) :
    blockRoot B i ∈ (tree B).map Prod.fst := by
  refine List.mem_map.2 ⟨(blockRoot B i, blockParent B i), ?_, rfl⟩
  rw [tree, List.mem_reverse]
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-! ## The voters of a block -/

/-- The votes of the pool of the current slot, by their quadwords. -/
private theorem mem_pool {x : AC.Vote n × Time} :
    x ∈ (absNodeValue n B).pool ↔ ∃ i, i < (qwordAt B 788729).toNat ∧
      ∃ h : (qwordAt B (788730 + 3 * i)).toNat < n,
        x = (⟨⟨(qwordAt B (788730 + 3 * i)).toNat, h⟩, currentSlot B,
          (qwordAt B (788731 + 3 * i)).toNat⟩, ((qwordAt B (788732 + 3 * i)).toNat : Int)) := by
  have e1 : ∀ i, poolAt 1 + 1 + voteQwords * i = 788730 + 3 * i := fun i => by
    show 788729 + 1 + 3 * i = _; omega
  have e2 : ∀ i, 788730 + 3 * i + 1 = 788731 + 3 * i := fun i => by omega
  have e3 : ∀ i, 788730 + 3 * i + 2 = 788732 + 3 * i := fun i => by omega
  show x ∈ poolVotes n B 1 (currentSlot B) ↔ _
  unfold poolVotes
  simp only [List.mem_filterMap, List.mem_range, e1, e2, e3]
  constructor
  · rintro ⟨i, hi, e⟩
    by_cases h : (qwordAt B (788730 + 3 * i)).toNat < n
    · rw [dite_eq_left h] at e
      exact ⟨i, hi, h, (Option.some.inj e).symm⟩
    · rw [dite_eq_right h] at e
      exact nomatch e
  · rintro ⟨i, hi, h, rfl⟩
    exact ⟨i, hi, dite_eq_left h⟩

/-- A vote of the pool is for a block when its `val` is below `n` and the block is an ancestor of
its head. -/
private theorem votesFor_iff (hc : blockCount B ≤ 16) {a i : Nat} :
    VotesFor n B a i ↔ (qwordAt B (788730 + 3 * i)).toNat < n ∧
      anc (tree B) (blockRoot B a) (qwordAt B (788731 + 3 * i)).toNat = true := by
  unfold VotesFor AncOf voteBlock
  by_cases hv : (qwordAt B (788730 + 3 * i)).toNat < n
  · rw [ite_eq_left hv]
    exact ⟨fun h => ⟨hv, (anc_index_right hc _).2 h⟩, fun h => (anc_index_right hc _).1 h.2⟩
  · rw [ite_eq_right hv]
    exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 hv⟩

/-- Each vote for a block has a first vote of its validator for the block, not after it. -/
private theorem exists_firstFor (a : Nat) (i : Nat) (hv : VotesFor n B a i) :
    ∃ i0, i0 ≤ i ∧ FirstFor n B a i0 ∧
      qwordAt B (788730 + 3 * i0) = qwordAt B (788730 + 3 * i) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases h : FirstFor n B a i
    · exact ⟨i, Nat.le_refl i, h, rfl⟩
    · have : ∃ j, j < i ∧ qwordAt B (788730 + 3 * j) = qwordAt B (788730 + 3 * i) ∧
          VotesFor n B a j :=
        Classical.byContradiction fun hc => h ⟨hv, fun j hj e hvj => hc ⟨j, hj, e, hvj⟩⟩
      obtain ⟨j, hj, e, hvj⟩ := this
      obtain ⟨i0, h0, hf, e0⟩ := ih j hj hvj
      exact ⟨i0, by omega, hf, e0.trans e⟩

/-- **The number of the voters of a block**: for a block of the tree of the frame, the count
`.Loptimistic` makes is the number of the validators that vote for it in the optimistic test. -/
theorem votersAt_eq (hc : blockCount B ≤ 16) (hw : ParentsFirst (tree B)) {a : Nat}
    (hf : FrameAt B a) :
    votersAt n B a = (optimisticVotersValue (absNodeValue n B) (blockRoot B a)).dedup.length := by
  unfold votersAt
  refine countTo_dedup _ (fun i => (qwordAt B (788730 + 3 * i)).toNat) _ _ ?_ ?_ ?_
  · intro i i' _ _ h h' e
    have e' : qwordAt B (788730 + 3 * i) = qwordAt B (788730 + 3 * i') := BitVec.eq_of_toNat_eq e
    rcases Nat.lt_trichotomy i i' with l | l | l
    · exact absurd h.1 (h'.2 i l e')
    · exact l
    · exact absurd h'.1 (h.2 i' l e'.symm)
  · intro y hy
    unfold optimisticVotersValue at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hx, hp⟩ := List.mem_filter.1 hx
    obtain ⟨i, hi, hv, rfl⟩ := mem_pool.1 hx
    rw [Bool.and_eq_true] at hp
    have hp2 : anc (absValue n B).tree (blockRoot B a) (qwordAt B (788731 + 3 * i)).toNat = true :=
      hp.2
    rw [tree_absValue] at hp2
    obtain ⟨i0, h0, hF, e⟩ := exists_firstFor a i ((votesFor_iff hc).2 ⟨hv, hp2⟩)
    exact ⟨i0, by omega, hF, congrArg BitVec.toNat e⟩
  · intro i hi hF
    obtain ⟨hv, ha⟩ := (votesFor_iff hc).1 hF.1
    refine ⟨⟨(qwordAt B (788730 + 3 * i)).toNat, hv⟩, ?_, rfl⟩
    unfold optimisticVotersValue
    refine List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem_pool.2 ⟨i, hi, hv, rfl⟩, ?_⟩, rfl⟩
    rw [Bool.and_eq_true]
    constructor
    · show inFrame (absValue n B) (qwordAt B (788731 + 3 * i)).toNat = true
      unfold inFrame
      rw [tree_absValue]
      exact anc_trans _ hw hf ha
    · show anc (absValue n B).tree (blockRoot B a) (qwordAt B (788731 + 3 * i)).toNat = true
      rw [tree_absValue]
      exact ha

end

/-! ## What `.Loptimistic` leaves -/

section
variable {Δ n committee κ c : Nat} {on : Bool} {B T B' T' : List UInt8} {L : List AC.Lock}
  {σ τ : BitVec 64}

/-- `.Loptimistic` writes no quadword of the concrete state but `latest_confirmed`. -/
theorem OptimisticLeft.state (hB : B.length = 6310912)
    (h : OptimisticLeft Δ n committee κ c on B T L σ τ B' T') :
    B'.length = B.length ∧ ∀ j, j ≠ 788859 → qwordAt B' j = qwordAt B j := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, d, e, -, -, ⟨-, rfl, -⟩ | ⟨-, a, -, rfl, -⟩⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨length_latestBytes hB e, fun j hj => qwordAt_latestBytes hB e hj⟩

/-- `.Loptimistic` writes no quadword of the tables before the lock table. -/
theorem OptimisticLeft.tables (h : OptimisticLeft Δ n committee κ c on B T L σ τ B' T') :
    T'.length = T.length ∧ ∀ j, j < 1110 → qwordAt T' j = qwordAt T j := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, d, e, -, -, ⟨-, -, rfl⟩ | ⟨-, a, -, -, -, h1, h2⟩⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact ⟨h1, h2⟩

/-- **The representation invariant after `.Loptimistic`.** -/
theorem OptimisticLeft.inv (hI : InvNode n B) (hB : B.length = 6310912)
    (h : OptimisticLeft Δ n committee κ c on B T L σ τ B' T') : InvNode n B' :=
  InvNode_stamps hI fun j _ hj => (h.state hB).2 j hj

end

/-- **The value after `.Loptimistic`**: with the locks of the lock table in place of those of the
concrete state, what the subroutine leaves is the value of `optimisticValue`. The lock table holds
at most one more lock. -/
theorem optimistic_value (sp : AC.ACParams) {D : Nat} (hD : sp.Δ = (D : Int))
    (hn : sp.n ≤ validatorLimit) {B T B' T' : List UInt8} (hI : InvNode sp.n B)
    (hB : B.length = 6310912) {L : List AC.Lock} (hL : LockTable T L) {σ τ : BitVec 64}
    (h : OptimisticLeft D sp.n sp.committeeSize sp.k sp.c sp.optimistic B T L σ τ B' T') :
    ∃ L', LockTable T' L' ∧ L'.length ≤ L.length + 1 ∧
      ({ absNodeValue sp.n B' with locks := L' } : AbsNodeValue sp.n) =
        optimisticValue sp { absNodeValue sp.n B with locks := L } τ.toNat σ.toNat := by
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hw := hI.sigma.parentsFirst
  -- When the confirmation is open.
  have hopen : (joinedValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        σ.toNat = true ∧ σ.toNat ≠ 0 ∧
        (τ.toNat : Int) < 4 * sp.Δ * (σ.toNat : Int) + 2 * sp.Δ ∧ sp.optimistic = true) ↔
      (sp.optimistic = true ∧ OptimisticOpen D B σ τ) := by
    unfold OptimisticOpen
    have hj : joinedValue sp ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n)
        σ.toNat = joinedValue sp (absNodeValue sp.n B) σ.toNat := rfl
    have ht : ((τ.toNat : Int) < 4 * sp.Δ * (σ.toNat : Int) + 2 * sp.Δ) ↔
        τ.toNat < 4 * (D * σ.toNat) + 2 * D := by
      rw [hD, show (4 * (D : Int) * (σ.toNat : Int) + 2 * (D : Int)) =
        ((4 * (D * σ.toNat) + 2 * D : Nat) : Int) by push_cast; rw [Int.mul_assoc]]
      exact Int.ofNat_lt
    have hs : σ.toNat ≠ 0 ↔ σ ≠ 0#64 :=
      ⟨fun h e => h (by rw [e]; rfl), fun h e => h (BitVec.eq_of_toNat_eq e)⟩
    rw [hj, joined_value sp hD, ht, hs]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨d, a, b, c⟩, fun ⟨d, a, b, c⟩ => ⟨a, b, c, d⟩⟩
  -- The block the selection finds.
  have hsel : ∀ d e, IsDeepest sp.n B (LockSetAt sp.n B L σ.toNat False) d →
      IsDeepest sp.n B (Confirmable sp.n sp.committeeSize B d) e →
      deepestValue (absValue sp.n B) (((absValue sp.n B).tree.map Prod.fst).filter fun r =>
        inFrame (absValue sp.n B) r &&
          decide (3 * sp.committeeSize ≤
            4 * (optimisticVotersValue (absNodeValue sp.n B) r).dedup.length) &&
          !conflictsValue (absValue sp.n B) L σ.toNat r) = rootOption B e := by
    intro d e hd he
    refine he.value hc fun r => ?_
    rw [List.mem_filter, tree_absValue]
    constructor
    · rintro ⟨hr, hp⟩
      obtain ⟨a, ha, rfl⟩ := mem_tree_root hr
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, inFrame_iff,
        Bool.not_eq_true'] at hp
      refine ⟨a, ha, ⟨⟨hp.1.1, (unvetoed_iff hc hw hd).2 hp.2⟩, ?_⟩, rfl⟩
      rw [votersAt_eq hc hw hp.1.1]
      have := hp.1.2
      omega
    · rintro ⟨a, ha, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨root_mem ha, ?_⟩
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, inFrame_iff, Bool.not_eq_true']
      rw [votersAt_eq hc hw h1] at h3
      exact ⟨⟨h1, by omega⟩, (unvetoed_iff hc hw hd).1 h2⟩
  have hnone : ∀ {e : Nat}, ¬ e < blockCount B → rootOption B e = none := fun he => ite_eq_right he
  rcases h with ⟨hP, rfl, rfl⟩ | ⟨hP, d, e, hd, he, hcase⟩
  · refine ⟨L, hL, Nat.le_succ _, (optimisticValue_none ?_).symm⟩
    unfold optimisticSelectValue
    exact ite_eq_right fun hh => hP (hopen.1 hh)
  · have hselect : optimisticSelectValue sp
        ({ absNodeValue sp.n B with locks := L } : AbsNodeValue sp.n) τ.toNat σ.toNat =
          rootOption B e := by
      unfold optimisticSelectValue
      exact (ite_eq_left (hopen.2 hP)).trans (hsel d e hd he)
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hlt, a, ha, rfl, hT', -, -⟩
    · exact ⟨L, hL, Nat.le_succ _,
        (optimisticValue_none (hselect.trans (hnone (by omega)))).symm⟩
    · have hfe : FrameAt B e := by
        rcases he with ⟨e16, -⟩ | ⟨-, hconf, -⟩
        · omega
        · exact hconf.1.1
      rw [show rootOption B e = some (blockRoot B e) from ite_eq_left hlt] at hselect
      -- The viable ancestor of the block.
      have ha' : IsNewestTo (fun y => AncOf B y e ∧ CandidateAt B y) (blockCount B) a := by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact .inl ⟨h1, fun y hy hp => h2 y hy ⟨hlt, hp⟩⟩
        · exact .inr ⟨h1, h2.2, fun y hy hp => h3 y hy ⟨hlt, hp⟩⟩
      have halt : a < blockCount B := by
        rcases ha' with ⟨-, hno⟩ | ⟨h1, -⟩
        · have hfe' : anc (tree B) (rootF B) (blockRoot B e) = true := hfe
          obtain ⟨f, hf, ef⟩ := mem_tree_root (anc_mem_left hfe')
          refine absurd ⟨?_, .inl ?_⟩ (hno f hf)
          · show anc (tree B) (blockRoot B f) (blockRoot B e) = true
            rw [ef]; exact hfe'
          · rw [ef]; exact anc_refl _ (anc_mem_left hfe')
        · exact h1
      have hva : viableAncestorValue (absValue sp.n B) (blockRoot B e) =
          some (blockRoot B a) := (ha'.value hc hw).trans (ite_eq_left halt)
      have hexp : fastExpiryValue sp (absValue sp.n B) L σ.toNat =
          tableExpiry sp.k sp.c (liveLocksValue (absValue sp.n B) L σ.toNat) σ.toNat :=
        (tableExpiry_eq fun l hl => liveLocks_expiry hl).symm
      have hlive : liveLocksValue (absValue sp.n B) (L ++
            [⟨blockRoot B e, σ.toNat, true, fastExpiryValue sp (absValue sp.n B) L σ.toNat⟩])
            σ.toNat =
          liveLocksValue (absValue sp.n B) L σ.toNat ++
            [{ block := blockRoot B a, slot := σ.toNat, fast := true
               expiry := tableExpiry sp.k sp.c (liveLocksValue (absValue sp.n B) L σ.toNat)
                σ.toNat }] := by
        have hfl : (if inFrame (absValue sp.n B) (blockRoot B e) = true ∧
            σ.toNat ≤ fastExpiryValue sp (absValue sp.n B) L σ.toNat then
              (viableAncestorValue (absValue sp.n B) (blockRoot B e)).map fun x =>
                ({ block := x, slot := σ.toNat, fast := true
                   expiry := fastExpiryValue sp (absValue sp.n B) L σ.toNat } : AC.Lock)
            else none) =
            some { block := blockRoot B a, slot := σ.toNat, fast := true
                   expiry := tableExpiry sp.k sp.c (liveLocksValue (absValue sp.n B) L σ.toNat)
                    σ.toNat } := by
          rw [ite_eq_left ⟨inFrame_iff.2 hfe, by rw [hexp]; exact le_tableExpiry _ _ _ _⟩, hva,
            hexp]
          rfl
        rw [liveLocksValue, List.filterMap_append]
        exact congrArg _ (filterMap_one _ hfl)
      refine ⟨_, hT', ?_, ?_⟩
      · rw [List.length_append]
        have := List.length_filterMap_le (fun l : AC.Lock =>
          if inFrame (absValue sp.n B) l.block = true ∧ σ.toNat ≤ l.expiry then
            (viableAncestorValue (absValue sp.n B) l.block).map fun x => { l with block := x }
          else none) L
        exact Nat.succ_le_succ this
      · rw [optimisticValue_some hselect, absNodeValue_latest hn hI hB hfe]
        exact (congrArg (fun X => ({ updateLatestValue (absNodeValue sp.n B) (blockRoot B e) with
          locks := X } : AbsNodeValue sp.n)) hlive.symm).trans (updateLatest_locks _ _ _)

end GoldilocksAsm
