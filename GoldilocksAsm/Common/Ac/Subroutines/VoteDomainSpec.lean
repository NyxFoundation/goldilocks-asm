module

public import GoldilocksAsm.Common.Ac.Subroutines.VoteDomain
public import GoldilocksAsm.Common.Ac.Subroutines.ViewSpec
public import GoldilocksAsm.Common.Ac.Vote
import GoldilocksAsm.OnBlock.ExecutableSpec

/-! # The set of `.LvoteDomain` and the vote domain of the abstract values

`.LvoteDomain` returns the blocks of the viable tree of the vote domain by their indices
(`VoteDomainAt`, `Common/Ac/Subroutines/VoteDomain.lean`). The functions on abstract values say it
by roots (`viableIn` of `voteDomainValue`, `Common/Ac/Vote.lean`). This file proves that the two
agree (`voteDomainAt_iff`). Nothing here depends on the machine. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

section
variable {n : Nat} {B : List UInt8}

/-- The root of a block of the concrete state is a root of the tree. -/
private theorem root_mem {i : Nat} (hi : i < blockCount B) :
    blockRoot B i ∈ (tree B).map Prod.fst := by
  refine List.mem_map.2 ⟨(blockRoot B i, blockParent B i), ?_, rfl⟩
  rw [tree, List.mem_reverse]
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- The viable heads of the frame, by the indices of their blocks. -/
private theorem mem_viableHeads {r : Nat} :
    r ∈ (toFrameExecutable (absValue n B)).viableHeads ↔
      ∃ i, i < blockCount B ∧ HeadAt B i ∧ blockRoot B i = r := by
  unfold toFrameExecutable
  simp only [List.mem_map, List.mem_filter, tree_absValue]
  constructor
  · rintro ⟨e, ⟨he, hv⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    rw [Bool.and_eq_true] at hv
    exact ⟨i, List.mem_range.1 hi, hv, rfl⟩
  · rintro ⟨i, hi, hh, rfl⟩
    exact ⟨_, ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
      by rw [Bool.and_eq_true]; exact hh⟩, rfl⟩

/-- `viableIn` for the root of the block at index `i`, by indices. -/
private theorem viableIn_at {R : List Nat} {i : Nat} :
    viableIn (absValue n B) R (blockRoot B i) = true ↔
      blockRoot B i ∈ R ∧ FrameAt B i ∧
        ∃ v, v < blockCount B ∧ HeadAt B v ∧ blockRoot B v ∈ R ∧ AncOf B i v := by
  unfold viableIn
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, inFrame_iff, List.any_eq_true,
    tree_absValue]
  constructor
  · rintro ⟨⟨h1, h2⟩, r, hr1, hr2⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hr2
    obtain ⟨v, hv, hh, rfl⟩ := mem_viableHeads.1 hr1
    exact ⟨h1, h2, v, hv, hh, hr2.1, hr2.2⟩
  · rintro ⟨h1, h2, v, hv, hh, hr, ha⟩
    exact ⟨⟨h1, h2⟩, blockRoot B v, mem_viableHeads.2 ⟨v, hv, hh, rfl⟩,
      by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hr, ha⟩⟩

/-- The roots of the blocks of the slot `σ` of the tree of the frame, by indices. -/
theorem slotRoots_at (hw : ParentsFirst (tree B)) {σ r : Nat} :
    r ∈ slotRoots (absNodeValue n B) σ ↔
      ∃ j, j < blockCount B ∧ FrameAt B j ∧ (qwordAt B (786774 + 117 * j)).toNat = σ ∧
        blockRoot B j = r := by
  have hsig : (absNodeValue n B).sigma = absValue n B := rfl
  unfold slotRoots
  rw [List.mem_filter, beq_iff_eq, hsig, tree_absValue]
  constructor
  · rintro ⟨hr, hs⟩
    obtain ⟨j, hj, rfl⟩ := mem_tree_root hr
    rw [metaOf_at hw hj] at hs
    by_cases hf : FrameAt B j
    · rw [ite_eq_left hf] at hs
      exact ⟨j, hj, hf, Option.some.inj hs, rfl⟩
    · rw [ite_eq_right hf] at hs
      exact nomatch hs
  · rintro ⟨j, hj, hf, hs, rfl⟩
    refine ⟨root_mem hj, ?_⟩
    rw [metaOf_at hw hj, ite_eq_left hf]
    exact congrArg some hs

end

/-- **Received before the vote freeze**: the comparison `.LvoteDomain` makes on the quadwords of
the time a block was received at is that of `voterTreeValue` on the extended time line. -/
theorem receivedBefore_iff (sp : AC.ACParams) {B : List UInt8} {Δ : Nat}
    (hΔ : sp.Δ = (Δ : Int)) (σ a : Nat) : ReceivedBefore B (freezeAt Δ σ) a ↔
      (blockMetadata sp.n B a).stamp < freezeValue sp σ := by
  have hpos : 0 < Δ := by
    have : (0 : Int) < sp.Δ := sp.toParams.hΔ
    rw [hΔ] at this; exact Int.ofNat_lt.1 this
  have e1 : metaAt a + metaStampAt = 786889 + 117 * a := by
    show 786774 + 117 * a + 115 = _; omega
  show _ ↔ stampAt B (metaAt a + metaStampAt) < _
  rw [e1]
  unfold ReceivedBefore stampAt freezeValue
  rw [show 786889 + 117 * a + 1 = 786890 + 117 * a by omega]
  by_cases h0 : qwordAt B (786889 + 117 * a) = 0#64
  · rw [ite_eq_left h0]
    exact ⟨fun _ => by unfold AC.ETime.of; exact WithBot.bot_lt_coe _, fun _ => .inl h0⟩
  rw [ite_eq_right h0]
  by_cases h1 : qwordAt B (786889 + 117 * a) = 1#64
  · rw [ite_eq_left h1]
    have e2 : (AC.ETime.of (((qwordAt B (786890 + 117 * a)).toNat : Nat) : Int) <
        AC.ETime.of (4 * sp.Δ * ((σ : Int) - 1) + 3 * sp.Δ)) ↔
        (((qwordAt B (786890 + 117 * a)).toNat : Nat) : Int) <
          4 * sp.Δ * ((σ : Int) - 1) + 3 * sp.Δ := by
      unfold AC.ETime.of
      rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe]
    have e3 : 4 * sp.Δ * ((σ : Int) - 1) + 3 * sp.Δ = 4 * (((Δ * σ : Nat) : Int)) - (Δ : Int) := by
      rw [hΔ]
      show (4 * (Δ : Int) * ((σ : Int) - 1) + 3 * (Δ : Int) : Int) = _
      rw [Int.mul_assoc, Int.mul_sub, Int.mul_one, Int.natCast_mul]
      omega
    rw [e2, e3]
    have key : (((qwordAt B (786890 + 117 * a)).toNat : Nat) : Int) <
        4 * (((Δ * σ : Nat) : Int)) - (Δ : Int) ↔
        (qwordAt B (786890 + 117 * a)).toNat < freezeAt Δ σ := by
      unfold freezeAt
      by_cases hs : σ = 0
      · subst hs
        rw [ite_eq_left rfl, Nat.mul_zero]
        constructor <;> intro h <;> omega
      · rw [ite_eq_right hs]
        have hle : Δ ≤ Δ * σ := Nat.le_mul_of_pos_right _ (by omega)
        constructor <;> intro h <;> omega
    rw [key]
    exact ⟨fun h => (h.resolve_left h0).2, fun h => .inr ⟨h1, h⟩⟩
  · rw [ite_eq_right h1]
    refine ⟨fun h => absurd (h.resolve_left h0).1 h1, fun h => ?_⟩
    unfold AC.ETime.of at h
    rw [WithBot.coe_lt_coe] at h
    exact absurd h not_top_lt

section
variable {B : List UInt8} {Δ : Nat}

/-- The roots of the voter block tree, by indices. -/
private theorem voterTree_at (sp : AC.ACParams) (hΔ : sp.Δ = (Δ : Int))
    (hw : ParentsFirst (tree B)) {σ i : Nat} (hi : i < blockCount B) :
    blockRoot B i ∈ voterTreeValue sp (absNodeValue sp.n B) σ ↔
      FrameAt B i ∧ VoterAt B Δ σ i := by
  have hsig : (absNodeValue sp.n B).sigma = absValue sp.n B := rfl
  unfold voterTreeValue
  rw [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, metaOf_at hw hi,
    hsig, tree_absValue, inFrame_iff]
  refine ⟨fun ⟨_, hp⟩ => ?_, fun ⟨hf, hv⟩ => ⟨root_mem hi, ?_⟩⟩
  · rcases hp with hp | ⟨hf, r, hr, hanc⟩
    · by_cases hf : FrameAt B i
      · rw [ite_eq_left hf] at hp
        exact ⟨hf, .inl ((receivedBefore_iff sp hΔ σ i).2 (of_decide_eq_true hp))⟩
      · rw [ite_eq_right hf] at hp
        exact absurd hp Bool.false_ne_true
    · obtain ⟨j, hj, -, hs, rfl⟩ := (slotRoots_at hw).1 hr
      exact ⟨hf, .inr ⟨j, hj, hs, hanc⟩⟩
  · rcases hv with hr | ⟨j, hj, hs, hanc⟩
    · left
      rw [ite_eq_left hf]
      exact decide_eq_true ((receivedBefore_iff sp hΔ σ i).1 hr)
    · right
      exact ⟨hf, blockRoot B j,
        (slotRoots_at hw).2 ⟨j, hj, anc_trans _ hw hf hanc, hs, rfl⟩, hanc⟩

/-- The roots of the vote domain, by indices. -/
private theorem voteDomain_at (sp : AC.ACParams) (hΔ : sp.Δ = (Δ : Int))
    (hw : ParentsFirst (tree B)) {σ i : Nat} (hi : i < blockCount B) :
    blockRoot B i ∈ voteDomainValue sp (absNodeValue sp.n B) σ ↔ DomainAt B Δ σ i := by
  have hsig : (absNodeValue sp.n B).sigma = absValue sp.n B := rfl
  have hcond : (voterTreeValue sp (absNodeValue sp.n B) σ).any
      (viableIn (absNodeValue sp.n B).sigma (voterTreeValue sp (absNodeValue sp.n B) σ)) = true ↔
      ∃ v, v < blockCount B ∧ VoterAt B Δ σ v ∧ HeadAt B v := by
    rw [List.any_eq_true, hsig]
    constructor
    · rintro ⟨r, hr, hv⟩
      have hr' : r ∈ ((absNodeValue sp.n B).sigma.tree.map Prod.fst) := (List.mem_filter.1 hr).1
      rw [hsig, tree_absValue] at hr'
      obtain ⟨i, hi, rfl⟩ := mem_tree_root hr'
      obtain ⟨-, -, v, hv1, hh, hvr, -⟩ := viableIn_at.1 hv
      exact ⟨v, hv1, ((voterTree_at sp hΔ hw hv1).1 hvr).2, hh⟩
    · rintro ⟨v, hv1, hvo, hh⟩
      have hvr := (voterTree_at sp hΔ hw hv1).2 ⟨hh.1, hvo⟩
      exact ⟨blockRoot B v, hvr,
        viableIn_at.2 ⟨hvr, hh.1, v, hv1, hh, hvr, anc_refl _ (root_mem hv1)⟩⟩
  unfold voteDomainValue
  by_cases hE : ∃ v, v < blockCount B ∧ VoterAt B Δ σ v ∧ HeadAt B v
  · rw [ite_eq_left (hcond.2 hE), voterTree_at sp hΔ hw hi]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 hE⟩⟩
  · rw [ite_eq_right fun h => hE (hcond.1 h), List.mem_filter, hsig, tree_absValue, inFrame_iff]
    exact ⟨fun h => ⟨h.2, fun e => absurd e hE⟩, fun h => ⟨root_mem hi, h.1⟩⟩

/-- **The set of `.LvoteDomain`, read on the abstract value**: the block at the index `a` is in it
when its root is in the viable tree of the vote domain of the slot `σ`, for the parameter `Δ` of
the AC. -/
theorem voteDomainAt_iff (sp : AC.ACParams) (hΔ : sp.Δ = (Δ : Int))
    (hw : ParentsFirst (tree B)) {σ a : Nat} (ha : a < blockCount B) :
    VoteDomainAt B Δ σ a ↔
      viableIn (absValue sp.n B) (voteDomainValue sp (absNodeValue sp.n B) σ) (blockRoot B a) =
        true := by
  rw [viableIn_at, voteDomain_at sp hΔ hw ha]
  constructor
  · rintro ⟨h1, v, hv, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h1.1, v, hv, h3, (voteDomain_at sp hΔ hw hv).2 h2, h4⟩
  · rintro ⟨h1, -, v, hv, h3, h2, h4⟩
    exact ⟨h1, v, hv, ⟨(voteDomain_at sp hΔ hw hv).1 h2, h3⟩, h4⟩

end

end GoldilocksAsm
