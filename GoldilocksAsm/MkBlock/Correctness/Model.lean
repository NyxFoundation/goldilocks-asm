module

public import GoldilocksAsm.MkBlock.Executable
public import GoldilocksAsm.Common.Ac.Subroutines.Table
public import GoldilocksAsm.Common.ConcreteState.Node
import GoldilocksAsm.Common.Ac.BasicSpec

/-! # What the procedure of the block of a proposal computes

The procedure (`MkBlock/Program.lean`) compares quadwords. This file says what it decides of one
attestation of the concrete state (`ValidAt`, `CarriedAt`), which attestations it takes
(`TakenSet`, `pick`) and what it writes (`BlockOut`), and reads them as the functions on abstract
values: the attestations taken are those of `proposalAttsValue` (`TakenSet.value`), and the
quadwords written have the block `mkBlockExecutable` returns as their abstract value
(`BlockOut.value`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## The decisions about one attestation -/

/-- Two items are the same attestation: `val`, `h` and `T` are equal, the two low bits of the flags
are equal, and so are the two values of the finality pair when there is one. -/
def SameAttestation (w w' : Item) : Prop :=
  w.val = w'.val ∧ w.h = w'.h ∧ w.T = w'.T ∧ (w'.flags ^^^ w.flags) &&& 3#64 = 0#64 ∧
    (w'.flags &&& 2#64 = 0#64 ∨ (w.f1 = w'.f1 ∧ w.f2 = w'.f2))

/-- One of the attestations the block at index `j` carried is the item `w`. -/
def CarriedIn (B : List UInt8) (j : Nat) (w : Item) : Prop :=
  ∃ k, k < (qwordAt B (metaAt j + 1)).toNat ∧ SameAttestation (itemAt B (metaAt j + 2 + 6 * k)) w

/-- The block at index `e` or one of its ancestors carried the item `w`. -/
def CarriedAt (B : List UInt8) (e : Nat) (w : Item) : Prop :=
  ∃ j, j < blockCount B ∧ AncOf B j e ∧ CarriedIn B j w

/-- The item `w` is valid against the chain state at the quadword `c`. -/
def ValidAt (B : List UInt8) (c : Nat) (w : Item) : Prop :=
  (w.h = qwordAt B (c + 2) ∧ w.T = qwordAt B (c + 3)) ∨
    (w.h.toNat < (qwordAt B (c + 2)).toNat ∧ w.flags &&& 2#64 ≠ 0#64 ∧ qwordAt B (c + 9) ≠ 0#64 ∧
      w.f1 = qwordAt B (c + 10) ∧ w.f1.toNat < w.h.toNat ∧ w.f2 = qwordAt B (c + 11))

/-- The attestation at index `a` goes into a block on the block at index `e`. -/
def TakenAt (B : List UInt8) (e a : Nat) : Prop :=
  ValidAt B (blockAt e + 3) (attItem B a) ∧ ¬ CarriedAt B e (attItem B a)

/-- The bits of `x` are the attestations that go into a block on the block at index `e`. -/
def TakenSet (B : List UInt8) (e : Nat) (x : BitVec 64) : Prop :=
  Bits x fun a => a < attCount B ∧ TakenAt B e a

/-- The indices below `i` whose bit is set, in order. -/
def pick (x : BitVec 64) (i : Nat) : List Nat := (List.range i).filter fun a => x.getLsbD a

theorem pick_succ (x : BitVec 64) (i : Nat) :
    pick x (i + 1) = pick x i ++ if x.getLsbD i = true then [i] else [] := by
  unfold pick
  rw [List.range_succ, List.filter_append]
  by_cases h : x.getLsbD i = true
  · rw [ite_eq_left h, List.filter_cons_of_pos h]; rfl
  · rw [ite_eq_right h, List.filter_cons_of_neg h]; rfl

theorem pick_add (x : BitVec 64) {i : Nat} (h : ∀ a, i ≤ a → x.getLsbD a = false) :
    ∀ d, pick x (i + d) = pick x i
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, pick_succ, pick_add x h d, h _ (by omega), ite_eq_right (by decide),
      List.append_nil]

theorem length_pick_le (x : BitVec 64) (i : Nat) :
    ∀ d, (pick x i).length ≤ (pick x (i + d)).length
  | 0 => Nat.le_refl _
  | d + 1 => by
    rw [← Nat.add_assoc, pick_succ, List.length_append]
    exact Nat.le_trans (length_pick_le x i d) (Nat.le_add_right _ _)

theorem TakenSet.cpop {B : List UInt8} {e : Nat} {x : BitVec 64} (h : TakenSet B e x)
    (hc : attCount B ≤ 16) : x.cpop.toNat = (pick x (attCount B)).length := by
  rw [Bits.cpop h (c := attCount B) (by omega) fun _ ha => ha.1, List.countP_eq_length_filter]; rfl

/-! ## What is written -/

/-- The quadwords `W` hold a block with the root `d`, the parent `h`, the slot `s`, the proposer
`v`, and the attestations of `B` whose bit is set in `x`. -/
structure BlockOut (B W : List UInt8) (d h s v x : BitVec 64) : Prop where
  root : qwordAt W 0 = d
  hasParent : qwordAt W 1 = 1#64
  parent : qwordAt W 2 = h
  slot : qwordAt W 3 = s
  proposer : qwordAt W 4 = v
  count : (qwordAt W 5).toNat = (pick x (attCount B)).length
  items : ∀ j (hj : j < (pick x (attCount B)).length),
    itemAt W (6 + 6 * j) = attItem B (pick x (attCount B))[j]

/-! ## The values -/

section
variable {n : Nat} {B : List UInt8}

theorem sameAttestation_iff {w w' : Item} {a a' : FG.Att n} (h : absItem? n w = some a)
    (h' : absItem? n w' = some a') : SameAttestation w w' ↔ a = a' := by
  have hx : (w'.flags ^^^ w.flags) &&& 3#64 = 0#64 ↔ w.flags &&& 3#64 = w'.flags &&& 3#64 := by
    have : (w'.flags ^^^ w.flags) &&& 3#64 = (w'.flags &&& 3#64) ^^^ (w.flags &&& 3#64) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases w'.flags.getLsbD i <;> cases w.flags.getLsbD i <;> cases (3#64).getLsbD i <;> rfl
    rw [this, BitVec.xor_eq_zero_iff]
    exact eq_comm
  have hn : w.norm = w'.norm ↔ SameAttestation w w' := by
    unfold SameAttestation Item.norm
    rw [hx]
    simp only [Item.mk.injEq, npair_eq]
    have h4 := toNat_and_three w.flags
    have h4' := toNat_and_three w'.flags
    have hp := and_two_eq_zero_iff w'.flags
    constructor
    · rintro ⟨e1, e2, e3, e4, e5, e6⟩
      refine ⟨e1, e2, e3, e4, ?_⟩
      by_cases h2 : w'.flags &&& 2#64 = 0#64
      · exact .inl h2
      · have q' := Classical.not_not.1 (mt hp.2 h2)
        have q : w.flags.toNat / 2 % 2 = 1 := by rw [e4] at h4; omega
        rw [ite_eq_left q, ite_eq_left q'] at e5 e6
        exact .inr ⟨e5, e6⟩
    · rintro ⟨e1, e2, e3, e4, e5⟩
      refine ⟨e1, e2, e3, e4, ?_⟩
      have qq : w.flags.toNat / 2 % 2 = w'.flags.toNat / 2 % 2 := by rw [e4] at h4; omega
      rw [qq]
      by_cases q' : w'.flags.toNat / 2 % 2 = 1
      · obtain ⟨f1, f2⟩ := e5.resolve_left fun h0 => hp.1 h0 q'
        rw [f1, f2]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right q', ite_eq_right q', ite_eq_right q', ite_eq_right q']; exact ⟨rfl, rfl⟩
  rw [← hn]
  rw [← absItem?_norm] at h h'
  constructor
  · intro e
    rw [e, h'] at h
    exact (Option.some.inj h).symm
  · rintro rfl
    exact absItem?_inj (norm_norm w) (norm_norm w') h h'

theorem validAt_iff {w : Item} {a : FG.Att n} (h : absItem? n w = some a) (e : Nat) :
    ValidAt B (blockAt e + 3) w ↔ (blockChain n B e).validAtt a := by
  unfold absItem? at h
  split at h
  case isFalse => exact nomatch h
  case isTrue hv =>
    cases h
    have hp := and_two_eq_zero_iff w.flags
    unfold ValidAt FG.ChainState.validAtt blockChain chainAt
    dsimp only
    refine or_congr ?_ ?_
    · rw [BitVec.toNat_inj, BitVec.toNat_inj]
    · by_cases q : w.flags.toNat / 2 % 2 = 1
      · have q0 : w.flags &&& 2#64 ≠ 0#64 := fun h0 => hp.1 h0 q
        rw [ite_eq_left q]
        by_cases z : qwordAt B (blockAt e + 3 + 9) = 0#64
        · rw [ite_eq_left z]
          exact ⟨fun h => absurd z h.2.2.1, fun ⟨_, _, h, _⟩ => nomatch h⟩
        · rw [ite_eq_right z]
          constructor
          · rintro ⟨h1, -, -, h2, h3, h4⟩
            refine ⟨(w.f1.toNat, w.f2.toNat), List.mem_singleton.2 rfl, ?_, h3, h1⟩
            rw [h2, h4]; exact List.mem_singleton.2 rfl
          · rintro ⟨p, hp1, hp2, h3, h1⟩
            have e1 := List.mem_singleton.1 hp1
            subst e1
            have e2 := Prod.mk.inj (List.mem_singleton.1 hp2)
            exact ⟨h1, q0, z, BitVec.eq_of_toNat_eq e2.1, h3, BitVec.eq_of_toNat_eq e2.2⟩
      · rw [ite_eq_right q]
        exact ⟨fun h => absurd (hp.2 q) h.2.1, fun ⟨_, h, _⟩ => nomatch h⟩

theorem carriedIn_iff (hI : InvNode n B) {j : Nat} (hj : j < blockCount B) {w : Item}
    {a : FG.Att n} (h : absItem? n w = some a) :
    CarriedIn B j w ↔ a ∈ (blockMetadata n B j).atts := by
  have hq : ∀ k, itemQwords * k = 6 * k := fun _ => rfl
  unfold CarriedIn blockMetadata
  simp only [List.mem_filterMap, List.mem_range, hq]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  obtain ⟨a', ha'⟩ := absItem?_of_lt ((hI.carried j hj).2 k hk)
  rw [hq] at ha'
  rw [sameAttestation_iff ha' h, ha', Option.some.injEq]

theorem carriedAt_iff (hI : InvNode n B) {e : Nat} {w : Item} {a : FG.Att n}
    (h : absItem? n w = some a) :
    CarriedAt B e w ↔ onChainValue (absNodeValue n B) (blockRoot B e) a = true := by
  have hz : (absNodeValue n B).sigma.blocks.zip (absNodeValue n B).metadata =
      (List.range (blockCount B)).map fun i =>
        ((blockRoot B i, blockParent B i, blockChain n B i), blockMetadata n B i) := by
    show ((List.range (blockCount B)).map _).zip ((List.range (blockCount B)).map _) = _
    rw [List.zip_map']
  have ht : (absNodeValue n B).sigma.tree = tree B := tree_absValue n B
  unfold onChainValue CarriedAt
  rw [hz, ht, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, (carriedIn_iff hI hj h).1 h2⟩
  · rintro ⟨_, hx, hb⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    have hj' := List.mem_range.1 hj
    exact ⟨j, hj', hb.1, (carriedIn_iff hI hj' h).2 hb.2⟩

private theorem filter_filterMap {α β : Type} {f : α → Option β} {p : β → Bool} {q : α → Bool} :
    ∀ l : List α, (∀ i ∈ l, ∀ a, f i = some a → p a = q i) →
      (l.filterMap f).filter p = (l.filter q).filterMap f
  | [], _ => rfl
  | i :: l, h => by
    have ih := filter_filterMap l fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases hf : f i with
    | none =>
      rw [List.filterMap_cons_none hf, ih]
      cases hq : q i with
      | true => rw [List.filter_cons_of_pos hq, List.filterMap_cons_none hf]
      | false => rw [List.filter_cons_of_neg (by rw [hq]; decide)]
    | some a =>
      have e := h i List.mem_cons_self a hf
      rw [List.filterMap_cons_some hf]
      cases hq : q i with
      | true =>
        rw [List.filter_cons_of_pos hq, List.filterMap_cons_some hf,
          List.filter_cons_of_pos (e.trans hq), ih]
      | false =>
        rw [List.filter_cons_of_neg (p := q) (by rw [hq]; decide),
          List.filter_cons_of_neg (p := p) (by rw [e, hq]; decide), ih]

/-- Items that all have an abstract value. -/
private theorem absItems?_of_all : ∀ l : List Item, (∀ w ∈ l, w.val.toNat < n) →
    absItems? n l = some (l.filterMap (absItem? n)) ∧ (l.filterMap (absItem? n)).length = l.length
  | [], _ => ⟨rfl, rfl⟩
  | w :: l, h => by
    obtain ⟨h1, h2⟩ := absItems?_of_all l fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨a, ha⟩ := absItem?_of_lt (h w List.mem_cons_self)
    rw [List.filterMap_cons_some ha]
    refine ⟨?_, by rw [List.length_cons, List.length_cons, h2]⟩
    simp only [absItems?, ha, h1]

/-- The items of the attestations that are taken have abstract values. -/
private theorem pick_items (hI : InvNode n B) (x : BitVec 64) :
    absItems? n ((pick x (attCount B)).map (attItem B)) =
        some ((pick x (attCount B)).filterMap fun i => absItem? n (attItem B i)) ∧
      ((pick x (attCount B)).filterMap fun i => absItem? n (attItem B i)).length =
        (pick x (attCount B)).length := by
  have h := absItems?_of_all (n := n) ((pick x (attCount B)).map (attItem B)) fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    exact (hI.sigma.items i (List.mem_range.1 (List.mem_filter.1 hi).1)).1
  rw [List.filterMap_map, List.length_map] at h
  exact h

/-- **The attestations taken are those of a proposal**, for a parent the concrete state has. -/
theorem TakenSet.value (hI : InvNode n B) {h x : BitVec 64} (he : indexOf B h < blockCount B)
    (hx : TakenSet B (indexOf B h) x) :
    ∃ l, proposalAttsValue (absNodeValue n B) h.toNat = some l ∧
      l.length = (pick x (attCount B)).length ∧
      absItems? n ((pick x (attCount B)).map (attItem B)) = some l := by
  have hw := hI.sigma.parentsFirst
  have hac : attCount B ≤ 16 := hI.sigma.attCount_le
  have hroot : blockRoot B (indexOf B h) = h.toNat := by
    rcases indexTo_spec B h (blockCount B) with ⟨h1, -⟩ | ⟨-, h2⟩
    · have e : indexOf B h = 16 := h1
      have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
      omega
    · exact congrArg BitVec.toNat h2
  obtain ⟨p1, p2⟩ := pick_items hI x
  refine ⟨_, ?_, p2, p1⟩
  unfold proposalAttsValue
  have hfind : (absNodeValue n B).sigma.blocks.find? (fun e => e.1 == h.toNat) =
      some (blockRoot B (indexOf B h), blockParent B (indexOf B h),
        blockChain n B (indexOf B h)) := by
    cases hf : (absNodeValue n B).sigma.blocks.find? (fun e => e.1 == h.toNat) with
    | none =>
      exact absurd (beq_iff_eq.2 hroot) (List.find?_eq_none.1 hf _
        (List.mem_map.2 ⟨_, List.mem_range.2 he, rfl⟩))
    | some y =>
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      have hq := List.find?_some hf
      have hb : blockRoot B i = h.toNat := beq_iff_eq.1 hq
      rw [blockRoot_inj' hw (List.mem_range.1 hi) he (hb.trans hroot.symm)]
  rw [hfind]
  refine congrArg some ?_
  show ((List.range (attCount B)).filterMap fun i => absItem? n (attItem B i)).filter _ = _
  refine filter_filterMap _ fun i hi a ha => ?_
  have hi' := List.mem_range.1 hi
  rw [Bool.eq_iff_iff, hx i (by omega), Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, ← hroot, ← carriedAt_iff hI ha, ← validAt_iff ha]
  exact ⟨fun h => ⟨hi', h⟩, fun h => h.2⟩

/-- No block has the root: there is no proposal. -/
theorem proposal_none {h : BitVec 64} (he : indexOf B h = 16) (hc : blockCount B ≤ 16) :
    proposalAttsValue (absNodeValue n B) h.toNat = none := by
  unfold proposalAttsValue
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro y hy hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hi' := List.mem_range.1 hi
  rcases indexTo_spec B h (blockCount B) with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2 i hi' (BitVec.eq_of_toNat_eq (beq_iff_eq.1 hb))
  · have : indexOf B h < blockCount B := h1
    omega

/-- **The quadwords written are the block of a proposal.** -/
theorem BlockOut.value {W : List UInt8} {d h s v x : BitVec 64} (hW : BlockOut B W d h s v x)
    (hv : v.toNat < n) (hl : (pick x (attCount B)).length ≤ 8) {l : List (FG.Att n)}
    (hp : absItems? n ((pick x (attCount B)).map (attItem B)) = some l) :
    absArg n W = some ⟨d.toNat, some h.toNat, s.toNat, ⟨v.toNat, hv⟩, l⟩ := by
  have hc : argCount W = (pick x (attCount B)).length := hW.count
  have hi : argItems W = (pick x (attCount B)).map (attItem B) := by
    unfold argItems
    rw [hc, Nat.min_eq_left (show _ ≤ blockAttCapacity from hl)]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    rw [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    exact hW.items j h1
  have hpr : argProposer W = v.toNat := congrArg BitVec.toNat hW.proposer
  have hpa : argParent W = some h.toNat := by
    unfold argParent
    rw [hW.hasParent, hW.parent]; exact ite_eq_right (by decide)
  unfold absArg
  rw [dite_eq_left (by rw [hpr]; exact hv), hi, hp]
  simp only [Option.map_some, Option.some.injEq, BlockArg.mk.injEq, Fin.mk.injEq]
  exact ⟨congrArg BitVec.toNat hW.root, hpa, congrArg BitVec.toNat hW.slot, hpr, trivial⟩

end

end GoldilocksAsm
