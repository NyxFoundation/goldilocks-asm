module

public import GoldilocksAsm.Common.Ac.Head
public import GoldilocksAsm.Common.Ac.BasicSpec

/-! # The views, the unlocking and the fork choice agree with the abstract specification

`Common/Ac/Head.lean` gives the views, the unlocking and the fork choice a form that runs on the
abstract value of a concrete state with all its parts. This file proves that each agrees with the
definition of the abstract specification, for the frame of a store and an AC state the value is in
the abstraction relation with: the view of the votes of a slot (`voteView_eq`), the equivocators
(`equivocators_iff`), the opponents and where the unlocking moves a lock (`opponents_iff`,
`unlockTarget_root`), the unlocking (`unlock_iff`), the anchor (`anchor_root`), the head score and
the eligibility (`headScore_eq`, `headEligible_iff`), the best block of a set (`best_root`), and the
walk (`ghost_root`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- Each pair of two lists in a relation, as they are zipped, is in the relation. -/
private theorem zip_rel {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁.zip l₂, R x.1 x.2
  | _, _, .nil, _, hx => nomatch hx
  | _, _, .cons h t, x, hx => by
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact h
    · exact zip_rel t x hx

/-- Each element of the first of two lists in a relation is zipped with one of the second. -/
private theorem zip_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂
  | _, _, .nil, _, ha => nomatch ha
  | _, _, .cons (b := b) _ t, a, ha => by
    rcases List.mem_cons.1 ha with e | ha
    · exact ⟨b, by rw [e]; exact List.mem_cons_self⟩
    · obtain ⟨b', hb'⟩ := zip_left t a ha
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩

/-- The number of the elements of a list, as a set, is the length of the list without its
repeats. -/
theorem ncard_list {α : Type} [DecidableEq α] (l : List α) :
    ({i | i ∈ l} : Set α).ncard = l.dedup.length := by
  have h : ({i | i ∈ l} : Set α) = ↑l.toFinset := by
    ext i
    rw [Finset.mem_coe, List.mem_toFinset]
    rfl
  rw [h, Set.ncard_coe_finset, List.card_toFinset]

/-- **The equivocators.** The equivocators of the votes of a list are those `equivocatorsValue`
lists. -/
theorem equivocators_iff {n : Nat} (l : List (AC.Vote n)) (i : Fin n) :
    i ∈ AC.equivocators {x | x ∈ l} ↔ i ∈ equivocatorsValue l := by
  unfold AC.equivocators equivocatorsValue
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, hy, hne, hxi, hyi⟩
    exact ⟨x, ⟨hx, y, hy, fun e => hne e.symm, by rw [hyi, hxi]⟩, hxi⟩
  · rintro ⟨x, ⟨hx, y, hy, hne, hval⟩, hxi⟩
    exact ⟨x, hx, y, hy, fun e => hne e.symm, hxi, by rw [hval, hxi]⟩

section Head

variable {sp : AC.ACParams} {v : AbsNodeValue sp.n}
  {st : Store sp.toParams (AC.Payload sp.n)} {A : AC.ACState sp.n}

/-! ## The views -/

/-- For a block of the tree of the frame, `metaOf` finds its metadata: its `slot`, and the time it
was received. -/
theorem metaOf_frame (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hA : AbsAC v A) {X : NodeBlock sp.toParams (AC.Payload sp.n)}
    (hX : X ∈ (Store.toFrame st).tree) :
    ∃ f, metaOf v X.root = some f ∧ X.slot = f.slot ∧ A.blockStamp X.root = f.stamp := by
  have hin : inFrame v.sigma X.root = true := ((mem_frame hv hw).1 hX).2
  have hb : st.blocks X.root = some X := hX.1
  obtain ⟨e, he, her⟩ := (mem_tree v.sigma X.root).1 (List.mem_map.2 (frame_root_mem hv hX))
  obtain ⟨f0, hf0⟩ := zip_left hA.stamps e he
  unfold metaOf
  rw [ite_eq_left hin]
  cases hfind : (v.sigma.blocks.zip v.metadata).find? (fun x => x.1.1 == X.root) with
  | none => exact absurd (beq_iff_eq.2 her) (List.find?_eq_none.1 hfind (e, f0) hf0)
  | some x =>
    have hx := List.mem_of_find?_eq_some hfind
    have hp : x.1.1 = X.root := by
      have h := List.find?_some hfind
      exact beq_iff_eq.1 h
    refine ⟨x.2, rfl, ?_, ?_⟩
    · exact ((zip_rel hI x hx) X (by rw [hp]; exact hb)).1
    · rw [← hp]; exact zip_rel hA.stamps x hx

/-- **The resolution time.** The resolution time of a vote is what `resolutionValue` computes
with a pool that gives the time the vote was accepted. -/
theorem resolution_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hA : AbsAC v A) {entries : List (AC.Vote sp.n × Time)} {x : AC.Vote sp.n}
    (hst : A.voteStamp x = voteStampValue entries x) :
    AC.resolutionTime A (Store.toFrame st) x = resolutionValue v entries x := by
  unfold AC.resolutionTime resolutionValue AC.lookup
  by_cases hin : AC.InTree (Store.toFrame st) x.head
  · rw [dite_eq_left hin]
    obtain ⟨hY, hr⟩ := hin.choose_spec
    obtain ⟨f, hf, hslot, hstamp⟩ := metaOf_frame hv hw hI hA hY
    rw [hr] at hf hstamp
    rw [hf]
    dsimp only
    rw [hslot, hst, hstamp]
  · rw [dite_eq_right hin]
    have hno : ¬ inFrame v.sigma x.head = true := by
      intro h
      obtain ⟨X, hX, hXr⟩ := frame_of_root hv hw h
      exact hin ⟨X, hX, hXr⟩
    unfold metaOf
    rw [ite_eq_right hno]

/-- **The view of the votes of a slot.** For a pool whose votes are those of the slot `j` and
give the times the votes were accepted, the view of the slot `j` is what `voteViewValue` computes,
with the order. -/
theorem voteView_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hA : AbsAC v A) {entries : List (AC.Vote sp.n × Time)} {j : Int} {cutoff : AC.ETime}
    (hp : A.poolAt j = entries.map Prod.fst)
    (hst : ∀ x ∈ entries.map Prod.fst, A.voteStamp x = voteStampValue entries x) :
    AC.voteViewList A (Store.toFrame st) j cutoff = voteViewValue v entries cutoff := by
  have key : ∀ (l : List (AC.Vote sp.n)) (p q p' q' : AC.Vote sp.n → Bool),
      (∀ x ∈ l, p x = q x) → (∀ x ∈ l, p' x = q' x) →
      (l.filter p, (l.filter p).filter p') = (l.filter q, (l.filter q).filter q') := by
    intro l p q p' q' h h'
    rw [List.filter_congr h]
    exact congrArg _ (List.filter_congr fun x hx => h' x (List.mem_filter.1 hx).1)
  unfold AC.voteViewList voteViewValue
  rw [hp]
  exact key _ _ _ _ _ (fun x hx => decide_eq_decide.2 (by rw [hst x hx]))
    (fun x hx => decide_eq_decide.2 (by rw [resolution_eq hv hw hI hA (hst x hx)]))

/-! ## The unlocking -/

/-- **The opponents.** The opponents of a block of the tree of the frame are those
`opponentsValue` lists for its root. -/
theorem opponents_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree)
    (i : Fin sp.n) :
    i ∈ AC.opponents sp (Store.toFrame st) (AC.View.ofLists V) j X ↔
      i ∈ opponentsValue v V j X.root := by
  unfold AC.opponents opponentsValue
  rw [List.mem_append, ← equivocators_iff, Set.mem_union]
  refine or_congr Iff.rfl ?_
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · rintro ⟨x, hx, hxi, hslot, H, hH, hHr, hnc⟩
    refine ⟨x, ⟨hx, ⟨hslot, by rw [← hHr]; exact ((mem_frame hv hw).1 hH).2⟩, ?_, ?_⟩, hxi⟩
    · rw [← hHr, Bool.eq_false_iff]
      exact fun h => hnc (.inl ((frame_anc_iff hv hw hH hX).2 h))
    · rw [← hHr, Bool.eq_false_iff]
      exact fun h => hnc (.inr ((frame_anc_iff hv hw hX hH).2 h))
  · rintro ⟨x, ⟨hx, ⟨hslot, hin⟩, h1, h2⟩, hxi⟩
    obtain ⟨H, hH, hHr⟩ := frame_of_root hv hw hin
    refine ⟨x, hx, hxi, hslot, H, hH, hHr, ?_⟩
    rw [← hHr] at h1 h2
    rintro (h | h)
    · exact absurd ((frame_anc_iff hv hw hH hX).1 h) (Bool.eq_false_iff.1 h1)
    · exact absurd ((frame_anc_iff hv hw hX hH).1 h) (Bool.eq_false_iff.1 h2)

/-- The number of the opponents of a block of the tree of the frame. -/
theorem opponents_ncard (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    (AC.opponents sp (Store.toFrame st) (AC.View.ofLists V) j X).ncard =
      (opponentsValue v V j X.root).dedup.length := by
  rw [← ncard_list]
  congr 1
  ext i
  exact opponents_iff hv hw V j hX i

/-- **Where the unlocking moves a lock.** For a block of the tree of the frame, the block the
unlocking moves a lock on it to is in that tree, and its root is what `unlockTargetValue`
computes. -/
theorem unlockTarget_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    AC.unlockTarget sp (Store.toFrame st) (AC.View.ofLists V) j X ∈ (Store.toFrame st).tree ∧
      (AC.unlockTarget sp (Store.toFrame st) (AC.View.ofLists V) j X).root =
        unlockTargetValue sp v V j X.root := by
  have hd := deepest_root hv hw
    (R := (v.sigma.tree.map Prod.fst).filter fun r =>
      inFrame v.sigma r && anc v.sigma.tree r X.root &&
        decide (2 * (opponentsValue v V j r).dedup.length < sp.committeeSize))
    (S := {B' | B' ∈ (Store.toFrame st).tree ∧ (Store.toFrame st).Anc B' X ∧
      2 * (AC.opponents sp (Store.toFrame st) (AC.View.ofLists V) j B').ncard <
        sp.committeeSize})
    (fun r hr => by
      have h := (List.mem_filter.1 hr).2
      simp only [Bool.and_eq_true] at h
      exact h.1.1)
    (fun Y => by
      show (_ ∧ _) ↔ _
      refine and_congr_right fun hY => ?_
      rw [List.mem_filter, frame_anc_iff hv hw hY hX, opponents_ncard hv hw V j hY]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => ⟨List.mem_map.2 (frame_root_mem hv hY),
          ⟨((mem_frame hv hw).1 hY).2, h.1⟩, h.2⟩,
        fun h => ⟨h.2.1.2, h.2.2⟩⟩)
  unfold AC.unlockTarget unlockTargetValue
  rw [← hd.2]
  cases hc : AC.deepest (Store.toFrame st)
      {B' | B' ∈ (Store.toFrame st).tree ∧ (Store.toFrame st).Anc B' X ∧
        2 * (AC.opponents sp (Store.toFrame st) (AC.View.ofLists V) j B').ncard <
          sp.committeeSize} with
  | none => exact ⟨frame_F hv, hv.2.2.2.1.1.symm⟩
  | some Y => exact ⟨hd.1 Y hc, rfl⟩

/-- **The unlocking.** At a time of the slot `s`, the locks after the unlocking of the locks
`locks` against the votes of the slot `j` of a view are those `unlockValue` computes. -/
theorem unlock_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {locks : List AC.Lock} {t : Time} {s : Nat} (hs : sp.slot t = s) (j : Int)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (l' : AC.Lock) :
    l' ∈ AC.unlock sp {l | l ∈ locks} (Store.toFrame st) t j (AC.View.ofLists V) ↔
      l' ∈ unlockValue sp v locks s j V := by
  unfold AC.unlock unlockValue
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, X, hX, hr, rfl⟩
    refine ⟨l, (liveLocks_iff hv hw hs l).1 hl, ?_⟩
    rw [← hr, (unlockTarget_root hv hw V j hX).2]
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨X, hX, hr⟩ := frame_of_root hv hw (liveLocksValue_inFrame hv hw hl)
    refine ⟨l, (liveLocks_iff hv hw hs l).2 hl, X, hX, hr, ?_⟩
    rw [← hr, (unlockTarget_root hv hw V j hX).2]

/-- **The anchor.** At a time of the slot `s`, the anchor of an AC state whose locks are those
of the list `locks` is in the tree of the frame, and its root is what `anchorValue` computes. -/
theorem anchor_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {locks : List AC.Lock} {t : Time} {s : Nat} (hs : sp.slot t = s) {A' : AC.ACState sp.n}
    (hL : A'.locks = {l | l ∈ locks}) :
    AC.getAnchor sp A' (Store.toFrame st) t ∈ (Store.toFrame st).tree ∧
      (AC.getAnchor sp A' (Store.toFrame st) t).root = anchorValue v.sigma locks s := by
  have hlive : ∀ l', l' ∈ AC.liveLocks sp A'.locks (Store.toFrame st) t ↔
      l' ∈ liveLocksValue v.sigma locks s := by
    intro l'
    rw [hL]
    exact liveLocks_iff hv hw hs l'
  have hhigh := deepest_root hv hw
    (R := (liveLocksValue v.sigma locks s).map fun l => l.block)
    (S := AC.liveLockBlocks sp A'.locks (Store.toFrame st) t)
    (fun r hr => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact liveLocksValue_inFrame hv hw hl)
    (fun X => by
      show (_ ∧ _) ↔ _
      refine and_congr_right fun _ => ?_
      rw [List.mem_map]
      exact ⟨fun ⟨l, hl, hb⟩ => ⟨l, (hlive l).1 hl, hb⟩,
        fun ⟨l, hl, hb⟩ => ⟨l, (hlive l).2 hl, hb⟩⟩)
  unfold AC.getAnchor AC.highestLiveLock anchorValue
  rw [← hhigh.2]
  cases hd : AC.deepest (Store.toFrame st)
      (AC.liveLockBlocks sp A'.locks (Store.toFrame st) t) with
  | none => exact ⟨frame_F hv, hv.2.2.2.1.1.symm⟩
  | some X => exact ⟨hhigh.1 X hd, rfl⟩

/-! ## The fork choice -/

/-- **The supporters.** The supporters of a block of the tree of the frame are those
`supportersValue` lists for its root. -/
theorem supporters_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree)
    (i : Fin sp.n) :
    i ∈ AC.supporters (Store.toFrame st) (AC.View.ofLists V) j X ↔
      i ∈ supportersValue v V j X.root := by
  unfold AC.supporters supportersValue AC.AncR
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hne, x, hx, hxi, hslot, R, hR, hRr, hanc⟩
    refine ⟨x, ⟨hx, ⟨⟨?_, hslot⟩, by rw [← hRr]; exact ((mem_frame hv hw).1 hR).2⟩,
      by rw [← hRr]; exact (frame_anc_iff hv hw hX hR).1 hanc⟩, hxi⟩
    rw [hxi]
    exact fun h => hne ((equivocators_iff _ _).2 h)
  · rintro ⟨x, ⟨hx, ⟨⟨hne, hslot⟩, hin⟩, hanc⟩, hxi⟩
    obtain ⟨R, hR, hRr⟩ := frame_of_root hv hw hin
    refine ⟨?_, x, hx, hxi, hslot, R, hR, hRr,
      (frame_anc_iff hv hw hX hR).2 (by rw [hRr]; exact hanc)⟩
    rw [← hxi]
    exact fun h => hne ((equivocators_iff _ _).1 h)

/-- **The head score.** The head score of a block of the tree of the frame is what
`headScoreValue` computes for its root. -/
theorem headScore_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j X = headScoreValue v V j X.root := by
  unfold AC.headScore headScoreValue
  rw [← ncard_list, ← ncard_list]
  congr 1
  · congr 1
    ext i
    exact equivocators_iff _ i
  · congr 1
    ext i
    exact supporters_iff hv hw V j hX i

/-- The number of the voters of a view. -/
theorem voters_ncard {n : Nat} (V : List (AC.Vote n) × List (AC.Vote n)) :
    (AC.voters (AC.View.ofLists V).votes).ncard = (V.1.map fun x => x.val).dedup.length := by
  rw [← ncard_list]
  congr 1
  ext i
  unfold AC.voters AC.View.ofLists
  simp only [Set.mem_ofPred_eq, List.mem_map]

/-- The `parent` the tree of the value gives for the root of a block of the tree of the frame is
the `parent` of the block. -/
theorem tree_parent (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree)
    {e : Nat × Option Nat} (he : e ∈ v.sigma.tree) (her : e.1 = X.root) : e.2 = X.parent := by
  have hF := toFrameExecutable_absValue hv hw
  have hin : inFrame v.sigma e.1 = true := by rw [her]; exact ((mem_frame hv hw).1 hX).2
  obtain ⟨Y, hY, hYr, hYp⟩ := (hF.tree e.1 e.2).1 (List.mem_filter.2 ⟨he, hin⟩)
  rw [← hYp, frame_root_inj hY hX (hYr.trans her)]

/-- **The eligibility.** At a time of the slot `s`, a walk may go to a block of the tree of the
frame exactly when `headEligibleValue` says so of its root and its parent. -/
theorem headEligible_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hI : AbsMeta v st) (hA : AbsAC v A) (V : List (AC.Vote sp.n) × List (AC.Vote sp.n))
    (j : Int) {t : Time} {s : Nat} (hs : sp.slot t = s)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree)
    {e : Nat × Option Nat} (he : e ∈ v.sigma.tree) (her : e.1 = X.root) :
    AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j X ↔
      headEligibleValue v V j s e = true := by
  have hF := toFrameExecutable_absValue hv hw
  have hpar : e.2 = X.parent := tree_parent hv hw hX he her
  obtain ⟨f, hf, hslot, -⟩ := metaOf_frame hv hw hI hA hX
  unfold AC.headEligible headEligibleValue
  rw [Bool.or_eq_true, Bool.or_eq_true, or_assoc, her, hf, hpar]
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, List.any_eq_true]
    refine not_congr ⟨fun ⟨W, hW, hp⟩ => ⟨W.root, (hF.viableHeads _).2 ⟨W, hW, rfl⟩,
      by rw [hp]; exact beq_self_eq_true _⟩, fun ⟨w, hw', hp⟩ => ?_⟩
    obtain ⟨W, hW, rfl⟩ := (hF.viableHeads w).1 hw'
    exact ⟨W, hW, beq_iff_eq.1 hp⟩
  · show _ ↔ (some f.slot == some s) = true
    rw [beq_iff_eq, Option.some.injEq, hs, hslot]
  · rw [decide_eq_true_eq, voters_ncard, headScore_eq hv hw V j hX]

/-- **The best block.** For a score on the blocks that a score on the roots computes, roots `R`
of blocks of the tree of the frame and the set `S` of the blocks of that tree with a root in `R`:
the best block of `S`, if there is one, is in the tree of the frame and its root is what
`bestValue` finds in `R`; and when there is none, `bestValue` finds none. -/
theorem best_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {sc : NodeBlock sp.toParams (AC.Payload sp.n) → Nat} {score : Nat → Nat}
    (hsc : ∀ X ∈ (Store.toFrame st).tree, sc X = score X.root) {R : List Nat}
    (hR : ∀ r ∈ R, inFrame v.sigma r = true)
    {S : Set (NodeBlock sp.toParams (AC.Payload sp.n))}
    (hS : ∀ X, X ∈ S ↔ X ∈ (Store.toFrame st).tree ∧ X.root ∈ R) :
    (∀ h : ∃ C, AC.IsBest sp sc S C,
      h.choose ∈ (Store.toFrame st).tree ∧ bestValue score R = some h.choose.root) ∧
      ((¬ ∃ C, AC.IsBest sp sc S C) → bestValue score R = none) := by
  let Pv : Nat → Prop := fun b => b ∈ R ∧ ∀ c ∈ R,
    (c = b ∨ score c < score b) ∨ (score c = score b ∧ b < c)
  have hD : ∀ X, AC.IsBest sp sc S X ↔ X ∈ (Store.toFrame st).tree ∧ Pv X.root := by
    intro X
    constructor
    · rintro ⟨hXS, hall⟩
      obtain ⟨hXm, hXR⟩ := (hS X).1 hXS
      refine ⟨hXm, hXR, fun c hc => ?_⟩
      obtain ⟨C, hC, rfl⟩ := frame_of_root hv hw (hR c hc)
      by_cases e : C = X
      · exact .inl (.inl (by rw [e]))
      · have h := hall C ((hS C).2 ⟨hC, hc⟩) e
        rw [hsc C hC, hsc X hXm] at h
        rcases h with h | h
        · exact .inl (.inr h)
        · exact .inr h
    · rintro ⟨hXm, hXR, hall⟩
      refine ⟨(hS X).2 ⟨hXm, hXR⟩, fun C hC e => ?_⟩
      obtain ⟨hCm, hCR⟩ := (hS C).1 hC
      rw [hsc C hCm, hsc X hXm]
      rcases hall _ hCR with (h | h) | h
      · exact absurd (frame_root_inj hCm hXm h) e
      · exact .inl h
      · exact .inr h
  have hpred : ∀ b, (R.all fun c =>
      c == b || decide (score c < score b) || (score c == score b && decide (b < c))) = true ↔
      ∀ c ∈ R, (c = b ∨ score c < score b) ∨ (score c = score b ∧ b < c) := by
    intro b
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
  have hsome : ∀ b, bestValue score R = some b → Pv b := by
    intro b h
    unfold bestValue at h
    have hq := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, (hpred b).1 hq⟩
  have hnone : bestValue score R = none → ∀ b, ¬ Pv b := by
    intro h b hb
    unfold bestValue at h
    exact List.find?_eq_none.1 h b hb.1 ((hpred b).2 hb.2)
  have huniq : ∀ b b', Pv b → Pv b' → b = b' := by
    intro b b' hb hb'
    have h1 := hb.2 b' hb'.1
    have h2 := hb'.2 b hb.1
    omega
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := (hD _).1 h.choose_spec
    refine ⟨hc.1, ?_⟩
    cases hf : bestValue score R with
    | none => exact absurd hc.2 (hnone hf _)
    | some b => exact congrArg some (huniq _ _ (hsome b hf) hc.2)
  · cases hf : bestValue score R with
    | none => rfl
    | some b =>
      have hp := hsome b hf
      obtain ⟨X, hX, rfl⟩ := frame_of_root hv hw (hR b hp.1)
      exact absurd ⟨X, (hD X).2 ⟨hX, hp⟩⟩ h

/-- The number of the blocks of the tree of the frame is the length of the tree of the frame on
abstract values. -/
theorem frame_ncard (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) :
    (Store.toFrame st).tree.ncard = (toFrameExecutable v.sigma).tree.length := by
  have hset : (fun A : NodeBlock sp.toParams (AC.Payload sp.n) => A.root) ''
      (Store.toFrame st).tree =
      ↑((v.sigma.tree.filter fun e => inFrame v.sigma e.1).map Prod.fst).toFinset := by
    ext r
    simp only [Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨e, he, her⟩ := frame_root_mem hv hX
      exact ⟨e, ⟨he, by rw [her]; exact ((mem_frame hv hw).1 hX).2⟩, her⟩
    · rintro ⟨e, ⟨-, h1⟩, rfl⟩
      obtain ⟨X, hX, hr⟩ := frame_of_root hv hw h1
      exact ⟨X, hX, hr⟩
  have hinj : Set.InjOn (fun A : NodeBlock sp.toParams (AC.Payload sp.n) => A.root)
      (Store.toFrame st).tree := fun X hX C hC e => frame_root_inj hX hC e
  rw [← hinj.ncard_image, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((roots_nodup _ hw).sublist (List.filter_sublist.map _)),
    List.length_map]
  rfl

/-- **The walk.** At a time of the slot `s`, the walk of the viable tree of the whole tree of the
frame from a block of that tree, with the head score and the eligibility of a view, ends at a
block of the tree, and its root is what `ghostValue` computes from the root of the block. -/
theorem ghost_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hA : AbsAC v A) (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int) {t : Time}
    {s : Nat} (hs : sp.slot t = s) :
    ∀ (fuel : Nat) (X : NodeBlock sp.toParams (AC.Payload sp.n)),
      X ∈ (Store.toFrame st).tree →
      AC.ghost sp ((Store.toFrame st).viableTree (Store.toFrame st).tree)
          (AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
          (AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j) fuel X ∈
        (Store.toFrame st).tree ∧
      (AC.ghost sp ((Store.toFrame st).viableTree (Store.toFrame st).tree)
          (AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
          (AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j) fuel X).root =
        ghostValue
          (fun h => (v.sigma.tree.filter fun e =>
            inViableTree v.sigma e.1 && e.2 == some h && headEligibleValue v V j s e).map
              Prod.fst)
          (headScoreValue v V j) fuel X.root
  | 0, X, hX => ⟨hX, rfl⟩
  | fuel + 1, X, hX => by
    have hb := best_root hv hw
      (sc := AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
      (score := headScoreValue v V j) (fun Y hY => headScore_eq hv hw V j hY)
      (R := (v.sigma.tree.filter fun e =>
        inViableTree v.sigma e.1 && e.2 == some X.root && headEligibleValue v V j s e).map
          Prod.fst)
      (S := {B | B ∈ (Store.toFrame st).viableTree (Store.toFrame st).tree ∧
        B.parent = some X.root ∧
        AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j B})
      (fun r hr => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        have hc := (List.mem_filter.1 he).2
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        have h := hc.1.1
        unfold inViableTree at h
        rw [Bool.and_eq_true] at h
        exact h.1)
      (fun Y => by
        show (_ ∧ _ ∧ _) ↔ _
        constructor
        · rintro ⟨hYv, hYp, hYe⟩
          have hY : Y ∈ (Store.toFrame st).tree := hYv.1
          obtain ⟨e, he, her⟩ := frame_root_mem hv hY
          refine ⟨hY, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, her⟩⟩
          rw [Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨by rw [her]; exact (viableTree_iff hv hw hY).1 hYv, ?_⟩,
            (headEligible_iff hv hw hI hA V j hs hY he her).1 hYe⟩
          rw [tree_parent hv hw hY he her, hYp]
          exact beq_self_eq_true _
        · rintro ⟨hY, hYR⟩
          obtain ⟨e, he, her⟩ := List.mem_map.1 hYR
          obtain ⟨he, hc⟩ := List.mem_filter.1 he
          rw [Bool.and_eq_true, Bool.and_eq_true] at hc
          refine ⟨(viableTree_iff hv hw hY).2 (by rw [← her]; exact hc.1.1), ?_,
            (headEligible_iff hv hw hI hA V j hs hY he her).2 hc.2⟩
          rw [← tree_parent hv hw hY he her]
          exact beq_iff_eq.1 hc.1.2)
    rw [AC.ghost, ghostValue]
    by_cases hex : ∃ C, AC.IsBest sp
        (AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
        {B | B ∈ (Store.toFrame st).viableTree (Store.toFrame st).tree ∧
          B.parent = some X.root ∧
          AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j B} C
    · obtain ⟨hC, hbest⟩ := hb.1 hex
      rw [dite_eq_left hex, hbest]
      exact ghost_root hv hw hI hA V j hs fuel _ hC
    · rw [dite_eq_right hex, hb.2 hex]
      exact ⟨hX, rfl⟩

end Head

end GoldilocksAsm
