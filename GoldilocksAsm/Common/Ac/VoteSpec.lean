module

public import GoldilocksAsm.Common.Ac.Vote
public import GoldilocksAsm.Common.Ac.HeadSpec

/-! # The voting transition and the optimistic confirmation agree with the abstract specification

`Common/Ac/Vote.lean` gives the voting transition `try_vote` and the optimistic confirmation a form
that runs on the abstract value of a concrete state with all its parts. This file proves that each
agrees with the definition of the abstract specification, for the frame of a store and an AC state
the value is in the abstraction relation with: the merged view (`mergedView_eq`), the vote domain
and its viable tree (`voteDomain_iff`, `viableIn_iff`), the walk of the viable tree of a domain
(`ghostIn_root`), the veto of the highest live lock (`conflicts_iff`), the expiry of a new fast lock
(`fastExpiry_eq`), the optimistic confirmation (`AbsAC.optimistic`), the admission of the own vote
(`AbsAC.admitOwn`), and the voting transition (`castVote_abs`, `tryVote_abs`). It also says what the
voting transition does not write (`SameFields`). Nothing here depends on the machine. -/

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

section Vote

variable {sp : AC.ACParams} {v : AbsNodeValue sp.n}
  {st : Store sp.toParams (AC.Payload sp.n)} {A : AC.ACState sp.n}

/-! ## The metadata of the blocks of the frame -/

/-- For a block of the tree of the frame, `metaOf` finds its metadata: one of those of the value,
with the `slot` of the block, the time it was received, its declared head votes, and those of them
that are in its support. -/
theorem meta_frame (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hT : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    ∃ f, metaOf v X.root = some f ∧ f ∈ v.metadata ∧ X.slot = f.slot ∧
      A.blockStamp X.root = f.stamp ∧ (∀ x, x ∈ X.acPayload.1 ↔ ∃ b, (x, b) ∈ f.declared) ∧
      ∀ x, x ∈ X.acPayload.2 ∧ x ∈ X.acPayload.1 ↔ (x, true) ∈ f.declared := by
  have hin : inFrame v.sigma X.root = true := ((mem_frame hv hw).1 hX).2
  have hb : st.blocks X.root = some X := hX.1
  obtain ⟨e, he, her⟩ := (mem_tree v.sigma X.root).1 (List.mem_map.2 (frame_root_mem hv hX))
  obtain ⟨f0, hf0⟩ := zip_left hT e he
  unfold metaOf
  rw [ite_eq_left hin]
  cases hfind : (v.sigma.blocks.zip v.metadata).find? (fun x => x.1.1 == X.root) with
  | none => exact absurd (beq_iff_eq.2 her) (List.find?_eq_none.1 hfind (e, f0) hf0)
  | some x =>
    have hx := List.mem_of_find?_eq_some hfind
    have hp : x.1.1 = X.root := by
      have h := List.find?_some hfind
      exact beq_iff_eq.1 h
    have hi := (zip_rel hI x hx) X (by rw [hp]; exact hb)
    refine ⟨x.2, rfl, (List.of_mem_zip (a := x.1) (b := x.2) hx).2, hi.1, ?_, hi.2.2.1,
      hi.2.2.2⟩
    rw [← hp]
    exact zip_rel hT x hx

/-- The metadata `metaOf` finds for a root is that of a block of the tree of the frame with that
root. -/
theorem meta_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hT : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata)
    {r : Nat} {f : BlockMetadata sp.n} (h : metaOf v r = some f) :
    ∃ X ∈ (Store.toFrame st).tree, X.root = r ∧ f ∈ v.metadata ∧ X.slot = f.slot ∧
      A.blockStamp r = f.stamp ∧ (∀ x, x ∈ X.acPayload.1 ↔ ∃ b, (x, b) ∈ f.declared) ∧
      ∀ x, x ∈ X.acPayload.2 ∧ x ∈ X.acPayload.1 ↔ (x, true) ∈ f.declared := by
  have hin : inFrame v.sigma r = true := by
    by_cases c : inFrame v.sigma r = true
    · exact c
    · unfold metaOf at h
      rw [ite_eq_right c] at h
      exact nomatch h
  obtain ⟨X, hX, rfl⟩ := frame_of_root hv hw hin
  obtain ⟨f', hf', h1, h2, h3, h4, h5⟩ := meta_frame hv hw hI hT hX
  rw [h] at hf'
  cases hf'
  exact ⟨X, hX, rfl, h1, h2, h3, h4, h5⟩

/-- When `metaOf` finds nothing for a root, the tree of the frame has no block with that root. -/
theorem meta_none (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hT : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata)
    {r : Nat} (h : metaOf v r = none) {X : NodeBlock sp.toParams (AC.Payload sp.n)}
    (hX : X ∈ (Store.toFrame st).tree) : X.root ≠ r := by
  rintro rfl
  obtain ⟨f, hf, -⟩ := meta_frame hv hw hI hT hX
  rw [h] at hf
  exact nomatch hf

/-! ## The merged view -/

/-- The pool of the slot `s − 1` of an AC state is the pool of the slot before of a value whose
current slot is `s`, and is empty when `s` is 0. -/
theorem poolAt_before (hA : AbsAC v A) {s : Nat} (hm : v.m = s) :
    A.poolAt ((s : Int) - 1) = (if s = 0 then [] else v.poolBefore).map Prod.fst := by
  unfold AC.ACState.poolAt
  by_cases h0 : s = 0
  · rw [ite_eq_left h0, ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right h0, ite_eq_right (by omega)]
    show (A.entries ((s : Int) - 1).toNat).map Prod.fst = _
    rw [show ((s : Int) - 1).toNat = v.m - 1 by omega, hA.poolBefore (by omega)]

/-- The time a vote of the pool of the slot `s − 1` was accepted is what `voteStampValue` reads in
the pool of the slot before of a value whose current slot is `s`. -/
theorem voteStamp_before (hA : AbsAC v A) {s : Nat} (hm : v.m = s)
    (hsl : ∀ x ∈ v.poolBefore, x.1.slot = s - 1) :
    ∀ x ∈ (if s = 0 then [] else v.poolBefore).map Prod.fst,
      A.voteStamp x = voteStampValue (if s = 0 then [] else v.poolBefore) x := by
  intro x hx
  by_cases h0 : s = 0
  · rw [ite_eq_left h0] at hx
    exact nomatch hx
  · rw [ite_eq_right h0] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    unfold AC.ACState.voteStamp voteStampValue
    rw [hsl y hy, show s - 1 = v.m - 1 by omega, hA.poolBefore (by omega)]

/-- **Whether a declared head vote should be counted.** For a declared head vote of the slot `s − 1`
and a value whose current slot is `s`, the vote should be counted exactly when `countedValue` says
so with the pool of the slot before. -/
theorem counted_iff (hA : AbsAC v A) {s : Nat} (hm : v.m = s) {x : AC.Vote sp.n}
    (hx : x.slot + 1 = s) :
    AC.ShouldCountDeclaredVote sp A x ↔
      countedValue (if s = 0 then [] else v.poolBefore) x = true := by
  have hp : A.poolAt ((x.slot : Nat) : Int) =
      (if s = 0 then [] else v.poolBefore).map Prod.fst := by
    rw [show ((x.slot : Nat) : Int) = (s : Int) - 1 by omega]
    exact poolAt_before hA hm
  unfold AC.ShouldCountDeclaredVote countedValue
  rw [hp, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← equivocators_iff]

/-- **The merged view.** For a value whose current slot is `s`, whose pool of the slot before holds
votes of the slot `s − 1`, and whose declared head votes are each of the slot before that of their
block, the merged view at the slot `s` is what `mergedViewValue` computes. -/
theorem mergedView_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hD : DeclSlots v) (hA : AbsAC v A) {s : Nat} (hm : v.m = s)
    (hsl : ∀ x ∈ v.poolBefore, x.1.slot = s - 1) :
    AC.mergedVoteView sp A (Store.toFrame st) s = AC.View.ofLists (mergedViewValue sp v s) := by
  have hview : AC.voteViewList A (Store.toFrame st) ((s : Int) - 1) (freezeValue sp s) =
      voteViewValue v (if s = 0 then [] else v.poolBefore) (freezeValue sp s) :=
    voteView_eq hv hw hI hA (poolAt_before hA hm) (voteStamp_before hA hm hsl)
  have key : ∀ (V W : AC.View sp.n), (∀ x, x ∈ V.votes ↔ x ∈ W.votes) →
      (∀ x, x ∈ V.support ↔ x ∈ W.support) → V = W := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    congr 1
    · exact Set.ext h1
    · exact Set.ext h2
  have hT := hA.stamps
  have hroot : ∀ {X : NodeBlock sp.toParams (AC.Payload sp.n)} {f : BlockMetadata sp.n},
      X ∈ (Store.toFrame st).tree → metaOf v X.root = some f → X.slot = f.slot → X.slot = s →
      X.root ∈ slotRoots v s := by
    intro X f hX hf hslot hXs
    refine List.mem_filter.2 ⟨List.mem_map.2 (frame_root_mem hv hX), ?_⟩
    rw [hf]
    show (some f.slot == some s) = true
    rw [beq_iff_eq, ← hslot, hXs]
  refine key _ _ (fun x => ?_) (fun x => ?_)
  · show (x ∈ (AC.voteViewList A (Store.toFrame st) ((s : Int) - 1) (freezeValue sp s)).1 ∨
        ∃ X ∈ (Store.toFrame st).tree, X.slot = s ∧ x ∈ X.acPayload.1 ∧
          AC.ShouldCountDeclaredVote sp A x) ↔ x ∈ (mergedViewValue sp v s).1
    unfold mergedViewValue
    dsimp only
    rw [hview, List.mem_append]
    refine or_congr Iff.rfl ⟨?_, fun h => ?_⟩
    · rintro ⟨X, hX, hXs, hxd, hc⟩
      obtain ⟨f, hf, hfm, hslot, -, hdecl, -⟩ := meta_frame hv hw hI hT hX
      obtain ⟨b, hb⟩ := (hdecl x).1 hxd
      have hxs : x.slot + 1 = s := by
        have h := hD f hfm (x, b) hb
        rw [← hslot, hXs] at h
        exact h
      refine List.mem_map.2 ⟨(x, b), List.mem_filter.2 ⟨List.mem_flatMap.2
        ⟨X.root, hroot hX hf hslot hXs, ?_⟩, (counted_iff hA hm hxs).1 hc⟩, rfl⟩
      rw [hf]
      exact hb
    · obtain ⟨⟨x', b⟩, hm', rfl⟩ := List.mem_map.1 h
      obtain ⟨hd, hc⟩ := List.mem_filter.1 hm'
      obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hd
      obtain ⟨-, hrs⟩ := List.mem_filter.1 hr
      cases hfo : metaOf v r with
      | none =>
        rw [hfo] at hxr
        exact absurd hxr List.not_mem_nil
      | some f =>
        rw [hfo] at hxr hrs
        obtain ⟨X, hX, -, hfm, hslot, -, hdecl, -⟩ := meta_root hv hw hI hT hfo
        have hfs : f.slot = s := Option.some.inj (beq_iff_eq.1 hrs)
        have hxs : x'.slot + 1 = s := by rw [← hfs]; exact hD f hfm (x', b) hxr
        exact ⟨X, hX, by rw [hslot, hfs], (hdecl x').2 ⟨b, hxr⟩, (counted_iff hA hm hxs).2 hc⟩
  · show (x ∈ (AC.voteViewList A (Store.toFrame st) ((s : Int) - 1) (freezeValue sp s)).2 ∨
        ∃ X ∈ (Store.toFrame st).tree, X.slot = s ∧ x ∈ X.acPayload.2 ∧
          (x ∈ X.acPayload.1 ∧ AC.ShouldCountDeclaredVote sp A x) ∧
          ∃ H ∈ (Store.toFrame st).tree, H.root = x.head ∧ H.slot + 1 ≤ s) ↔
        x ∈ (mergedViewValue sp v s).2
    unfold mergedViewValue
    dsimp only
    rw [hview, List.mem_append]
    refine or_congr Iff.rfl ⟨?_, fun h => ?_⟩
    · rintro ⟨X, hX, hXs, hx2, ⟨hx1, hc⟩, H, hH, hHr, hHs⟩
      obtain ⟨f, hf, hfm, hslot, -, -, hsup⟩ := meta_frame hv hw hI hT hX
      have hb : (x, true) ∈ f.declared := (hsup x).1 ⟨hx2, hx1⟩
      have hxs : x.slot + 1 = s := by
        have h := hD f hfm (x, true) hb
        rw [← hslot, hXs] at h
        exact h
      obtain ⟨fH, hfH, -, hHslot, -⟩ := meta_frame hv hw hI hT hH
      refine List.mem_map.2 ⟨(x, true), List.mem_filter.2 ⟨List.mem_flatMap.2
        ⟨X.root, hroot hX hf hslot hXs, ?_⟩, ?_⟩, rfl⟩
      · rw [hf]
        exact hb
      · rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨rfl, (counted_iff hA hm hxs).1 hc⟩, ?_⟩
        show ((metaOf v x.head).any fun f => decide (f.slot + 1 ≤ s)) = true
        rw [← hHr, hfH]
        show decide (fH.slot + 1 ≤ s) = true
        rw [decide_eq_true_eq, ← hHslot]
        exact hHs
    · obtain ⟨⟨x', b⟩, hm', rfl⟩ := List.mem_map.1 h
      obtain ⟨hd, hc⟩ := List.mem_filter.1 hm'
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨hb, hcount⟩, hany⟩ := hc
      have hb' : b = true := hb
      subst hb'
      obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hd
      obtain ⟨-, hrs⟩ := List.mem_filter.1 hr
      cases hfo : metaOf v r with
      | none =>
        rw [hfo] at hxr
        exact absurd hxr List.not_mem_nil
      | some f =>
        rw [hfo] at hxr hrs
        obtain ⟨X, hX, -, hfm, hslot, -, hdecl, hsup⟩ := meta_root hv hw hI hT hfo
        have hfs : f.slot = s := Option.some.inj (beq_iff_eq.1 hrs)
        have hxs : x'.slot + 1 = s := by rw [← hfs]; exact hD f hfm (x', true) hxr
        have h21 := (hsup x').2 hxr
        cases hfh : metaOf v x'.head with
        | none =>
          have hany' : ((metaOf v x'.head).any fun f => decide (f.slot + 1 ≤ s)) = true := hany
          rw [hfh] at hany'
          exact absurd hany' Bool.false_ne_true
        | some fH =>
          have hany' : ((metaOf v x'.head).any fun f => decide (f.slot + 1 ≤ s)) = true := hany
          rw [hfh] at hany'
          obtain ⟨H, hH, hHr, -, hHslot, -⟩ := meta_root hv hw hI hT hfh
          exact ⟨X, hX, by rw [hslot, hfs], h21.1, ⟨h21.2, (counted_iff hA hm hxs).2 hcount⟩,
            H, hH, hHr, by rw [hHslot]; exact of_decide_eq_true hany'⟩

/-! ## The vote domain -/

/-- The roots `slotRoots` lists are those of the blocks of the tree of the frame of the slot. -/
theorem slotRoots_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hT : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata)
    {s p : Nat} :
    p ∈ slotRoots v s ↔ ∃ X ∈ (Store.toFrame st).tree, X.root = p ∧ X.slot = s := by
  constructor
  · intro h
    obtain ⟨-, hrs⟩ := List.mem_filter.1 h
    cases hfo : metaOf v p with
    | none =>
      rw [hfo] at hrs
      exact (Option.some_ne_none _ (beq_iff_eq.1 hrs).symm).elim
    | some f =>
      rw [hfo] at hrs
      obtain ⟨X, hX, hXr, -, hslot, -⟩ := meta_root hv hw hI hT hfo
      exact ⟨X, hX, hXr, by rw [hslot]; exact Option.some.inj (beq_iff_eq.1 hrs)⟩
  · rintro ⟨X, hX, rfl, hXs⟩
    obtain ⟨f, hf, -, hslot, -⟩ := meta_frame hv hw hI hT hX
    refine List.mem_filter.2 ⟨List.mem_map.2 (frame_root_mem hv hX), ?_⟩
    rw [hf]
    show (some f.slot == some s) = true
    rw [beq_iff_eq, ← hslot, hXs]

/-- **The viable tree of a set of blocks.** For roots `R` and the set `S` of the blocks of the
tree of the frame with a root in `R`, a block of the tree of the frame is in the viable tree of
`S` exactly when `viableIn` says so of its root. -/
theorem viableIn_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) {R : List Nat}
    {S : Set (NodeBlock sp.toParams (AC.Payload sp.n))}
    (hS : ∀ X, X ∈ S ↔ X ∈ (Store.toFrame st).tree ∧ X.root ∈ R)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    X ∈ (Store.toFrame st).viableTree S ↔ viableIn v.sigma R X.root = true := by
  have hF := toFrameExecutable_absValue hv hw
  have hin : inFrame v.sigma X.root = true := ((mem_frame hv hw).1 hX).2
  unfold viableIn
  rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hXS, -, W, hWS, hWh, hXW⟩
    have hWm := (hS W).1 hWS
    refine ⟨⟨((hS X).1 hXS).2, hin⟩, W.root, (hF.viableHeads _).2 ⟨W, hWh, rfl⟩, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hWm.2, (frame_anc_iff hv hw hX hWm.1).1 hXW⟩
  · rintro ⟨⟨hXR, -⟩, w, hw', ha⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨W, hWh, rfl⟩ := (hF.viableHeads w).1 hw'
    have hWm : W ∈ (Store.toFrame st).tree := ⟨hWh.1, hWh.2.1⟩
    have hFX : (Store.toFrame st).Anc (Store.toFrame st).F X :=
      (frame_anc_iff hv hw (frame_F hv) hX).2 (by rw [← hv.2.2.2.1.1]; exact hin)
    exact ⟨(hS X).2 ⟨hX, hXR⟩, hFX, W, (hS W).2 ⟨hWm, ha.1⟩, hWh,
      (frame_anc_iff hv hw hX hWm).2 ha.2⟩

/-- **The voter block tree.** The blocks of the voter block tree at the slot `s` are those of
the tree of the frame with a root `voterTreeValue` lists. -/
theorem voterTree_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hT : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata) (s : Nat)
    (X : NodeBlock sp.toParams (AC.Payload sp.n)) :
    X ∈ AC.voterBlockTree sp A (Store.toFrame st) s ↔
      X ∈ (Store.toFrame st).tree ∧ X.root ∈ voterTreeValue sp v s := by
  show (X ∈ (Store.toFrame st).tree ∧ (A.blockStamp X.root < freezeValue sp s ∨
    ∃ P ∈ (Store.toFrame st).tree, P.slot = s ∧ (Store.toFrame st).Anc X P)) ↔ _
  refine and_congr_right fun hX => ?_
  obtain ⟨f, hf, -, -, hstamp, -⟩ := meta_frame hv hw hI hT hX
  have hin : inFrame v.sigma X.root = true := ((mem_frame hv hw).1 hX).2
  unfold voterTreeValue
  rw [List.mem_filter, hf, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
  constructor
  · intro h
    refine ⟨List.mem_map.2 (frame_root_mem hv hX), ?_⟩
    rcases h with h | ⟨P, hP, hPs, hXP⟩
    · left
      show decide (f.stamp < freezeValue sp s) = true
      rw [decide_eq_true_eq, ← hstamp]
      exact h
    · right
      exact ⟨hin, P.root, (slotRoots_iff hv hw hI hT).2 ⟨P, hP, rfl, hPs⟩,
        (frame_anc_iff hv hw hX hP).1 hXP⟩
  · rintro ⟨-, h⟩
    rcases h with h | ⟨-, p, hp, ha⟩
    · left
      have h' : decide (f.stamp < freezeValue sp s) = true := h
      rw [hstamp]
      exact of_decide_eq_true h'
    · right
      obtain ⟨P, hP, rfl, hPs⟩ := (slotRoots_iff hv hw hI hT).1 hp
      exact ⟨P, hP, hPs, (frame_anc_iff hv hw hX hP).2 ha⟩

/-- **The vote domain.** The blocks of the vote domain at the slot `s` are those of the tree of
the frame with a root `voteDomainValue` lists. -/
theorem voteDomain_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hT : List.Forall₂ (fun e f => A.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata) (s : Nat)
    (X : NodeBlock sp.toParams (AC.Payload sp.n)) :
    X ∈ AC.voteDomain sp A (Store.toFrame st) s ↔
      X ∈ (Store.toFrame st).tree ∧ X.root ∈ voteDomainValue sp v s := by
  have hvbt := voterTree_iff hv hw hI hT s
  have hne : ((Store.toFrame st).viableTree
      (AC.voterBlockTree sp A (Store.toFrame st) s)).Nonempty ↔
      (voterTreeValue sp v s).any (viableIn v.sigma (voterTreeValue sp v s)) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨Y, hY⟩
      have hYm := (hvbt Y).1 hY.1
      exact ⟨Y.root, hYm.2, (viableIn_iff hv hw hvbt hYm.1).1 hY⟩
    · rintro ⟨r, -, hvi⟩
      have hin : inFrame v.sigma r = true := by
        unfold viableIn at hvi
        rw [Bool.and_eq_true, Bool.and_eq_true] at hvi
        exact hvi.1.2
      obtain ⟨Y, hY, rfl⟩ := frame_of_root hv hw hin
      exact ⟨Y, (viableIn_iff hv hw hvbt hY).2 hvi⟩
  show ((X ∈ AC.voterBlockTree sp A (Store.toFrame st) s ∧
      ((Store.toFrame st).viableTree (AC.voterBlockTree sp A (Store.toFrame st) s)).Nonempty) ∨
    (X ∈ (Store.toFrame st).tree ∧ ¬ ((Store.toFrame st).viableTree
      (AC.voterBlockTree sp A (Store.toFrame st) s)).Nonempty)) ↔ _
  unfold voteDomainValue
  by_cases c : (voterTreeValue sp v s).any (viableIn v.sigma (voterTreeValue sp v s)) = true
  · rw [ite_eq_left c]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact (hvbt X).1 h
      · exact absurd (hne.2 c) h
    · exact fun h => .inl ⟨(hvbt X).2 h, hne.2 c⟩
  · rw [ite_eq_right c]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd (hne.1 h) c
      · exact ⟨h, List.mem_filter.2 ⟨List.mem_map.2 (frame_root_mem hv h),
          ((mem_frame hv hw).1 h).2⟩⟩
    · exact fun h => .inr ⟨h.1, fun hn => c (hne.1 hn)⟩

/-- **The walk of a tree.** At a time of the slot `s`, for a set `T` of blocks of the tree of
the frame that `inT` tells by their roots, the walk of `T` from a block of the tree of the frame,
with the head score and the eligibility of a view, ends at a block of the tree of the frame, and
its root is what `ghostValue` computes from the root of the block. -/
theorem ghostIn_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hA : AbsAC v A) (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (j : Int) {t : Time}
    {s : Nat} (hs : sp.slot t = s) {T : Set (NodeBlock sp.toParams (AC.Payload sp.n))}
    {inT : Nat → Bool} (hT : ∀ X, X ∈ T ↔ X ∈ (Store.toFrame st).tree ∧ inT X.root = true)
    (hin : ∀ r, inT r = true → inFrame v.sigma r = true) :
    ∀ (fuel : Nat) (X : NodeBlock sp.toParams (AC.Payload sp.n)),
      X ∈ (Store.toFrame st).tree →
      AC.ghost sp T (AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
          (AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j) fuel X ∈
        (Store.toFrame st).tree ∧
      (AC.ghost sp T (AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
          (AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j) fuel X).root =
        ghostValue
          (fun h => (v.sigma.tree.filter fun e =>
            inT e.1 && e.2 == some h && headEligibleValue v V j s e).map Prod.fst)
          (headScoreValue v V j) fuel X.root
  | 0, X, hX => ⟨hX, rfl⟩
  | fuel + 1, X, hX => by
    have hb := best_root hv hw
      (sc := AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
      (score := headScoreValue v V j) (fun Y hY => headScore_eq hv hw V j hY)
      (R := (v.sigma.tree.filter fun e =>
        inT e.1 && e.2 == some X.root && headEligibleValue v V j s e).map Prod.fst)
      (S := {B | B ∈ T ∧ B.parent = some X.root ∧
        AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j B})
      (fun r hr => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        have hc := (List.mem_filter.1 he).2
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        exact hin _ hc.1.1)
      (fun Y => by
        show (_ ∧ _ ∧ _) ↔ _
        constructor
        · rintro ⟨hYv, hYp, hYe⟩
          have hY : Y ∈ (Store.toFrame st).tree := ((hT Y).1 hYv).1
          obtain ⟨e, he, her⟩ := frame_root_mem hv hY
          refine ⟨hY, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, her⟩⟩
          rw [Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨by rw [her]; exact ((hT Y).1 hYv).2, ?_⟩,
            (headEligible_iff hv hw hI hA V j hs hY he her).1 hYe⟩
          rw [tree_parent hv hw hY he her, hYp]
          exact beq_self_eq_true _
        · rintro ⟨hY, hYR⟩
          obtain ⟨e, he, her⟩ := List.mem_map.1 hYR
          obtain ⟨he, hc⟩ := List.mem_filter.1 he
          rw [Bool.and_eq_true, Bool.and_eq_true] at hc
          refine ⟨(hT Y).2 ⟨hY, by rw [← her]; exact hc.1.1⟩, ?_,
            (headEligible_iff hv hw hI hA V j hs hY he her).2 hc.2⟩
          rw [← tree_parent hv hw hY he her]
          exact beq_iff_eq.1 hc.1.2)
    rw [AC.ghost, ghostValue]
    by_cases hex : ∃ C, AC.IsBest sp
        (AC.headScore sp (Store.toFrame st) (AC.View.ofLists V) j)
        {B | B ∈ T ∧ B.parent = some X.root ∧
          AC.headEligible sp (Store.toFrame st) t (AC.View.ofLists V) j B} C
    · obtain ⟨hC, hbest⟩ := hb.1 hex
      rw [dite_eq_left hex, hbest]
      exact ghostIn_root hv hw hI hA V j hs hT hin fuel _ hC
    · rw [dite_eq_right hex, hb.2 hex]
      exact ⟨hX, rfl⟩

/-! ## The optimistic confirmation -/

/-- A value and an AC state that differ from a value and an AC state in the abstraction relation
in the locks and the record `latest_confirmed` alone are in the relation when their locks and
their records agree. -/
theorem AbsAC.congr {n : Nat} {v v' : AbsNodeValue n} {A A' : AC.ACState n} (hA : AbsAC v A)
    (e1 : A'.entries = A.entries) (e2 : A'.blockStamp = A.blockStamp) (e3 : A'.saved = A.saved)
    (e4 : A'.votedSlot = A.votedSlot) (e5 : A'.restartTime = A.restartTime)
    (g1 : v'.sigma = v.sigma) (g2 : v'.metadata = v.metadata) (g3 : v'.m = v.m)
    (g4 : v'.poolBefore = v.poolBefore) (g5 : v'.pool = v.pool) (g6 : v'.saved = v.saved)
    (g7 : v'.votedSlot = v.votedSlot) (g8 : v'.restartTime = v.restartTime)
    (hl : A'.locks = {l | l ∈ v'.locks}) (hc : A'.latestConfirmed = v'.latestConfirmed) :
    AbsAC v' A' := by
  obtain ⟨p1, p2, p3, p4, p5, -, -, p8, p9, p10⟩ := hA
  exact ⟨by rw [e1, g3, g5]; exact p1, by rw [e1, g3, g4]; exact p2, by rw [e1, g3]; exact p3,
    by rw [e3, g3, g6]; exact p4, by rw [e3, g3]; exact p5, hl, hc, by rw [e4, g7]; exact p8,
    by rw [e5, g8]; exact p9, by rw [e2, g1, g2]; exact p10⟩

/-- Each number of a list is at most the greatest. -/
private theorem foldr_max_ge : ∀ (es : List Nat) (e : Nat), e ∈ es → e ≤ es.foldr max 0
  | [], _, h => nomatch h
  | a :: l, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (foldr_max_ge l e h) (Nat.le_max_right _ _)

/-- The greatest number of a list that is not empty is one of the list. -/
private theorem foldr_max_mem : ∀ (es : List Nat), es ≠ [] → es.foldr max 0 ∈ es
  | [], h => absurd rfl h
  | [a], _ => by
    show max a 0 ∈ [a]
    rw [Nat.max_zero]
    exact List.mem_cons_self
  | a :: b :: l, _ => by
    have ih := foldr_max_mem (b :: l) (List.cons_ne_nil _ _)
    show max a ((b :: l).foldr max 0) ∈ a :: b :: l
    rcases Nat.le_total a ((b :: l).foldr max 0) with h | h
    · rw [Nat.max_eq_right h]
      exact List.mem_cons_of_mem _ ih
    · rw [Nat.max_eq_left h]
      exact List.mem_cons_self

/-- The supremum of the numbers of a list that is not empty is the greatest of them. -/
theorem sSup_list (es : List Nat) (h : es ≠ []) :
    sSup {e | e ∈ es} = es.foldr max 0 :=
  IsGreatest.csSup_eq ⟨foldr_max_mem es h, fun e he => foldr_max_ge es e he⟩

/-- **The locks with a new lock.** At a time of the slot `s`, the locks `AC.addLocks` gives for
the locks `locks` and a new fast lock of the slot `s` on the block with root `b` are the live
locks `liveLocksValue` computes of the list with that lock. -/
theorem addLocks_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {locks : List AC.Lock} {t : Time} {s : Nat} (hs : sp.slot t = s) (b e : Nat) (l' : AC.Lock) :
    l' ∈ AC.addLocks sp {l | l ∈ locks} (Store.toFrame st) t s {(b, true, e)} ↔
      l' ∈ liveLocksValue v.sigma (locks ++ [⟨b, s, true, e⟩]) s := by
  have hset : ({l | l ∈ locks} ∪
      {l | ∃ p ∈ ({(b, true, e)} : Set (Nat × Bool × Nat)), l = ⟨p.1, s, p.2.1, p.2.2⟩} :
        Set AC.Lock) = {l | l ∈ locks ++ [⟨b, s, true, e⟩]} := by
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_append,
      List.mem_singleton]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨p, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
  unfold AC.addLocks
  rw [hset]
  exact liveLocks_iff hv hw hs l'

/-- **The expiry of a new fast lock.** At a time of the slot `s`, the expiry of a new fast lock
of the slot `s` is what `fastExpiryValue` computes. -/
theorem fastExpiry_eq (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {locks : List AC.Lock} {t : Time} {s : Nat} (hs : sp.slot t = s) :
    AC.fastExpiry sp {l | l ∈ locks} (Store.toFrame st) t s =
      fastExpiryValue sp v.sigma locks s := by
  have hE : {e | ∃ l ∈ AC.liveLocks sp {l | l ∈ locks} (Store.toFrame st) t,
      l.fast = true ∧ l.slot < s ∧ e = l.expiry} =
      {e | e ∈ ((liveLocksValue v.sigma locks s).filter fun l =>
        l.fast && decide (l.slot < s)).map fun l => l.expiry} := by
    ext e
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, hf, hsl, rfl⟩
      exact ⟨l, ⟨(liveLocks_iff hv hw hs l).1 hl, hf, hsl⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hf, hsl⟩, rfl⟩
      exact ⟨l, (liveLocks_iff hv hw hs l).2 hl, hf, hsl, rfl⟩
  unfold AC.fastExpiry fastExpiryValue
  dsimp only
  rw [hE]
  by_cases c : ((liveLocksValue v.sigma locks s).filter fun l =>
      l.fast && decide (l.slot < s)).map (fun l => l.expiry) = []
  · rw [ite_eq_left c, ite_eq_right (by rw [c]; exact fun ⟨e, he⟩ => nomatch he)]
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ c
    rw [ite_eq_right c, ite_eq_left ⟨e, he⟩, sSup_list _ c]

/-- **The veto of the highest live lock.** At a time of the slot `s`, the highest live lock of
the locks `locks` vetoes a block of the tree of the frame exactly when `conflictsValue` says so
of its root. -/
theorem conflicts_iff (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    {locks : List AC.Lock} {t : Time} {s : Nat} (hs : sp.slot t = s)
    {X : NodeBlock sp.toParams (AC.Payload sp.n)} (hX : X ∈ (Store.toFrame st).tree) :
    AC.conflictsWithLock sp {l | l ∈ locks} (Store.toFrame st) t X ↔
      conflictsValue v.sigma locks s X.root = true := by
  have hhigh := deepest_root hv hw
    (R := (liveLocksValue v.sigma locks s).map fun l => l.block)
    (S := AC.liveLockBlocks sp {l | l ∈ locks} (Store.toFrame st) t)
    (fun r hr => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact liveLocksValue_inFrame hv hw hl)
    (fun Y => by
      show (_ ∧ _) ↔ _
      refine and_congr_right fun _ => ?_
      rw [List.mem_map]
      exact ⟨fun ⟨l, hl, hb⟩ => ⟨l, (liveLocks_iff hv hw hs l).1 hl, hb⟩,
        fun ⟨l, hl, hb⟩ => ⟨l, (liveLocks_iff hv hw hs l).2 hl, hb⟩⟩)
  unfold AC.conflictsWithLock AC.highestLiveLock conflictsValue
  rw [← hhigh.2]
  cases hd : AC.deepest (Store.toFrame st)
      (AC.liveLockBlocks sp {l | l ∈ locks} (Store.toFrame st) t) with
  | none => exact ⟨fun ⟨H, hH, _⟩ => (nomatch hH), fun h => absurd h Bool.false_ne_true⟩
  | some H =>
    have hHm := hhigh.1 H hd
    show (∃ H', some H = some H' ∧ ¬ Compatible (Store.toFrame st).tree X H') ↔
      (!(anc v.sigma.tree X.root H.root || anc v.sigma.tree H.root X.root)) = true
    rw [Bool.not_eq_true', Bool.or_eq_false_iff]
    constructor
    · rintro ⟨H', e, hnc⟩
      cases e
      exact ⟨Bool.eq_false_iff.2 fun h => hnc (.inl ((frame_anc_iff hv hw hX hHm).2 h)),
        Bool.eq_false_iff.2 fun h => hnc (.inr ((frame_anc_iff hv hw hHm hX).2 h))⟩
    · rintro ⟨h1, h2⟩
      refine ⟨H, rfl, ?_⟩
      rintro (h | h)
      · exact absurd ((frame_anc_iff hv hw hX hHm).1 h) (Bool.eq_false_iff.1 h1)
      · exact absurd ((frame_anc_iff hv hw hHm hX).1 h) (Bool.eq_false_iff.1 h2)

/-- The number of the voters of a block of the tree of the frame in the optimistic test, for a value
whose current slot is `s`. -/
theorem optimisticVoters_ncard (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hA : AbsAC v A) {s : Nat} (hm : v.m = s) {X : NodeBlock sp.toParams (AC.Payload sp.n)}
    (hX : X ∈ (Store.toFrame st).tree) :
    (AC.optimisticVoters sp A (Store.toFrame st) s X).ncard =
      (optimisticVotersValue v X.root).dedup.length := by
  have hp : A.pool s = v.pool.map Prod.fst := by
    unfold AC.ACState.pool
    rw [← hm, hA.pool]
  rw [← ncard_list]
  congr 1
  ext i
  unfold AC.optimisticVoters optimisticVotersValue AC.AncR
  rw [hp]
  simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, hxi, R, hR, hRr, hanc⟩
    exact ⟨y, ⟨hy, by rw [← hRr]; exact ((mem_frame hv hw).1 hR).2,
      by rw [← hRr]; exact (frame_anc_iff hv hw hX hR).1 hanc⟩, hxi⟩
  · rintro ⟨y, ⟨hy, hin, hanc⟩, hxi⟩
    obtain ⟨R, hR, hRr⟩ := frame_of_root hv hw hin
    exact ⟨y.1, ⟨y, hy, rfl⟩, hxi, R, hR, hRr,
      (frame_anc_iff hv hw hX hR).2 (by rw [hRr]; exact hanc)⟩

/-- **The block the optimistic check locks.** At the time `t` of the slot `s`, for a value whose
current slot is `s`: the block `AC.optimisticSelect` finds, if there is one, is in the tree of the
frame, and its root is what `optimisticSelectValue` finds. -/
theorem optimisticSelect_root (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hA : AbsAC v A) {t s : Nat} (hs : sp.slot (t : Int) = s) (hm : v.m = s) :
    (∀ X, AC.optimisticSelect sp A (Store.toFrame st) (t : Int) = some X →
      X ∈ (Store.toFrame st).tree) ∧
      (AC.optimisticSelect sp A (Store.toFrame st) (t : Int)).map (fun X => X.root) =
        optimisticSelectValue sp v t s := by
  have hd := deepest_root hv hw
    (R := (v.sigma.tree.map Prod.fst).filter fun r =>
      inFrame v.sigma r &&
        decide (3 * sp.committeeSize ≤ 4 * (optimisticVotersValue v r).dedup.length) &&
        !conflictsValue v.sigma v.locks s r)
    (S := {B | B ∈ (Store.toFrame st).tree ∧
      3 * sp.committeeSize ≤ 4 * (AC.optimisticVoters sp A (Store.toFrame st) s B).ncard ∧
      ¬ AC.conflictsWithLock sp A.locks (Store.toFrame st) (t : Int) B})
    (fun r hr => by
      have h := (List.mem_filter.1 hr).2
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact h.1.1)
    (fun Y => by
      show (_ ∧ _ ∧ _) ↔ _
      constructor
      · rintro ⟨hY, h1, h2⟩
        refine ⟨hY, List.mem_filter.2 ⟨List.mem_map.2 (frame_root_mem hv hY), ?_⟩⟩
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          ← optimisticVoters_ncard hv hw hA hm hY]
        refine ⟨⟨((mem_frame hv hw).1 hY).2, h1⟩, Bool.eq_false_iff.2 fun h => h2 ?_⟩
        rw [hA.locks]
        exact (conflicts_iff hv hw hs hY).2 h
      · rintro ⟨hY, hYR⟩
        have h := (List.mem_filter.1 hYR).2
        rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          ← optimisticVoters_ncard hv hw hA hm hY] at h
        refine ⟨hY, h.1.2, fun hc => ?_⟩
        rw [hA.locks] at hc
        exact absurd ((conflicts_iff hv hw hs hY).1 hc) (Bool.eq_false_iff.1 h.2))
  unfold AC.optimisticSelect optimisticSelectValue
  dsimp only
  rw [hs]
  by_cases c : joinedValue sp v s = true ∧ s ≠ 0 ∧
      (t : Int) < 4 * sp.Δ * (s : Int) + 2 * sp.Δ ∧ sp.optimistic = true
  · have hc' : ¬ (¬ AC.joined sp A (t : Int) ∨ s = 0 ∨
        sp.ts (s : Int) + 2 * sp.Δ ≤ (t : Int) ∨ sp.optimistic = false) := by
      rintro (h | h | h | h)
      · exact h ((joined_iff hA hs).2 c.1)
      · exact c.2.1 h
      · exact absurd c.2.2.1 (Int.not_lt.2 h)
      · rw [c.2.2.2] at h
        exact nomatch h
    rw [ite_eq_right hc', ite_eq_left c]
    exact ⟨hd.1, hd.2⟩
  · have hc' : ¬ AC.joined sp A (t : Int) ∨ s = 0 ∨
        sp.ts (s : Int) + 2 * sp.Δ ≤ (t : Int) ∨ sp.optimistic = false := by
      by_cases h1 : AC.joined sp A (t : Int)
      · by_cases h2 : s = 0
        · exact .inr (.inl h2)
        · by_cases h3 : sp.ts (s : Int) + 2 * sp.Δ ≤ (t : Int)
          · exact .inr (.inr (.inl h3))
          · refine .inr (.inr (.inr ?_))
            cases ho : sp.optimistic with
            | false => rfl
            | true => exact absurd ⟨(joined_iff hA hs).1 h1, h2, Int.not_le.1 h3, ho⟩ c
      · exact .inl h1
    rw [ite_eq_left hc', ite_eq_right c]
    exact ⟨fun X h => (nomatch h), rfl⟩

/-- **Moving the record keeps the abstraction relation of the AC state**: for a block of the
tree of the frame, the value `updateLatestValue` gives is in the relation with the state
`AC.updateLatestConfirmed` gives. -/
theorem AbsAC.updateLatest (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hA : AbsAC v A) {C : NodeBlock sp.toParams (AC.Payload sp.n)}
    (hC : C ∈ (Store.toFrame st).tree) :
    AbsAC (updateLatestValue v C.root) (AC.updateLatestConfirmed sp A (Store.toFrame st) C) := by
  have hiff : AC.AncR (Store.toFrame st) C A.latestConfirmed ↔
      (inFrame v.sigma v.latestConfirmed && anc v.sigma.tree C.root v.latestConfirmed) = true := by
    rw [hA.latestConfirmed, Bool.and_eq_true]
    constructor
    · rintro ⟨R, hR, hRr, hanc⟩
      exact ⟨by rw [← hRr]; exact ((mem_frame hv hw).1 hR).2,
        by rw [← hRr]; exact (frame_anc_iff hv hw hC hR).1 hanc⟩
    · rintro ⟨hin, hanc⟩
      obtain ⟨R, hR, hRr⟩ := frame_of_root hv hw hin
      exact ⟨R, hR, hRr, (frame_anc_iff hv hw hC hR).2 (by rw [hRr]; exact hanc)⟩
  unfold AC.updateLatestConfirmed updateLatestValue
  by_cases c : AC.AncR (Store.toFrame st) C A.latestConfirmed
  · rw [ite_eq_left c, ite_eq_left (hiff.1 c)]
    exact hA
  · rw [ite_eq_right c, ite_eq_right (fun h => c (hiff.2 h))]
    exact hA.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA.locks rfl

/-- **The optimistic confirmation keeps the abstraction relation of the AC state.** At the time `t`
of the slot `s`, for a value whose current slot is `s`, the value `optimisticValue` gives is in the
relation with the state `AC.optimisticConfirmation` gives. -/
theorem AbsAC.optimistic (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree)
    (hA : AbsAC v A) {t s : Nat} (hs : sp.slot (t : Int) = s) (hm : v.m = s) :
    AbsAC (optimisticValue sp v t s)
      (AC.optimisticConfirmation sp A (Store.toFrame st) (t : Int)) := by
  obtain ⟨hmem, hroot⟩ := optimisticSelect_root hv hw hA hs hm
  unfold AC.optimisticConfirmation optimisticValue
  rw [← hroot]
  cases hsel : AC.optimisticSelect sp A (Store.toFrame st) (t : Int) with
  | none => exact hA
  | some X =>
    have hX := hmem X hsel
    let L := liveLocksValue v.sigma
      (v.locks ++ [⟨X.root, s, true, fastExpiryValue sp v.sigma v.locks s⟩]) s
    let N := AC.addLocks sp A.locks (Store.toFrame st) (t : Int) (sp.slot (t : Int))
      {(X.root, true, AC.fastExpiry sp A.locks (Store.toFrame st) (t : Int) (sp.slot (t : Int)))}
    have hl : N = {l | l ∈ L} := by
      show AC.addLocks sp A.locks (Store.toFrame st) (t : Int) (sp.slot (t : Int))
        {(X.root, true, AC.fastExpiry sp A.locks (Store.toFrame st) (t : Int)
          (sp.slot (t : Int)))} = _
      rw [hs, hA.locks, fastExpiry_eq hv hw hs]
      ext l
      exact addLocks_iff hv hw hs _ _ l
    exact AbsAC.updateLatest (v := { v with locks := L }) hv hw
      (AbsAC.congr (A' := { A with locks := N }) hA rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl hl hA.latestConfirmed) hX

/-! ## The voting transition -/

/-- The current slot stays under `admitOwnValue`. -/
theorem admitOwn_m {n : Nat} (w : AbsNodeValue n) (x : AC.Vote n) (t : Nat) :
    (admitOwnValue w x t).m = w.m := by
  unfold admitOwnValue
  split <;> rfl

/-- The part of `Σ` stays under `admitOwnValue`. -/
theorem admitOwn_sigma {n : Nat} (w : AbsNodeValue n) (x : AC.Vote n) (t : Nat) :
    (admitOwnValue w x t).sigma = w.sigma := by
  unfold admitOwnValue
  split <;> rfl

/-- Writing `voted_slot` keeps the abstraction relation of the AC state. -/
theorem AbsAC.voted {n : Nat} {v : AbsNodeValue n} {A : AC.ACState n} (hA : AbsAC v A) (s : Nat) :
    AbsAC { v with votedSlot := some s } { A with votedSlot := (s : Int) } :=
  ⟨hA.pool, hA.poolBefore, hA.entriesAfter, hA.saved, hA.savedAfter, hA.locks,
    hA.latestConfirmed, rfl, hA.restartTime, hA.stamps⟩

/-- **The admission of the own vote keeps the abstraction relation of the AC state.** At the time
`t` of the slot `s`, for a value whose current slot is `s` and a vote of the slot `s`, the value
`admitOwnValue` gives is in the relation with the state `AC.admitVote` gives. -/
theorem AbsAC.admitOwn (hA : AbsAC v A) {x : AC.Vote sp.n} {t s : Nat}
    (hs : sp.slot (t : Int) = s) (hm : v.m = s) (hx : x.slot = s) :
    AbsAC (admitOwnValue v x t) (AC.admitVote sp A (t : Int) x) := by
  have hp : A.pool x.slot = v.pool.map Prod.fst := by
    unfold AC.ACState.pool
    rw [hx, ← hm, hA.pool]
  unfold AC.admitVote admitOwnValue
  rw [hp, hs, hx]
  by_cases c : x ∈ v.pool.map Prod.fst
  · have h1 : (s : Int) < (s : Int) - 1 ∨ s < s ∨ x ∈ v.pool.map Prod.fst := .inr (.inr c)
    have h2 : x ∈ v.pool.map Prod.fst ∨
        2 ≤ ((v.pool.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length :=
      .inl c
    rw [ite_eq_left h1, ite_eq_left h2]
    exact hA
  · have h1 : ¬ ((s : Int) < (s : Int) - 1 ∨ s < s ∨ x ∈ v.pool.map Prod.fst) := by
      rintro (h | h | h)
      · omega
      · omega
      · exact c h
    rw [ite_eq_right h1]
    by_cases c2 : 2 ≤ ((v.pool.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length
    · have h2 : x ∈ v.pool.map Prod.fst ∨
          2 ≤ ((v.pool.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length :=
        .inr c2
      rw [ite_eq_left c2, ite_eq_left h2]
      exact hA
    · have h2 : ¬ (x ∈ v.pool.map Prod.fst ∨
          2 ≤ ((v.pool.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length) := by
        rintro (h | h)
        · exact c h
        · exact c2 h
      rw [ite_eq_right c2, ite_eq_right h2]
      unfold AC.ACState.append
      refine
        { pool := ?_
          poolBefore := fun h0 => ?_
          entriesAfter := fun s' h => ?_
          saved := hA.saved
          savedAfter := hA.savedAfter
          locks := hA.locks
          latestConfirmed := hA.latestConfirmed
          votedSlot := hA.votedSlot
          restartTime := hA.restartTime
          stamps := hA.stamps }
      · show Function.update A.entries x.slot (A.entries x.slot ++ [(x, (t : Int))]) v.m =
          v.pool ++ [(x, (t : Int))]
        rw [hx, ← hm, Function.update_self, hA.pool]
      · have h0' : 0 < v.m := h0
        show Function.update A.entries x.slot (A.entries x.slot ++ [(x, (t : Int))]) (v.m - 1) =
          v.poolBefore
        rw [Function.update_of_ne (by omega), hA.poolBefore h0']
      · have h' : v.m < s' := h
        show Function.update A.entries x.slot (A.entries x.slot ++ [(x, (t : Int))]) s' = []
        rw [Function.update_of_ne (by omega)]
        exact hA.entriesAfter s' h'

open Classical in
/-- The vote of `AC.tryVote`, once the node is known to be due, with the state `A₁` after the
unlocking and the merged view `V` as arguments: what `AC.tryVote` does after its first test
(`tryVote_cast`). -/
noncomputable def castVote {FGP : Type} (sp : AC.ACParams) (self : Fin sp.n)
    (A A₁ : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP) (t : Time) (V : AC.View sp.n) :
    AC.ACState sp.n × List (AC.Em sp FGP) :=
  let s := sp.slot t
  let dom := AC.voteDomain sp A₁ Φ s
  let H := AC.getHead sp A₁ Φ t (Φ.viableTree dom) V ((s : Int) - 1)
  if t < sp.ts s + sp.Δ ∧ (s = 0 ∨ H.slot ≠ s) then (A, [])
  else
    let A₂ := { A₁ with votedSlot := s }
    let vote : AC.Vote sp.n := { val := self, slot := s, head := H.root }
    let A₃ := if A.mayVote s then AC.optimisticConfirmation sp (AC.admitVote sp A₂ t vote) Φ t
      else A₂
    (A₃, if A.mayVote s then
      [{ msg := vote, readPoint := A₂,
         head := some { head := H, start := AC.getAnchor sp A₁ Φ t, dom := dom } }] else [])

open Classical in
/-- `AC.tryVote` is its first test, then `castVote` with the state after the unlocking and the
merged view. -/
theorem tryVote_cast {FGP : Type} (sp : AC.ACParams) (self : Fin sp.n) (A : AC.ACState sp.n)
    (Φ : AC.Frm sp.n FGP) (t : Time) :
    AC.tryVote sp self A Φ t =
      if ¬ AC.joined sp A t ∨ A.votedSlot = sp.slot t ∨ sp.ts (sp.slot t) + sp.Δ < t then (A, [])
      else castVote sp self A
        (if 0 < sp.slot t then
          { A with
            locks := AC.unlock sp A.locks Φ t ((sp.slot t : Int) - 1)
              (AC.mergedVoteView sp A Φ (sp.slot t)) }
          else A) Φ t (AC.mergedVoteView sp A Φ (sp.slot t)) :=
  rfl

/-- **The vote of the voting transition.** At the time `t` of the slot `s`, for a value whose
current slot is `s`, locks `locks` and a state `A₁` such that the value with those locks is in the
abstraction relation of the AC state with `A₁`: the value `castVoteValue` gives is in the relation
with the state `castVote` gives, and the vote it gives is the message `castVote` emits, none when it
emits none. -/
theorem castVote_abs (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hA : AbsAC v A) {A₁ : AC.ACState sp.n} {locks : List AC.Lock}
    (hA₁ : AbsAC { v with locks := locks } A₁) (V : List (AC.Vote sp.n) × List (AC.Vote sp.n))
    (self : Fin sp.n) {mv : Bool} {t s : Nat} (hs : sp.slot (t : Int) = s) (hm : v.m = s)
    (hmv : A.mayVote s = mv) :
    AbsAC (castVoteValue sp v locks V self mv t s).1
        (castVote sp self A A₁ (Store.toFrame st) (t : Int) (AC.View.ofLists V)).1 ∧
      (castVote sp self A A₁ (Store.toFrame st) (t : Int) (AC.View.ofLists V)).2.map
          (fun e => e.msg) = (castVoteValue sp v locks V self mv t s).2.toList := by
  have hT1 : List.Forall₂ (fun e f => A₁.blockStamp e.1 = f.stamp) v.sigma.blocks v.metadata :=
    hA₁.stamps
  have hdom := voteDomain_iff hv hw hI hT1 s
  have hTin : ∀ X, X ∈ (Store.toFrame st).viableTree
      (AC.voteDomain sp A₁ (Store.toFrame st) s) ↔
      X ∈ (Store.toFrame st).tree ∧
        viableIn v.sigma (voteDomainValue sp v s) X.root = true := fun X =>
    ⟨fun h => ⟨((hdom X).1 h.1).1, (viableIn_iff hv hw hdom ((hdom X).1 h.1).1).1 h⟩,
      fun h => (viableIn_iff hv hw hdom h.1).2 h.2⟩
  have hin : ∀ r, viableIn v.sigma (voteDomainValue sp v s) r = true →
      inFrame v.sigma r = true := by
    intro r h
    unfold viableIn at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.2
  have hanc := anchor_root hv hw hs (A' := A₁) (locks := locks) hA₁.locks
  have hg := ghostIn_root hv hw hI hA V ((s : Int) - 1) hs hTin hin
    (Store.toFrame st).tree.ncard _ hanc.1
  have hH : AC.getHead sp A₁ (Store.toFrame st) (t : Int)
        ((Store.toFrame st).viableTree (AC.voteDomain sp A₁ (Store.toFrame st) s))
        (AC.View.ofLists V) ((s : Int) - 1) ∈ (Store.toFrame st).tree ∧
      (AC.getHead sp A₁ (Store.toFrame st) (t : Int)
        ((Store.toFrame st).viableTree (AC.voteDomain sp A₁ (Store.toFrame st) s))
        (AC.View.ofLists V) ((s : Int) - 1)).root =
      headValueIn v (viableIn v.sigma (voteDomainValue sp v s)) locks V ((s : Int) - 1) s := by
    unfold AC.getHead headValueIn
    refine ⟨hg.1, ?_⟩
    rw [hg.2, hanc.2, frame_ncard hv hw]
  unfold castVote castVoteValue
  dsimp only
  rw [hs]
  generalize AC.getHead sp A₁ (Store.toFrame st) (t : Int)
    ((Store.toFrame st).viableTree (AC.voteDomain sp A₁ (Store.toFrame st) s))
    (AC.View.ofLists V) ((s : Int) - 1) = H at hH
  obtain ⟨hHm, hHr⟩ := hH
  obtain ⟨f, hf, -, hslot, -⟩ := meta_frame hv hw hI hT1 hHm
  rw [← hHr]
  have hc2 : ((t : Int) < sp.ts (s : Int) + sp.Δ ∧ (s = 0 ∨ H.slot ≠ s)) ↔
      ((t : Int) < 4 * sp.Δ * (s : Int) + sp.Δ ∧
        (s = 0 ∨ ((metaOf v H.root).map fun f => f.slot) ≠ some s)) := by
    rw [hf]
    refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
    show H.slot ≠ s ↔ some f.slot ≠ some s
    rw [hslot]
    exact ⟨fun h e => h (Option.some.inj e), fun h e => h (congrArg some e)⟩
  by_cases c2 : (t : Int) < 4 * sp.Δ * (s : Int) + sp.Δ ∧
      (s = 0 ∨ ((metaOf v H.root).map fun f => f.slot) ≠ some s)
  · rw [ite_eq_left (hc2.2 c2), ite_eq_left c2]
    exact ⟨hA, rfl⟩
  · rw [ite_eq_right (mt hc2.1 c2), ite_eq_right c2, hmv]
    have hv2 := AbsAC.voted hA₁ s
    cases mv with
    | false => exact ⟨hv2, rfl⟩
    | true =>
      have hadm := AbsAC.admitOwn (x := ⟨self, s, H.root⟩) hv2 hs hm rfl
      refine ⟨AbsAC.optimistic (by rw [admitOwn_sigma]; exact hv)
        (by rw [admitOwn_sigma]; exact hw) hadm hs (by rw [admitOwn_m]; exact hm), rfl⟩

/-- **The voting transition on abstract values agrees with `AC.tryVote`.** At the time `t` of the
slot `s`, for a value whose current slot is `s`, whose pool of the slot before holds votes of the
slot `s − 1`, and whose declared head votes are each of the slot before that of their block, and for
the vote permission `mv` of the slot: the value `tryVoteValue` gives is in the abstraction relation
of the AC state with the state `AC.tryVote` gives, and the vote it gives is the message `AC.tryVote`
emits, none when it emits none. -/
theorem tryVote_abs (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hI : AbsMeta v st)
    (hD : DeclSlots v) (hA : AbsAC v A) (self : Fin sp.n) {mv : Bool} {t s : Nat}
    (hs : sp.slot (t : Int) = s) (hm : v.m = s) (hsl : ∀ x ∈ v.poolBefore, x.1.slot = s - 1)
    (hmv : A.mayVote s = mv) :
    AbsAC (tryVoteValue sp v self mv t s).1
        (AC.tryVote sp self A (Store.toFrame st) (t : Int)).1 ∧
      (AC.tryVote sp self A (Store.toFrame st) (t : Int)).2.map (fun e => e.msg) =
        (tryVoteValue sp v self mv t s).2.toList := by
  rw [tryVote_cast]
  unfold tryVoteValue
  rw [hs]
  have hc1 : (¬ AC.joined sp A (t : Int) ∨ A.votedSlot = (s : Int) ∨
      sp.ts (s : Int) + sp.Δ < (t : Int)) ↔
      (joinedValue sp v s = false ∨ v.votedSlot = some s ∨
        4 * sp.Δ * (s : Int) + sp.Δ < (t : Int)) := by
    refine or_congr ?_ (or_congr ?_ Iff.rfl)
    · rw [joined_iff hA hs, Bool.not_eq_true]
    · rw [hA.votedSlot]
      cases v.votedSlot with
      | none =>
        refine ⟨fun h => ?_, fun h => nomatch h⟩
        have h' : (-1 : Int) = (s : Int) := h
        omega
      | some a =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h' : (a : Int) = (s : Int) := h
          exact congrArg some (by omega)
        · cases h
          rfl
  by_cases c : joinedValue sp v s = false ∨ v.votedSlot = some s ∨
      4 * sp.Δ * (s : Int) + sp.Δ < (t : Int)
  · rw [ite_eq_left (hc1.2 c), ite_eq_left c]
    exact ⟨hA, rfl⟩
  · rw [ite_eq_right (mt hc1.1 c), ite_eq_right c, mergedView_eq hv hw hI hD hA hm hsl]
    refine castVote_abs hv hw hI hA ?_ _ self hs hm hmv
    by_cases h0 : 0 < s
    · rw [ite_eq_left h0, ite_eq_left h0]
      refine hA.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ hA.latestConfirmed
      show AC.unlock sp A.locks (Store.toFrame st) (t : Int) ((s : Int) - 1)
        (AC.View.ofLists (mergedViewValue sp v s)) = _
      rw [hA.locks]
      ext l
      exact unlock_iff hv hw hs _ _ l
    · rw [ite_eq_right h0, ite_eq_right h0]
      exact hA

end Vote

/-! ## What the voting transition does not write -/

/-- Two values with the same part of `Σ`, metadata of the blocks, record, current slot and pool of
the slot before. -/
def SameFields {n : Nat} (w v : AbsNodeValue n) : Prop :=
  w.sigma = v.sigma ∧ w.metadata = v.metadata ∧ w.record = v.record ∧ w.m = v.m ∧
    w.poolBefore = v.poolBefore

theorem SameFields.refl {n : Nat} (v : AbsNodeValue n) : SameFields v v := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameFields.trans {n : Nat} {a b c : AbsNodeValue n} (h1 : SameFields a b)
    (h2 : SameFields b c) : SameFields a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
    h1.2.2.2.2.trans h2.2.2.2.2⟩

/-- `updateLatestValue` writes the record `latest_confirmed` alone. -/
theorem updateLatest_same {n : Nat} (v : AbsNodeValue n) (c : Nat) :
    SameFields (updateLatestValue v c) v := by
  unfold updateLatestValue
  split
  · exact .refl v
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `optimisticValue` writes the locks and the record `latest_confirmed` alone. -/
theorem optimistic_same (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :
    SameFields (optimisticValue sp v t s) v := by
  unfold optimisticValue
  split
  · exact .refl v
  · exact (updateLatest_same _ _).trans ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `admitOwnValue` writes the pool of the slot `m` alone. -/
theorem admitOwn_same {n : Nat} (v : AbsNodeValue n) (x : AC.Vote n) (t : Nat) :
    SameFields (admitOwnValue v x t) v := by
  unfold admitOwnValue
  split
  · exact .refl v
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `castVoteValue` writes the locks, `voted_slot`, the pool of the slot `m` and the record
`latest_confirmed` alone. -/
theorem castVote_same (sp : AC.ACParams) (v : AbsNodeValue sp.n) (locks : List AC.Lock)
    (V : List (AC.Vote sp.n) × List (AC.Vote sp.n)) (self : Fin sp.n) (mv : Bool) (t s : Nat) :
    SameFields (castVoteValue sp v locks V self mv t s).1 v := by
  unfold castVoteValue
  dsimp only
  split
  · exact .refl v
  · split
    · exact (optimistic_same _ _ _ _).trans ((admitOwn_same _ _ _).trans ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `tryVoteValue` writes the locks, `voted_slot`, the pool of the slot `m` and the record
`latest_confirmed` alone. -/
theorem tryVote_same (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) : SameFields (tryVoteValue sp v self mv t s).1 v := by
  unfold tryVoteValue
  split
  · exact .refl v
  · exact castVote_same _ _ _ _ _ _ _ _

/-- The optimistic confirmation keeps the vote permission. -/
theorem optimistic_mayVote {FGP : Type} (sp : AC.ACParams) (A : AC.ACState sp.n)
    (Φ : AC.Frm sp.n FGP) (t : Time) :
    (AC.optimisticConfirmation sp A Φ t).mayVote = A.mayVote := by
  unfold AC.optimisticConfirmation
  split
  · rfl
  · unfold AC.updateLatestConfirmed
    split <;> rfl

end GoldilocksAsm
