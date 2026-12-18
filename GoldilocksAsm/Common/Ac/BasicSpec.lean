module

public import GoldilocksAsm.Common.Ac.Basic
public import GoldilocksAsm.ToFrame.ExecutableSpec

/-! # The functions the calls of the AC share agree with the abstract specification

`Common/Ac/Basic.lean` gives the definitions the calls of the AC read the frame and the locks
through a form that runs on the abstract value of a concrete state. This file proves that each
agrees with the definition of the abstract specification, for the frame of a store the value is in
the abstraction relation with: membership in the tree of the frame and ancestry in it (`mem_frame`,
`frame_anc_iff`), the viable tree (`viableTree_iff`), the viable ancestor (`viableAncestor_root`),
the depth (`depth_eq`), the deepest block of a set (`deepest_root`), the live locks
(`liveLocks_iff`), and the test that the node has joined (`joined_iff`). It also proves that moving
the current slot keeps the abstraction relation of the AC state (`AbsAC.advanceSlot`). Nothing here
depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-! ## Ancestry on a tree -/

/-- `anc` finds only ancestors that are blocks of the tree. -/
theorem anc_mem_left :
    ∀ {t : List (Nat × Option Nat)} {a b : Nat}, anc t a b = true → a ∈ t.map Prod.fst
  | [], _, _, h => absurd h Bool.false_ne_true
  | (r, p) :: l, a, b, h => by
    rw [anc_cons] at h
    by_cases e : b = r
    · rw [ite_eq_left e, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · rw [h, e]; exact List.mem_cons_self
      · cases p with
        | none => exact absurd h Bool.false_ne_true
        | some q => exact List.mem_cons_of_mem _ (anc_mem_left h)
    · rw [ite_eq_right e] at h
      exact List.mem_cons_of_mem _ (anc_mem_left h)

/-- The newest block of a tree is an ancestor of itself alone. -/
theorem anc_newest {r : Nat} {p : Option Nat} {l : List (Nat × Option Nat)}
    (hw : ParentsFirst ((r, p) :: l)) {b : Nat} (h : anc ((r, p) :: l) r b = true) : b = r := by
  by_cases e : b = r
  · exact e
  · rw [anc_cons, ite_eq_right e] at h
    exact absurd (anc_mem_left h) hw.1

/-- Two blocks of a tree that are ancestors of each other are one block. -/
theorem anc_antisymm : ∀ (t : List (Nat × Option Nat)), ParentsFirst t → ∀ {a b : Nat},
    anc t a b = true → anc t b a = true → a = b
  | [], _, _, _, h, _ => absurd h Bool.false_ne_true
  | (r, p) :: l, hw, a, b, h1, h2 => by
    by_cases eb : b = r
    · rw [eb] at h2 ⊢; exact anc_newest hw h2
    · by_cases ea : a = r
      · rw [ea] at h1; exact absurd (anc_newest hw h1) eb
      · rw [anc_cons, ite_eq_right eb] at h1
        rw [anc_cons, ite_eq_right ea] at h2
        exact anc_antisymm l hw.2.2 h1 h2

/-- The roots of a tree are distinct. -/
theorem roots_nodup : ∀ (t : List (Nat × Option Nat)), ParentsFirst t → (t.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (_, _) :: l, hw => List.nodup_cons.2 ⟨hw.1, roots_nodup l hw.2.2⟩

/-- What `firstAncestor` finds is an ancestor that satisfies the test, and every ancestor that
satisfies the test is an ancestor of it. -/
theorem firstAncestor_some (c : Nat → Bool) : ∀ (t : List (Nat × Option Nat)), ParentsFirst t →
    ∀ (b x : Nat), firstAncestor c t b = some x →
      anc t x b = true ∧ c x = true ∧ ∀ a, anc t a b = true → c a = true → anc t a x = true
  | [], _, _, _, h => nomatch h
  | (r, p) :: l, hw, b, x, h => by
    rw [firstAncestor_cons] at h
    by_cases e : b = r
    · rw [ite_eq_left e] at h
      rw [e]
      by_cases hc : c r = true
      · rw [ite_eq_left hc] at h
        cases h
        refine ⟨?_, hc, fun a ha _ => ha⟩
        rw [anc_cons, ite_eq_left rfl, Bool.or_eq_true, decide_eq_true_eq]
        exact .inl rfl
      · rw [ite_eq_right hc] at h
        cases p with
        | none => exact nomatch h
        | some q =>
          obtain ⟨h1, h2, h3⟩ := firstAncestor_some c l hw.2.2 q x h
          have hxr : x ≠ r := fun e => hw.1 (e ▸ anc_mem_left h1)
          refine ⟨?_, h2, fun a ha hca => ?_⟩
          · rw [anc_cons, ite_eq_left rfl, Bool.or_eq_true]
            exact .inr h1
          · rw [anc_cons, ite_eq_left rfl, Bool.or_eq_true, decide_eq_true_eq] at ha
            rw [anc_cons, ite_eq_right hxr]
            rcases ha with ha | ha
            · rw [ha] at hca; exact absurd hca hc
            · exact h3 a ha hca
    · rw [ite_eq_right e] at h
      obtain ⟨h1, h2, h3⟩ := firstAncestor_some c l hw.2.2 b x h
      have hxr : x ≠ r := fun e => hw.1 (e ▸ anc_mem_left h1)
      refine ⟨?_, h2, fun a ha hca => ?_⟩
      · rw [anc_cons, ite_eq_right e]; exact h1
      · rw [anc_cons, ite_eq_right e] at ha
        rw [anc_cons, ite_eq_right hxr]
        exact h3 a ha hca

/-- When `firstAncestor` finds none, no ancestor satisfies the test. -/
theorem firstAncestor_none (c : Nat → Bool) : ∀ (t : List (Nat × Option Nat)) (b : Nat),
    firstAncestor c t b = none → ∀ a, anc t a b = true → c a = false
  | [], _, _, _, ha => absurd ha Bool.false_ne_true
  | (r, p) :: l, b, h, a, ha => by
    rw [firstAncestor_cons] at h
    rw [anc_cons] at ha
    by_cases e : b = r
    · rw [ite_eq_left e] at h ha
      by_cases hc : c r = true
      · rw [ite_eq_left hc] at h; exact nomatch h
      · rw [ite_eq_right hc] at h
        rw [Bool.or_eq_true, decide_eq_true_eq] at ha
        rcases ha with ha | ha
        · rw [ha, e]; exact Bool.eq_false_iff.2 hc
        · cases p with
          | none => exact absurd ha Bool.false_ne_true
          | some q => exact firstAncestor_none c l q h a ha
    · rw [ite_eq_right e] at h ha
      exact firstAncestor_none c l b h a ha

/-! ## The tree of the frame of a store -/

section Frame

variable {P : Params} {ACP : Type} {v : AbsValue P.n} {st : Store P ACP}

/-- A block is in the tree of the frame exactly when the store holds it and `inFrame` says so of
its root. -/
theorem mem_frame (hv : AbsD v st) (hw : ParentsFirst v.tree) {X : NodeBlock P ACP} :
    X ∈ (Store.toFrame st).tree ↔ st.blocks X.root = some X ∧ inFrame v X.root = true :=
  ⟨fun h => ⟨h.1, (extends_iff hv hw h.1).1 h.2⟩, fun h => ⟨h.1, (extends_iff hv hw h.1).2 h.2⟩⟩

/-- `F` is in the tree of the frame. -/
theorem frame_F (hv : AbsD v st) : st.F ∈ (Store.toFrame st).tree :=
  ⟨hv.2.2.2.1.2, .refl⟩

/-- Two blocks of the tree of the frame with one root are one block. -/
theorem frame_root_inj {X Y : NodeBlock P ACP} (hX : X ∈ (Store.toFrame st).tree)
    (hY : Y ∈ (Store.toFrame st).tree) (e : X.root = Y.root) : X = Y := by
  have h1 : st.blocks X.root = some X := hX.1
  have h2 : st.blocks Y.root = some Y := hY.1
  rw [e, h2] at h1
  exact (Option.some.inj h1).symm

/-- A root `inFrame` accepts is the root of a block of the tree of the frame. -/
theorem frame_of_root (hv : AbsD v st) (hw : ParentsFirst v.tree) {r : Nat}
    (h : inFrame v r = true) : ∃ X ∈ (Store.toFrame st).tree, X.root = r := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 ((hv.2.1.1 r).2 (anc_mem h))
  have hr := hv.2.1.root hX
  exact ⟨X, (mem_frame hv hw).2 ⟨by rw [hr]; exact hX, by rw [hr]; exact h⟩, hr⟩

/-- The root of a block of the tree of the frame is a root of the tree of the value. -/
theorem frame_root_mem (hv : AbsD v st) {X : NodeBlock P ACP}
    (hX : X ∈ (Store.toFrame st).tree) : ∃ e ∈ v.tree, e.1 = X.root := by
  have h1 : st.blocks X.root = some X := hX.1
  exact List.mem_map.1 ((hv.2.1.1 _).1 (by rw [h1]; rfl))

/-- Of two blocks one of which is an ancestor of the other in the tree of the frame, both are
in that tree or neither is. -/
theorem frame_anc_mem {X Y : NodeBlock P ACP} (h : (Store.toFrame st).Anc X Y) :
    X ∈ (Store.toFrame st).tree ↔ Y ∈ (Store.toFrame st).tree := by
  rcases Relation.ReflTransGen.cases_head h with e | ⟨c, hc, -⟩
  · rw [e]
  · rcases Relation.ReflTransGen.cases_tail h with e | ⟨c', -, hc'⟩
    · rw [e]
    · exact ⟨fun _ => hc'.2.1, fun _ => hc.1⟩

/-- Ancestry in the tree of the frame, between two of its blocks, is what `anc` computes on the
tree of the value. -/
theorem frame_anc_iff (hv : AbsD v st) (hw : ParentsFirst v.tree) {X Y : NodeBlock P ACP}
    (hX : X ∈ (Store.toFrame st).tree) (hY : Y ∈ (Store.toFrame st).tree) :
    (Store.toFrame st).Anc X Y ↔ anc v.tree X.root Y.root = true := by
  have lift : ∀ Z, st.Anc X Z → (Store.toFrame st).Anc X Z := by
    intro Z h
    have hFX : st.Anc st.F X := hX.2
    induction h with
    | refl => exact .refl
    | tail hab hbc ih =>
      exact .tail ih ⟨⟨hbc.1, hFX.trans hab⟩, ⟨hbc.2.1, (hFX.trans hab).tail hbc⟩, hbc.2.2⟩
  have down : ∀ Z, (Store.toFrame st).Anc X Z → st.Anc X Z := by
    intro Z h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .tail ih ⟨hbc.1.1, hbc.2.1.1, hbc.2.2⟩
  rw [← anc_iff hv.2.1 hw hX.1 hY.1]
  exact ⟨down Y, lift Y⟩

/-- `F` is an ancestor of itself on the tree of the value. -/
theorem anc_F_F (hv : AbsD v st) (hw : ParentsFirst v.tree) : anc v.tree v.F v.F = true := by
  have h := (frame_anc_iff hv hw (frame_F hv) (frame_F hv)).1 .refl
  rw [← hv.2.2.2.1.1] at h
  exact h

/-- A block of the tree of the frame is in the viable tree of the whole tree exactly when
`inViableTree` says so of its root. -/
theorem viableTree_iff (hv : AbsD v st) (hw : ParentsFirst v.tree) {X : NodeBlock P ACP}
    (hX : X ∈ (Store.toFrame st).tree) :
    X ∈ (Store.toFrame st).viableTree (Store.toFrame st).tree ↔
      inViableTree v X.root = true := by
  have hF := toFrameExecutable_absValue hv hw
  have hin : inFrame v X.root = true := ((mem_frame hv hw).1 hX).2
  unfold inViableTree
  rw [Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨-, -, W, hW, hWh, hXW⟩
    exact ⟨hin, W.root, (hF.viableHeads _).2 ⟨W, hWh, rfl⟩, (frame_anc_iff hv hw hX hW).1 hXW⟩
  · rintro ⟨-, w, hw', ha⟩
    obtain ⟨W, hWh, rfl⟩ := (hF.viableHeads w).1 hw'
    have hWm : W ∈ (Store.toFrame st).tree := ⟨hWh.1, hWh.2.1⟩
    have hFX : (Store.toFrame st).Anc (Store.toFrame st).F X :=
      (frame_anc_iff hv hw (frame_F hv) hX).2 (by rw [← hv.2.2.2.1.1]; exact hin)
    exact ⟨hX, hFX, W, hWm, hWh, (frame_anc_iff hv hw hX hWm).2 ha⟩

/-- A block of the tree of the frame is a candidate of the viable ancestor exactly when
`ancestorCandidate` says so of its root. -/
theorem candidate_iff (hv : AbsD v st) (hw : ParentsFirst v.tree) {X : NodeBlock P ACP}
    (hX : X ∈ (Store.toFrame st).tree) :
    (Store.toFrame st).AncestorCandidate X ↔ ancestorCandidate v X.root = true := by
  unfold Frame.AncestorCandidate ancestorCandidate
  rw [Bool.or_eq_true, ← viableTree_iff hv hw hX, hv.2.2.2.1.1,
    ← frame_anc_iff hv hw hX (frame_F hv)]
  rfl

/-- **The viable ancestor.** For a block of the tree of the frame, `viableAncestorValue` finds
the root of a block of that tree, and it is the root of the viable ancestor of the block. -/
theorem viableAncestor_root (hv : AbsD v st) (hw : ParentsFirst v.tree) {X : NodeBlock P ACP}
    (hX : X ∈ (Store.toFrame st).tree) :
    ∃ Y ∈ (Store.toFrame st).tree, viableAncestorValue v X.root = some Y.root ∧
      ((Store.toFrame st).viableAncestor X).root = Y.root := by
  have hFX : anc v.tree v.F X.root = true := ((mem_frame hv hw).1 hX).2
  have hcF : ancestorCandidate v v.F = true := by
    unfold ancestorCandidate; rw [anc_F_F hv hw]; rfl
  cases hx : viableAncestorValue v X.root with
  | none =>
    have h := firstAncestor_none _ _ _ hx v.F hFX
    rw [hcF] at h
    exact absurd h (by decide)
  | some x =>
    obtain ⟨h1, h2, h3⟩ := firstAncestor_some _ _ hw _ _ hx
    obtain ⟨Y, hY, rfl⟩ := frame_of_root hv hw (h3 v.F hFX hcF)
    have hYv : (Store.toFrame st).IsViableAncestor X Y := by
      refine ⟨(frame_anc_iff hv hw hY hX).2 h1, (candidate_iff hv hw hY).2 h2, fun A' hA' hc => ?_⟩
      have hA'm : A' ∈ (Store.toFrame st).tree := (frame_anc_mem hA').2 hX
      exact (frame_anc_iff hv hw hA'm hY).2
        (h3 _ ((frame_anc_iff hv hw hA'm hX).1 hA') ((candidate_iff hv hw hA'm).1 hc))
    refine ⟨Y, hY, rfl, ?_⟩
    have hex : ∃ A, (Store.toFrame st).IsViableAncestor X A := ⟨Y, hYv⟩
    unfold Frame.viableAncestor
    rw [dite_eq_left hex]
    have hZ := hex.choose_spec
    have hZm : hex.choose ∈ (Store.toFrame st).tree := (frame_anc_mem hZ.1).2 hX
    have a1 := (frame_anc_iff hv hw hY hZm).1 (hZ.2.2 Y hYv.1 hYv.2.1)
    have a2 := (frame_anc_iff hv hw hZm hY).1 (hYv.2.2 _ hZ.1 hZ.2.1)
    exact anc_antisymm _ hw a2 a1

end Frame

/-! ## The depth, the deepest block and the locks -/

section Locks

variable {P : Params} {v : AbsValue P.n} {st : Store P (AC.Payload P.n)}

/-- **The depth.** The depth of a block of the tree of the frame is what `depthValue` computes
for its root. -/
theorem depth_eq (hv : AbsD v st) (hw : ParentsFirst v.tree)
    {X : NodeBlock P (AC.Payload P.n)} (hX : X ∈ (Store.toFrame st).tree) :
    AC.depth (Store.toFrame st) X = depthValue v X.root := by
  have hset : (fun A : NodeBlock P (AC.Payload P.n) => A.root) ''
      {A | (Store.toFrame st).Anc A X} =
      ↑((v.tree.filter fun e => inFrame v e.1 && anc v.tree e.1 X.root).map Prod.fst).toFinset := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map,
      List.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hAm : A ∈ (Store.toFrame st).tree := (frame_anc_mem hA).2 hX
      obtain ⟨e, he, her⟩ := frame_root_mem hv hAm
      exact ⟨e, ⟨he, by rw [her]; exact ((mem_frame hv hw).1 hAm).2,
        by rw [her]; exact (frame_anc_iff hv hw hAm hX).1 hA⟩, her⟩
    · rintro ⟨e, ⟨-, h1, h2⟩, rfl⟩
      obtain ⟨A, hA, hr⟩ := frame_of_root hv hw h1
      exact ⟨A, (frame_anc_iff hv hw hA hX).2 (by rw [hr]; exact h2), hr⟩
  have hinj : Set.InjOn (fun A : NodeBlock P (AC.Payload P.n) => A.root)
      {A | (Store.toFrame st).Anc A X} := fun A hA C hC e =>
    frame_root_inj ((frame_anc_mem hA).2 hX) ((frame_anc_mem hC).2 hX) e
  unfold AC.depth depthValue
  rw [← hinj.ncard_image, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((roots_nodup _ hw).sublist (List.filter_sublist.map _)),
    List.length_map]

/-- **The deepest block.** For roots `R` of blocks of the tree of the frame and the set `S` of
the blocks of that tree with a root in `R`: the deepest block of `S`, if there is one, is in the
tree of the frame, and its root is what `deepestValue` finds in `R`. -/
theorem deepest_root (hv : AbsD v st) (hw : ParentsFirst v.tree) {R : List Nat}
    (hR : ∀ r ∈ R, inFrame v r = true) {S : Set (NodeBlock P (AC.Payload P.n))}
    (hS : ∀ X, X ∈ S ↔ X ∈ (Store.toFrame st).tree ∧ X.root ∈ R) :
    (∀ X, AC.deepest (Store.toFrame st) S = some X → X ∈ (Store.toFrame st).tree) ∧
      (AC.deepest (Store.toFrame st) S).map (fun X => X.root) = deepestValue v R := by
  let Pv : Nat → Prop := fun b => b ∈ R ∧ ∀ c ∈ R,
    (c = b ∨ depthValue v c < depthValue v b) ∨ (depthValue v c = depthValue v b ∧ b < c)
  have hD : ∀ X, AC.IsDeepest (Store.toFrame st) S X ↔ X ∈ (Store.toFrame st).tree ∧ Pv X.root := by
    intro X
    constructor
    · rintro ⟨hXS, hall⟩
      obtain ⟨hXm, hXR⟩ := (hS X).1 hXS
      refine ⟨hXm, hXR, fun c hc => ?_⟩
      obtain ⟨C, hC, rfl⟩ := frame_of_root hv hw (hR c hc)
      by_cases e : C = X
      · exact .inl (.inl (by rw [e]))
      · have h := hall C ((hS C).2 ⟨hC, hc⟩) e
        rw [depth_eq hv hw hC, depth_eq hv hw hXm] at h
        rcases h with h | h
        · exact .inl (.inr h)
        · exact .inr h
    · rintro ⟨hXm, hXR, hall⟩
      refine ⟨(hS X).2 ⟨hXm, hXR⟩, fun C hC e => ?_⟩
      obtain ⟨hCm, hCR⟩ := (hS C).1 hC
      rw [depth_eq hv hw hCm, depth_eq hv hw hXm]
      rcases hall _ hCR with (h | h) | h
      · exact absurd (frame_root_inj hCm hXm h) e
      · exact .inl h
      · exact .inr h
  have hpred : ∀ b, (R.all fun c =>
      c == b || decide (depthValue v c < depthValue v b) ||
        (depthValue v c == depthValue v b && decide (b < c))) = true ↔
      ∀ c ∈ R, (c = b ∨ depthValue v c < depthValue v b) ∨
        (depthValue v c = depthValue v b ∧ b < c) := by
    intro b
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
  have hsome : ∀ b, deepestValue v R = some b → Pv b := by
    intro b h
    unfold deepestValue at h
    have hp := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h, (hpred b).1 hp⟩
  have hnone : deepestValue v R = none → ∀ b, ¬ Pv b := by
    intro h b hb
    unfold deepestValue at h
    exact List.find?_eq_none.1 h b hb.1 ((hpred b).2 hb.2)
  have huniq : ∀ b b', Pv b → Pv b' → b = b' := by
    intro b b' hb hb'
    have h1 := hb.2 b' hb'.1
    have h2 := hb'.2 b hb.1
    omega
  unfold AC.deepest
  by_cases hex : ∃ X, AC.IsDeepest (Store.toFrame st) S X
  · rw [dite_eq_left hex]
    have hc := (hD _).1 hex.choose_spec
    refine ⟨fun X hX => (Option.some.inj hX) ▸ hc.1, ?_⟩
    cases hf : deepestValue v R with
    | none => exact absurd hc.2 (hnone hf _)
    | some b =>
      exact congrArg some (huniq _ _ hc.2 (hsome b hf))
  · rw [dite_eq_right hex]
    refine ⟨fun X hX => absurd hX (Option.some_ne_none X).symm, ?_⟩
    cases hf : deepestValue v R with
    | none => rfl
    | some b =>
      have hp := hsome b hf
      obtain ⟨X, hX, rfl⟩ := frame_of_root hv hw (hR b hp.1)
      exact absurd ⟨X, (hD X).2 ⟨hX, hp⟩⟩ hex

end Locks

section Time

variable (sp : AC.ACParams)

/-- The slot of a time between the start of the slot `s` and the start of the next is `s`. -/
theorem slot_of_range {t : Time} {s : Nat} (h1 : 4 * sp.Δ * (s : Int) ≤ t)
    (h2 : t < 4 * sp.Δ * ((s : Int) + 1)) : sp.slot t = s := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have h4 : (1 : Int) ≤ 4 * sp.Δ := by
    have : (0 : Int) < sp.Δ := hΔ
    omega
  show Nat.findGreatest (fun s' => sp.toParams.slotTime s' ≤ t) t.toNat = s
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => by rw [sp.slotTime_eq]; exact h1, fun n hn _ hP => ?_⟩
  · have h5 : 1 * (s : Int) ≤ 4 * sp.Δ * (s : Int) :=
      Int.mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg s)
    rw [Int.one_mul] at h5
    have h6 : (s : Int) ≤ t := Int.le_trans h5 h1
    exact Int.le_toNat (Int.le_trans (Int.natCast_nonneg s) h6) |>.2 h6
  · rw [sp.slotTime_eq] at hP
    have h7 : 4 * sp.Δ * ((s : Int) + 1) ≤ 4 * sp.Δ * (n : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact absurd (Int.lt_of_lt_of_le h2 h7) (Int.not_lt.2 hP)

variable {sp}
variable {v : AbsValue sp.n} {st : Store sp.toParams (AC.Payload sp.n)}

/-- **The live locks.** At a time of the slot `s`, the live locks of the locks `locks` are those
`liveLocksValue` computes. -/
theorem liveLocks_iff (hv : AbsD v st) (hw : ParentsFirst v.tree) {locks : List AC.Lock}
    {t : Time} {s : Nat} (hs : sp.slot t = s) (l' : AC.Lock) :
    l' ∈ AC.liveLocks sp {l | l ∈ locks} (Store.toFrame st) t ↔
      l' ∈ liveLocksValue v locks s := by
  unfold AC.liveLocks liveLocksValue
  simp only [Set.mem_ofPred_eq, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, X, hX, hr, hlive, rfl⟩
    obtain ⟨Y, -, hval, hroot⟩ := viableAncestor_root hv hw hX
    refine ⟨l, hl, ?_⟩
    have hc : inFrame v l.block = true ∧ s ≤ l.expiry :=
      ⟨by rw [← hr]; exact ((mem_frame hv hw).1 hX).2, by rw [← hs]; exact hlive⟩
    rw [ite_eq_left hc, ← hr, hval, hroot]
    rfl
  · rintro ⟨l, hl, h⟩
    by_cases hc : inFrame v l.block = true ∧ s ≤ l.expiry
    · rw [ite_eq_left hc] at h
      obtain ⟨X, hX, hr⟩ := frame_of_root hv hw hc.1
      obtain ⟨Y, -, hval, hroot⟩ := viableAncestor_root hv hw hX
      rw [← hr, hval] at h
      cases h
      exact ⟨l, hl, X, hX, hr, by show sp.slot t ≤ l.expiry; rw [hs]; exact hc.2, by rw [hroot]⟩
    · rw [ite_eq_right hc] at h
      exact nomatch h

/-- The block of each lock `liveLocksValue` computes is in the tree of the frame. -/
theorem liveLocksValue_inFrame (hv : AbsD v st) (hw : ParentsFirst v.tree)
    {locks : List AC.Lock} {s : Nat} {l' : AC.Lock} (h : l' ∈ liveLocksValue v locks s) :
    inFrame v l'.block = true := by
  unfold liveLocksValue at h
  obtain ⟨l, -, h⟩ := List.mem_filterMap.1 h
  by_cases hc : inFrame v l.block = true ∧ s ≤ l.expiry
  · rw [ite_eq_left hc] at h
    obtain ⟨X, hX, hr⟩ := frame_of_root hv hw hc.1
    obtain ⟨Y, hY, hval, -⟩ := viableAncestor_root hv hw hX
    rw [← hr, hval] at h
    cases h
    exact ((mem_frame hv hw).1 hY).2
  · rw [ite_eq_right hc] at h
    exact nomatch h

/-- **The test that the node has joined.** At a time of the slot `s`, the node has joined
exactly when `joinedValue` says so. -/
theorem joined_iff {w : AbsNodeValue sp.n} {A : AC.ACState sp.n} (hA : AbsAC w A) {t : Time}
    {s : Nat} (hs : sp.slot t = s) : AC.joined sp A t ↔ joinedValue sp w s = true := by
  unfold AC.joined joinedValue
  rw [hA.restartTime, hs]
  cases w.restartTime with
  | none => exact ⟨fun _ => rfl, fun _ => bot_le⟩
  | some r =>
    show (((r : Int) : Time) : WithBot Time) ≤ ((sp.ts ((s : Int) - 1) : Time) : WithBot Time) ↔
      decide ((r : Int) ≤ 4 * sp.Δ * ((s : Int) - 1)) = true
    rw [WithBot.coe_le_coe, decide_eq_true_eq]
    rfl

end Time

/-! ## Moving the current slot -/

/-- **Moving the current slot keeps the abstraction relation of the AC state**: a value in the
relation with an AC state is still in the relation with it after `advanceSlot` to a slot that is not
before `m`. -/
theorem AbsAC.advanceSlot {n : Nat} {v : AbsNodeValue n} {A : AC.ACState n} (hA : AbsAC v A)
    {s : Nat} (hm : v.m ≤ s) : AbsAC (advanceSlot v s) A := by
  refine
    { pool := ?_
      poolBefore := fun h0 => ?_
      entriesAfter := fun s' h => hA.entriesAfter s' (Nat.lt_of_le_of_lt hm h)
      saved := ?_
      savedAfter := fun j h => hA.savedAfter j (by
        have h' : (s : Int) ≤ j := h
        omega)
      locks := hA.locks
      latestConfirmed := hA.latestConfirmed
      votedSlot := hA.votedSlot
      restartTime := hA.restartTime
      stamps := hA.stamps }
  · show A.entries s = if s = v.m then v.pool else []
    by_cases e : s = v.m
    · rw [ite_eq_left e, e]; exact hA.pool
    · rw [ite_eq_right e]; exact hA.entriesAfter s (by omega)
  · have h0' : 0 < s := h0
    show A.entries (s - 1) =
      if s = v.m then v.poolBefore else if s = v.m + 1 then v.pool else []
    by_cases e : s = v.m
    · rw [ite_eq_left e, e]; exact hA.poolBefore (by omega)
    · rw [ite_eq_right e]
      by_cases e2 : s = v.m + 1
      · rw [ite_eq_left e2, show s - 1 = v.m by omega]; exact hA.pool
      · rw [ite_eq_right e2]; exact hA.entriesAfter _ (by omega)
  · show ((List.range lockWindowLimit).map fun i => v.saved[i + (s - v.m)]?.join) =
      (List.range lockWindowLimit).map fun (i : Nat) =>
        A.saved ((s : Int) - (lockWindowLimit : Int) + (i : Int))
    have hsv : v.saved = (List.range lockWindowLimit).map fun (i : Nat) =>
        A.saved ((v.m : Int) - (lockWindowLimit : Int) + (i : Int)) := by
      rw [hA.saved]; rfl
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [hsv, List.getElem?_map]
    by_cases c : i + (s - v.m) < lockWindowLimit
    · rw [List.getElem?_range c]
      show A.saved _ = A.saved _
      congr 1
      omega
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
      exact (hA.savedAfter _ (by omega)).symm

/-- After the current slot is moved to `s`, the pool of the slot before holds votes of the slot `s −
1`, when the two pools held votes of their slots. -/
theorem advanceSlot_slots {n : Nat} {v : AbsNodeValue n} (s : Nat)
    (hpb : ∀ x ∈ v.poolBefore, x.1.slot = v.m - 1) (hpl : ∀ x ∈ v.pool, x.1.slot = v.m) :
    ∀ x ∈ (advanceSlot v s).poolBefore, x.1.slot = s - 1 := by
  intro x hx
  have hx' : x ∈ (if s = v.m then v.poolBefore else
      if s = v.m + 1 then v.pool else []) := hx
  by_cases e : s = v.m
  · rw [ite_eq_left e] at hx'
    rw [hpb x hx', e]
  · rw [ite_eq_right e] at hx'
    by_cases e2 : s = v.m + 1
    · rw [ite_eq_left e2] at hx'
      rw [hpl x hx', e2]
      rfl
    · rw [ite_eq_right e2] at hx'
      exact nomatch hx'

/-- Moving the current slot to the slot it is at keeps the pool of the slot before. -/
theorem advanceSlot_poolBefore {n : Nat} {v : AbsNodeValue n} {s : Nat} (hm : v.m = s) :
    (advanceSlot v s).poolBefore = v.poolBefore :=
  ite_eq_left hm.symm

end GoldilocksAsm
