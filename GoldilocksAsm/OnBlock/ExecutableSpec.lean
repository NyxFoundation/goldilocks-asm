module

public import GoldilocksAsm.OnBlock.Executable

/-! # The block handler on abstract values agrees with the abstract specification

`onBlockExecutable` (`OnBlock/Executable.lean`) computes the block handler on the abstract value of
a concrete state. This file proves `onBlockExecutable_spec`: for a concrete state that satisfies the
representation invariant, every store `st` the concrete state is in the abstraction relation with,
and every block `blk` that has the fields of the abstract value of the block argument, the function
rejects exactly when `Store.onBlock st blk` is none or a capacity is exceeded, and when it accepts,
every concrete state whose abstract value is the value it returns is in the abstraction relation
with the store `Store.onBlock st blk` returns.

The proof has four parts. The state transition does not tell apart two chain states that are the
same as far as a concrete state keeps them (`SameChain.stateTransition`). Ancestry among the blocks
a store holds is what `anc` computes on the tree of the concrete state (`anc_iff`).
`Store.updateFinality` and `Store.addAtts` change the store as `newJ`, `newF` and `addList` say
(`upJ_tracks`, `upF_tracks`, `addAtts_eq`). And these give the theorem on abstract values
(`onBlockExecutable_absValue`), from which the theorem on concrete states follows. Nothing here
depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

variable {P : Params} {ACP : Type}

/-! ## The state transition and `SameChain` -/

/-- Replacing `fin` by a function that agrees with it at the pending heights gives a chain state
that is the same as far as a concrete state keeps it. -/
theorem SameChain.intro {n : Nat} {σ : FG.ChainState n} (f : Nat → Finset (Fin n))
    (h : ∀ p ∈ σ.pending, σ.fin p.1 = f p.1) : SameChain σ { σ with fin := f } :=
  ⟨rfl, h⟩

/-- Two chain states that are the same as far as a concrete state keeps them differ in `fin` alone,
and there only away from the pending heights. -/
theorem SameChain.elim {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) :
    ∃ f, τ = { σ with fin := f } ∧ ∀ p ∈ σ.pending, σ.fin p.1 = f p.1 :=
  ⟨τ.fin, h.1.symm, h.2⟩

/-- What a concrete state keeps of a chain state is the same as far as a concrete state keeps it. -/
theorem SameChain.kept {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) : SameChain
    (kept σ) τ := by
  obtain ⟨f, rfl, hf⟩ := h.elim
  refine ⟨rfl, fun p hp => ?_⟩
  have : ∃ q ∈ σ.pending, q.1 = p.1 := ⟨p, hp, rfl⟩
  show (if ∃ q ∈ σ.pending, q.1 = p.1 then σ.fin p.1 else ∅) = f p.1
  rw [ite_eq_left this]; exact hf p hp

theorem SameChain.processAtt {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) (a : FG.Att n) :
    SameChain (σ.processAtt a) (τ.processAtt a) := by
  obtain ⟨f, rfl, hf⟩ := h.elim
  have key : ∀ p ∈ σ.pending, ∀ q ∈ σ.pending,
      Function.update σ.fin p.1 (insert a.val (σ.fin p.1)) q.1 =
        Function.update f p.1 (insert a.val (f p.1)) q.1 := by
    intro p hp q hq
    by_cases e : q.1 = p.1
    · rw [e, Function.update_self, Function.update_self, hf p hp]
    · rw [Function.update_of_ne e, Function.update_of_ne e, hf q hq]
  unfold FG.ChainState.processAtt
  cases a.fin with
  | none =>
    dsimp only
    by_cases c : a.h = σ.h ∧ a.T = σ.Th
    · rw [ite_eq_left c, ite_eq_left c]; exact ⟨rfl, hf⟩
    · rw [ite_eq_right c, ite_eq_right c]; exact ⟨rfl, hf⟩
  | some p =>
    dsimp only
    by_cases hp : p ∈ σ.pending
    · rw [ite_eq_left hp, ite_eq_left hp]
      by_cases c : a.h = σ.h ∧ a.T = σ.Th
      · rw [ite_eq_left c, ite_eq_left c]; exact ⟨rfl, key p hp⟩
      · rw [ite_eq_right c, ite_eq_right c]; exact ⟨rfl, key p hp⟩
    · rw [ite_eq_right hp, ite_eq_right hp]
      by_cases c : a.h = σ.h ∧ a.T = σ.Th
      · rw [ite_eq_left c, ite_eq_left c]; exact ⟨rfl, hf⟩
      · rw [ite_eq_right c, ite_eq_right c]; exact ⟨rfl, hf⟩

theorem SameChain.foldl {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ)
    (l : List (FG.Att n)) :
    SameChain (l.foldl FG.ChainState.processAtt σ) (l.foldl FG.ChainState.processAtt τ) := by
  induction l generalizing σ τ with
  | nil => exact h
  | cons a l ih => exact ih (h.processAtt a)

/-- Two folds over a list agree when their functions agree on the elements of the list. -/
theorem foldl_congr_mem {α β : Type} (g g' : β → α → β) :
    ∀ (l : List α) (b : β), (∀ b, ∀ x ∈ l, g b x = g' b x) → l.foldl g b = l.foldl g' b
  | [], _, _ => rfl
  | x :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b x List.mem_cons_self]
    exact foldl_congr_mem g g' l _ fun b y hy => h b y (List.mem_cons_of_mem _ hy)

theorem SameChain.finalizePrune (gp : FG.FGParams) {σ τ : FG.ChainState gp.n} (h : SameChain σ τ) :
    SameChain (gp.finalizePrune σ) (gp.finalizePrune τ) := by
  obtain ⟨f, rfl, hf⟩ := h.elim
  have hb : gp.bestFinal { σ with fin := f } = gp.bestFinal σ := by
    unfold FG.FGParams.bestFinal
    refine foldl_congr_mem _ _ _ _ fun acc p hp => ?_
    show (if gp.q ≤ (f p.1).card then _ else _) = (if gp.q ≤ (σ.fin p.1).card then _ else _)
    rw [hf p hp]
  unfold FG.FGParams.finalizePrune
  rw [hb]
  cases gp.bestFinal σ with
  | none => exact ⟨rfl, fun p hp => hf p (List.mem_filter.1 hp).1⟩
  | some r => exact ⟨rfl, fun p hp => hf p (List.mem_filter.1 hp).1⟩

theorem SameChain.heightEvents (gp : FG.FGParams) {σ τ : FG.ChainState gp.n} (h : SameChain σ τ) :
    SameChain (gp.heightEvents σ) (gp.heightEvents τ) := by
  obtain ⟨f, e, hf⟩ := (h.finalizePrune gp).elim
  unfold FG.FGParams.heightEvents
  dsimp only
  rw [e]
  generalize gp.finalizePrune σ = ρ at hf ⊢
  by_cases c : gp.justifies ρ
  · have c' : gp.justifies { ρ with fin := f } := c
    rw [ite_eq_left c, ite_eq_left c']
    refine ⟨rfl, fun p hp => ?_⟩
    have hp' : p ∈ ρ.pending ++ [(ρ.h, ρ.Th)] := List.mem_of_mem_drop hp
    show Function.update ρ.fin ρ.h ∅ p.1 = Function.update f ρ.h ∅ p.1
    by_cases e : p.1 = ρ.h
    · rw [e, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      rcases List.mem_append.1 hp' with hq | hq
      · exact hf p hq
      · rw [List.mem_singleton] at hq; rw [hq] at e; exact absurd rfl e
  · have c' : ¬ gp.justifies { ρ with fin := f } := c
    rw [ite_eq_right c, ite_eq_right c']
    by_cases d : gp.timesOut ρ
    · have d' : gp.timesOut { ρ with fin := f } := d
      rw [ite_eq_left d, ite_eq_left d']; exact ⟨rfl, hf⟩
    · have d' : ¬ gp.timesOut { ρ with fin := f } := d
      rw [ite_eq_right d, ite_eq_right d']; exact ⟨rfl, hf⟩

/-- `stateTransition` respects `SameChain`. -/
theorem SameChain.stateTransition (gp : FG.FGParams) {σ τ : FG.ChainState gp.n} (h : SameChain σ τ)
    (b : FG.FGBlock gp.n) :
    (gp.stateTransition σ b = none ∧ gp.stateTransition τ b = none) ∨
    ∃ σ' τ', gp.stateTransition σ b = some σ' ∧ gp.stateTransition τ b = some τ' ∧
      SameChain σ' τ' := by
  obtain ⟨f, rfl, hf⟩ := h.elim
  unfold FG.FGParams.stateTransition
  by_cases c : σ.s < b.slot ∧ ∀ a ∈ b.atts, a.WellFormed ∧ σ.validAtt a
  · have c' : ({ σ with fin := f } : FG.ChainState gp.n).s < b.slot ∧
        ∀ a ∈ b.atts, a.WellFormed ∧ ({ σ with fin := f } : FG.ChainState gp.n).validAtt a := c
    rw [ite_eq_left c, ite_eq_left c']
    refine .inr ⟨_, _, rfl, rfl, SameChain.heightEvents gp ?_⟩
    have h1 : SameChain { σ with s := b.slot } { { σ with fin := f } with s := b.slot } := ⟨rfl, hf⟩
    obtain ⟨g, e, hg⟩ := (h1.foldl b.atts).elim
    rw [e]
    exact ⟨rfl, hg⟩
  · have c' : ¬ (({ σ with fin := f } : FG.ChainState gp.n).s < b.slot ∧
        ∀ a ∈ b.atts, a.WellFormed ∧ ({ σ with fin := f } : FG.ChainState gp.n).validAtt a) := c
    rw [ite_eq_right c, ite_eq_right c']
    exact .inl ⟨rfl, rfl⟩

/-- `anc` finds only blocks of the tree. -/
theorem anc_mem : ∀ {t : List (Nat × Option Nat)} {a b : Nat}, anc t a b = true → b ∈ t.map Prod.fst
  | [], _, _, h => absurd h Bool.false_ne_true
  | (r, p) :: l, a, b, h => by
    by_cases e : b = r
    · rw [e]; exact List.mem_cons_self
    · rw [anc_cons, ite_eq_right e] at h
      exact List.mem_cons_of_mem _ (anc_mem h)

/-- The blocks a store holds are those of the tree `t`: `blocks` has a block exactly at the roots
of `t`, and the block at each root has that `root` and the `parent` the tree gives it. -/
def Held (t : List (Nat × Option Nat)) (blocks : Nat → Option (NodeBlock P ACP)) : Prop :=
  (∀ r, (blocks r).isSome ↔ r ∈ t.map Prod.fst) ∧
  ∀ e ∈ t, ∃ X, blocks e.1 = some X ∧ X.root = e.1 ∧ X.parent = e.2

/-- The block a store holds at a root has that root. -/
theorem Held.root {t : List (Nat × Option Nat)} {blocks : Nat → Option (NodeBlock P ACP)}
    (h : Held t blocks) {r : Nat} {X : NodeBlock P ACP} (hX : blocks r = some X) : X.root = r := by
  have hr : r ∈ t.map Prod.fst := (h.1 r).1 (by rw [hX]; rfl)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨Y, hY, hr, -⟩ := h.2 e he
  rw [hX] at hY
  rw [Option.some.inj hY]; exact hr

theorem anc_iff_aux {t : List (Nat × Option Nat)} {blocks : Nat → Option (NodeBlock P ACP)}
    (h : Held t blocks) :
    ∀ (t' pre : List (Nat × Option Nat)), t = pre ++ t' → ParentsFirst t' →
      ∀ X Y : NodeBlock P ACP, blocks X.root = some X → blocks Y.root = some Y →
        Y.root ∈ t'.map Prod.fst →
        (Consensus.Goldilocks.Anc {Z | blocks Z.root = some Z} X Y ↔ anc t' X.root Y.root = true)
  | [], _, _, _, _, _, _, _, hy => absurd hy List.not_mem_nil
  | (r, p) :: l, pre, ht, hw, X, Y, hX, hY, hy => by
    obtain ⟨-, hp, hl⟩ := hw
    have ht' : t = (pre ++ [(r, p)]) ++ l := by rw [ht, List.append_assoc]; rfl
    by_cases e : Y.root = r
    · have hmem : (r, p) ∈ t := by
        rw [ht]; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨Y', hY', -, hpar⟩ := h.2 _ hmem
      dsimp only at hY' hpar
      rw [← e, hY] at hY'
      rw [← Option.some.inj hY'] at hpar
      rw [anc_cons, ite_eq_left e]
      constructor
      · intro hA
        rcases Relation.ReflTransGen.cases_tail hA with hxy | ⟨c, hc, hcS, -, hYp⟩
        · rw [hxy, Bool.or_eq_true, decide_eq_true_eq]; exact .inl rfl
        · have hq : p = some c.root := hpar.symm.trans hYp
          have hcl := hp _ hq
          subst hq
          rw [Bool.or_eq_true]
          exact .inr ((anc_iff_aux h l _ ht' hl X c hX hcS hcl).1 hc)
      · intro hb
        rw [Bool.or_eq_true, decide_eq_true_eq] at hb
        rcases hb with hab | hb
        · rw [hab, hY] at hX
          rw [Option.some.inj hX]; exact .refl
        · cases p with
          | none => exact absurd hb Bool.false_ne_true
          | some q =>
            have hql : q ∈ l.map Prod.fst := anc_mem hb
            have hqt : q ∈ t.map Prod.fst := by
              rw [ht', List.map_append]; exact List.mem_append_right _ hql
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((h.1 q).2 hqt)
            have hcr := h.root hc
            subst hcr
            exact .tail ((anc_iff_aux h l _ ht' hl X c hX hc hql).2 hb) ⟨hc, hY, hpar⟩
    · have hy' : Y.root ∈ l.map Prod.fst := by
        rcases List.mem_cons.1 hy with h1 | h1
        · exact absurd h1 e
        · exact h1
      rw [anc_cons, ite_eq_right e]
      exact anc_iff_aux h l _ ht' hl X Y hX hY hy'

/-- Ancestry among the held blocks is what `anc` computes on the tree. -/
theorem anc_iff {t : List (Nat × Option Nat)} {blocks : Nat → Option (NodeBlock P ACP)}
    (h : Held t blocks) (hw : ParentsFirst t) {X Y : NodeBlock P ACP}
    (hX : blocks X.root = some X) (hY : blocks Y.root = some Y) :
    Consensus.Goldilocks.Anc {Z | blocks Z.root = some Z} X Y ↔ anc t X.root Y.root = true :=
  anc_iff_aux h t [] rfl hw X Y hX hY ((h.1 _).1 (by rw [hY]; rfl))

/-! ## `Store.addAtts` -/

/-- `Store.addAtts` changes `atts` alone, to what `addList` computes. -/
theorem addAtts_eq (l : List (FG.Att P.n)) :
    ∀ s : Store P ACP, s.addAtts l = { s with atts := addList l s.atts } := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih =>
    intro s
    have h1 : s.addAtts (a :: l) = (s.onAttestation a).addAtts l := rfl
    rw [h1, ih]
    unfold Store.onAttestation
    by_cases c : a ∈ s.atts
    · rw [ite_eq_left c]
      show _ =
        ({ s with atts := addList l (if a ∈ s.atts then s.atts else s.atts ++ [a]) } : Store P ACP)
      rw [ite_eq_left c]
    · rw [ite_eq_right c]
      show _ =
        ({ s with atts := addList l (if a ∈ s.atts then s.atts else s.atts ++ [a]) } : Store P ACP)
      rw [ite_eq_right c]

/-! ## `Store.updateFinality` -/

open Classical in
/-- The first two steps of `Store.updateFinality`: `hmax`, then `J` and `hj`. -/
noncomputable def upJ (st : Store P ACP) (σ : FG.ChainState P.n) : Store P ACP :=
  let st₁ : Store P ACP := { st with hmax := max st.hmax σ.h }
  match st₁.blocks σ.J with
  | some X =>
      if st₁.Anc st₁.F X ∧ Store.LexLt (st₁.hj, st₁.J.root) (σ.hj, σ.J) then
        { st₁ with J := X, hj := σ.hj }
      else st₁
  | none => st₁

open Classical in
/-- The last step of `Store.updateFinality`: `F`. -/
noncomputable def upF (st₂ : Store P ACP) (σ : FG.ChainState P.n) : Store P ACP :=
  match st₂.blocks σ.F with
  | some X =>
      if st₂.Anc st₂.F X ∧ st₂.F ≠ X ∧ st₂.Anc X st₂.J ∧ st₂.HasViableDescendant X then
        { st₂ with F := X }
      else st₂
  | none => st₂

theorem updateFinality_eq (st : Store P ACP) (σ : FG.ChainState P.n) :
    Store.updateFinality st σ = upF (upJ st σ) σ := rfl

/-- What the function knows of a store, for `Store.updateFinality`. -/
def Tracks (t : List (Nat × Option Nat)) (hs : List (Nat × Nat)) (F J hj hmax : Nat)
    (s : Store P ACP) : Prop :=
  Held t s.blocks ∧ ParentsFirst t ∧
  (∀ e ∈ hs, (s.blocks e.1).isSome ∧ (s.σ e.1).h = e.2) ∧
  (∀ r, (s.blocks r).isSome → (r, (s.σ r).h) ∈ hs) ∧
  (s.F.root = F ∧ s.blocks s.F.root = some s.F) ∧ (s.J.root = J ∧ s.blocks s.J.root = some s.J) ∧
  s.hj = hj ∧ s.hmax = hmax

/-- `upJ` changes `hmax`, `J` and `hj` as `newJ` says, and nothing else. -/
theorem upJ_tracks {t : List (Nat × Option Nat)} {hs : List (Nat × Nat)} {F J hj hmax : Nat}
    {s : Store P ACP} (h : Tracks t hs F J hj hmax s) (σ : FG.ChainState P.n) :
    Tracks t hs F (newJ t F J hj σ.J σ.hj).1 (newJ t F J hj σ.J σ.hj).2 (max hmax σ.h) (upJ s σ) ∧
    (upJ s σ).blocks = s.blocks ∧ (upJ s σ).σ = s.σ ∧ (upJ s σ).atts = s.atts := by
  obtain ⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, hmx⟩ := h
  unfold upJ newJ
  dsimp only
  cases hX : s.blocks σ.J with
  | none =>
    have c : ¬ (anc t F σ.J = true ∧ (hj < σ.hj ∨ (hj = σ.hj ∧ J < σ.J))) := fun c => by
      have := (hH.1 _).2 (anc_mem c.1)
      rw [hX] at this; exact absurd this Bool.false_ne_true
    rw [ite_eq_right c]
    exact ⟨⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, by rw [← hmx]⟩, rfl, rfl, rfl⟩
  | some X =>
    have hXr := hH.root hX
    have hXb : s.blocks X.root = some X := by rw [hXr]; exact hX
    have ha : s.Anc s.F X ↔ anc t F σ.J = true := by
      rw [← hF, ← hXr]; exact anc_iff hH hw hFb hXb
    dsimp only
    by_cases c : anc t F σ.J = true ∧ (hj < σ.hj ∨ (hj = σ.hj ∧ J < σ.J))
    · have c' : ({ s with hmax := max s.hmax σ.h } : Store P ACP).Anc s.F X ∧
          Store.LexLt (s.hj, s.J.root) (σ.hj, σ.J) :=
        ⟨ha.2 c.1, by rw [hhj, hJ]; exact c.2⟩
      rw [ite_eq_left c, ite_eq_left c']
      exact ⟨⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hXr, hXb⟩, rfl, by rw [← hmx]⟩, rfl, rfl, rfl⟩
    · have c' : ¬ (({ s with hmax := max s.hmax σ.h } : Store P ACP).Anc s.F X ∧
          Store.LexLt (s.hj, s.J.root) (σ.hj, σ.J)) := fun d =>
        c ⟨ha.1 d.1, by have := d.2; rw [hhj, hJ] at this; exact this⟩
      rw [ite_eq_right c, ite_eq_right c']
      exact ⟨⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, by rw [← hmx]⟩, rfl, rfl, rfl⟩

/-- `upF` changes `F` as `newF` says, and nothing else. -/
theorem upF_tracks {t : List (Nat × Option Nat)} {hs : List (Nat × Nat)} {F J hj hmax : Nat}
    {s : Store P ACP} (h : Tracks t hs F J hj hmax s) (σ : FG.ChainState P.n) :
    Tracks t hs (newF t hs F J hj hmax σ.F) J hj hmax (upF s σ) ∧
    (upF s σ).blocks = s.blocks ∧ (upF s σ).σ = s.σ ∧ (upF s σ).atts = s.atts := by
  obtain ⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, hmx⟩ := h
  unfold upF newF
  cases hX : s.blocks σ.F with
  | none =>
    have c : ¬ (anc t F σ.F = true ∧ F ≠ σ.F ∧ anc t σ.F J = true ∧
        ∃ e ∈ hs, anc t σ.F e.1 = true ∧
          (hmax ≤ e.2 ∨ (e.2 + 1 = hmax ∧ (hj + 1 < hmax ∨ anc t J e.1 = true)))) := fun c => by
      have := (hH.1 _).2 (anc_mem c.1)
      rw [hX] at this; exact absurd this Bool.false_ne_true
    rw [ite_eq_right c]
    exact ⟨⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, hmx⟩, rfl, rfl, rfl⟩
  | some X =>
    have hXr := hH.root hX
    have hXb : s.blocks X.root = some X := by rw [hXr]; exact hX
    have a1 : s.Anc s.F X ↔ anc t F σ.F = true := by
      rw [← hF, ← hXr]; exact anc_iff hH hw hFb hXb
    have a2 : s.F ≠ X ↔ F ≠ σ.F := by
      rw [← hF, ← hXr]
      constructor
      · intro h1 h2; apply h1
        have := hFb; rw [h2, hXb] at this; exact (Option.some.inj this).symm
      · intro h1 h2; rw [h2] at h1; exact h1 rfl
    have a3 : s.Anc X s.J ↔ anc t σ.F J = true := by
      rw [← hJ, ← hXr]; exact anc_iff hH hw hXb hJb
    have a4 : s.HasViableDescendant X ↔ ∃ e ∈ hs, anc t σ.F e.1 = true ∧
        (hmax ≤ e.2 ∨ (e.2 + 1 = hmax ∧ (hj + 1 < hmax ∨ anc t J e.1 = true))) := by
      constructor
      · rintro ⟨Y, hY, hXY, hv⟩
        have hY' : s.blocks Y.root = some Y := hY
        refine ⟨(Y.root, (s.σ Y.root).h), hs2 _ (by rw [hY']; rfl), ?_, ?_⟩
        · rw [← hXr]; exact (anc_iff hH hw hXb hY').1 hXY
        · rcases hv with hv | ⟨hv1, hv2⟩
          · exact .inl (by rw [← hmx]; exact hv)
          · refine .inr ⟨by rw [← hmx]; exact hv1, ?_⟩
            rcases hv2 with hv2 | hv2
            · exact .inl (by rw [← hmx, ← hhj]; exact hv2)
            · exact .inr (by rw [← hJ]; exact (anc_iff hH hw hJb hY').1 hv2)
      · rintro ⟨e, he, hae, hv⟩
        obtain ⟨hsome, hh⟩ := hs1 e he
        obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 hsome
        have hYr := hH.root hY
        have hY' : s.blocks Y.root = some Y := by rw [hYr]; exact hY
        refine ⟨Y, hY', ?_, ?_⟩
        · refine (anc_iff hH hw hXb hY').2 ?_
          rw [hXr, hYr]; exact hae
        · show s.hmax ≤ (s.σ Y.root).h ∨
            ((s.σ Y.root).h + 1 = s.hmax ∧ (s.hj + 1 < s.hmax ∨ s.Anc s.J Y))
          rw [hYr, hh, hmx, hhj]
          rcases hv with hv | ⟨hv1, hv2⟩
          · exact .inl hv
          · refine .inr ⟨hv1, ?_⟩
            rcases hv2 with hv2 | hv2
            · exact .inl hv2
            · refine .inr ((anc_iff hH hw hJb hY').2 ?_)
              rw [hJ, hYr]; exact hv2
    dsimp only
    by_cases c : anc t F σ.F = true ∧ F ≠ σ.F ∧ anc t σ.F J = true ∧
        ∃ e ∈ hs, anc t σ.F e.1 = true ∧
          (hmax ≤ e.2 ∨ (e.2 + 1 = hmax ∧ (hj + 1 < hmax ∨ anc t J e.1 = true)))
    · have c' : s.Anc s.F X ∧ s.F ≠ X ∧ s.Anc X s.J ∧ s.HasViableDescendant X :=
        ⟨a1.2 c.1, a2.2 c.2.1, a3.2 c.2.2.1, a4.2 c.2.2.2⟩
      rw [ite_eq_left c, ite_eq_left c']
      exact ⟨⟨hH, hw, hs1, hs2, ⟨hXr, hXb⟩, ⟨hJ, hJb⟩, hhj, hmx⟩, rfl, rfl, rfl⟩
    · have c' : ¬ (s.Anc s.F X ∧ s.F ≠ X ∧ s.Anc X s.J ∧ s.HasViableDescendant X) := fun d =>
        c ⟨a1.1 d.1, a2.1 d.2.1, a3.1 d.2.2.1, a4.1 d.2.2.2⟩
      rw [ite_eq_right c, ite_eq_right c']
      exact ⟨⟨hH, hw, hs1, hs2, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, hmx⟩, rfl, rfl, rfl⟩

theorem SameChain.h_eq {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) : τ.h = σ.h :=
  (congrArg FG.ChainState.h h.1).symm

theorem SameChain.J_eq {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) : τ.J = σ.J :=
  (congrArg FG.ChainState.J h.1).symm

theorem SameChain.hj_eq {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) : τ.hj = σ.hj :=
  (congrArg FG.ChainState.hj h.1).symm

theorem SameChain.F_eq {n : Nat} {σ τ : FG.ChainState n} (h : SameChain σ τ) : τ.F = σ.F :=
  (congrArg FG.ChainState.F h.1).symm

theorem stateTransition_same (P : Params) {σ τ : FG.ChainState P.n} (h : SameChain σ τ)
    (b : FG.FGBlock P.n) :
    (chainStep P σ b = none ∧ P.fg.stateTransition τ b = none) ∨
    ∃ σ' τ' : FG.ChainState P.n, chainStep P σ b = some σ' ∧
      P.fg.stateTransition τ b = some τ' ∧ SameChain σ' τ' :=
  SameChain.stateTransition P.fg h b

/-- The abstraction relation, on the abstract value of a concrete state. -/
def AbsD (v : AbsValue P.n) (st : Store P ACP) : Prop :=
  v.atts = st.atts ∧ Held v.tree st.blocks ∧ (∀ e ∈ v.blocks, SameChain e.2.2 (st.σ e.1)) ∧
  (v.F = st.F.root ∧ st.blocks st.F.root = some st.F) ∧
  (v.J = st.J.root ∧ st.blocks st.J.root = some st.J) ∧ v.hj = st.hj ∧ v.hmax = st.hmax

/-- The roots of the tree of an abstract value are those of its blocks. -/
theorem mem_tree {n : Nat} (v : AbsValue n) (r : Nat) :
    r ∈ v.tree.map Prod.fst ↔ ∃ e ∈ v.blocks, e.1 = r := by
  simp only [AbsValue.tree, List.map_reverse, List.mem_reverse, List.map_map, List.mem_map,
    Function.comp]

/-! ## `Store.onBlock` -/

/-- `Store.onBlock` is none when the root is held, the parent is not, or `F` is not an ancestor. -/
theorem onBlock_reject {st : Store P ACP} {blk : NodeBlock P ACP} {pr : Nat}
    (hp : blk.parent = some pr)
    (h : (st.blocks blk.root).isSome ∨ (st.blocks pr).isNone ∨
      ¬ Consensus.Goldilocks.Anc (insert blk st.tree) st.F blk) : Store.onBlock st blk = none := by
  unfold Store.onBlock; rw [hp]; dsimp only; rw [ite_eq_left h]

/-- `Store.onBlock` is none when the state transition fails. -/
theorem onBlock_fail {st : Store P ACP} {blk : NodeBlock P ACP} {pr : Nat}
    (hp : blk.parent = some pr)
    (h : ¬ ((st.blocks blk.root).isSome ∨ (st.blocks pr).isNone ∨
      ¬ Consensus.Goldilocks.Anc (insert blk st.tree) st.F blk))
    (hs : P.fg.stateTransition (st.σ pr) blk.fgView = none) : Store.onBlock st blk = none := by
  unfold Store.onBlock; rw [hp]; dsimp only; rw [ite_eq_right h, hs]

/-- `Store.onBlock` otherwise: the block and its chain state are added, then
`Store.updateFinality`, then `Store.addAtts`. -/
theorem onBlock_ok {st : Store P ACP} {blk : NodeBlock P ACP} {pr : Nat}
    (hp : blk.parent = some pr)
    (h : ¬ ((st.blocks blk.root).isSome ∨ (st.blocks pr).isNone ∨
      ¬ Consensus.Goldilocks.Anc (insert blk st.tree) st.F blk))
    {σ' : FG.ChainState P.n} (hs : P.fg.stateTransition (st.σ pr) blk.fgView = some σ') :
    Store.onBlock st blk = some ((Store.updateFinality
      { st with blocks := Function.update st.blocks blk.root (some blk),
                σ := Function.update st.σ blk.root σ' } σ').addAtts blk.fgPayload) := by
  unfold Store.onBlock; rw [hp]; dsimp only; rw [ite_eq_right h, hs]

/-- Adding a block with a new root and a held parent: the store holds the tree with that block in
front, which is again one where parents come first. -/
theorem held_insert {t : List (Nat × Option Nat)} {st : Store P ACP} (hH : Held t st.blocks)
    (hw : ParentsFirst t) (blk : NodeBlock P ACP) {pr : Nat} (hp : blk.parent = some pr)
    (hnew : blk.root ∉ t.map Prod.fst) (hpr : pr ∈ t.map Prod.fst) :
    Held ((blk.root, some pr) :: t) (Function.update st.blocks blk.root (some blk)) ∧
    ParentsFirst ((blk.root, some pr) :: t) ∧
    insert blk st.tree = {Z | Function.update st.blocks blk.root (some blk) Z.root = some Z} := by
  have hno : st.blocks blk.root = none := by
    cases hb : st.blocks blk.root with
    | none => rfl
    | some X => exact absurd ((hH.1 _).1 (by rw [hb]; rfl)) hnew
  refine ⟨⟨fun r => ?_, fun e he => ?_⟩,
    ⟨hnew, fun q hq => by rw [← Option.some.inj hq]; exact hpr, hw⟩, ?_⟩
  · by_cases e : r = blk.root
    · rw [e, Function.update_self]
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · rw [Function.update_of_ne e, hH.1 r]
      exact ⟨fun h => List.mem_cons_of_mem _ h, fun h => by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h e
        · exact h⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨blk, Function.update_self .., rfl, hp⟩
    · obtain ⟨X, hX, hr, hpX⟩ := hH.2 e he
      have hne : e.1 ≠ blk.root := fun h => hnew (h ▸ List.mem_map_of_mem he)
      exact ⟨X, by rw [Function.update_of_ne hne]; exact hX, hr, hpX⟩
  · ext Z
    show Z = blk ∨ st.blocks Z.root = some Z ↔ _
    by_cases e : Z.root = blk.root
    · show _ ↔ Function.update st.blocks blk.root (some blk) Z.root = some Z
      rw [e, Function.update_self, hno]
      exact ⟨fun h => h.elim (fun h => by rw [h]) (fun h => absurd h (by simp)),
        fun h => .inl (Option.some.inj h).symm⟩
    · show _ ↔ Function.update st.blocks blk.root (some blk) Z.root = some Z
      rw [Function.update_of_ne e]
      exact ⟨fun h => h.elim (fun h => absurd (by rw [h]) e) id, .inr⟩

/-- The test of `Store.onBlock` that the block extends `F` is `anc` from `F` to its parent. -/
theorem anc_insert {t : List (Nat × Option Nat)} {st : Store P ACP} (hH : Held t st.blocks)
    (hw : ParentsFirst t) (blk : NodeBlock P ACP) {pr : Nat} (hp : blk.parent = some pr)
    (hnew : blk.root ∉ t.map Prod.fst) (hpr : pr ∈ t.map Prod.fst)
    (hFb : st.blocks st.F.root = some st.F) :
    Consensus.Goldilocks.Anc (insert blk st.tree) st.F blk ↔ anc t st.F.root pr = true := by
  obtain ⟨hH', hw', hS⟩ := held_insert hH hw blk hp hnew hpr
  have hFne : st.F.root ≠ blk.root := fun e => hnew (e ▸ (hH.1 _).1 (by rw [hFb]; rfl))
  rw [hS, anc_iff hH' hw' (X := st.F) (Y := blk)
    (by rw [Function.update_of_ne hFne]; exact hFb) (Function.update_self ..), anc_cons,
    ite_eq_left rfl, decide_eq_false hFne, Bool.false_or]

/-! ## The function agrees with `Store.onBlock` -/

/-- The theorem on abstract values: either the function rejects, and `Store.onBlock` is none or a
capacity is exceeded; or it accepts, `Store.onBlock` is some store, no capacity is exceeded, and the
value the function returns is in the abstraction relation with that store. -/
theorem onBlockExecutable_absValue {v : AbsValue P.n} {st : Store P ACP} (hv : AbsD v st)
    (hw : ParentsFirst v.tree) {a : BlockArg P.n} {blk : NodeBlock P ACP} (hb : a.Of blk) :
    (onBlockExecutable P v (some a) = none ∧
      (Store.onBlock st blk = none ∨ blockCapacity ≤ v.blocks.length ∨
        blockAttCapacity < blk.fgPayload.length ∨
        attCapacity < (st.addAtts blk.fgPayload).atts.length)) ∨
    ∃ v' st', onBlockExecutable P v (some a) = some v' ∧ Store.onBlock st blk = some st' ∧
      ¬ (blockCapacity ≤ v.blocks.length ∨ blockAttCapacity < blk.fgPayload.length ∨
        attCapacity < (st.addAtts blk.fgPayload).atts.length) ∧
      AbsD v' st' ∧ ParentsFirst v'.tree ∧ v'.blocks.length = v.blocks.length + 1 ∧
      v'.atts.length ≤ attCapacity := by
  obtain ⟨hat, hH, hS, ⟨hF, hFb⟩, ⟨hJ, hJb⟩, hhj, hmx⟩ := hv
  obtain ⟨ar, ap, as, apr, aat⟩ := a
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hb
  have hadd : (st.addAtts blk.fgPayload).atts = addList blk.fgPayload v.atts := by
    rw [addAtts_eq, hat]
  unfold onBlockExecutable
  dsimp only
  cases hp : blk.parent with
  | none =>
    refine .inl ⟨rfl, .inl ?_⟩
    unfold Store.onBlock; rw [hp]
  | some pr =>
    dsimp only
    rw [← hadd]
    by_cases c1 : blockCapacity ≤ v.blocks.length ∨ blockAttCapacity < blk.fgPayload.length ∨
        attCapacity < (st.addAtts blk.fgPayload).atts.length
    · rw [ite_eq_left c1]; exact .inl ⟨rfl, .inr c1⟩
    rw [ite_eq_right c1]
    by_cases c2 : blk.root ∈ v.tree.map Prod.fst
    · rw [ite_eq_left c2]
      exact .inl ⟨rfl, .inl (onBlock_reject hp (.inl ((hH.1 _).2 c2)))⟩
    rw [ite_eq_right c2]
    cases hf : v.blocks.find? (fun e => decide (e.1 = pr)) with
    | none =>
      refine .inl ⟨rfl, .inl (onBlock_reject hp (.inr (.inl ?_)))⟩
      have hno : pr ∉ v.tree.map Prod.fst := by
        intro hin
        obtain ⟨e, he, her⟩ := (mem_tree v pr).1 hin
        have := List.find?_eq_none.1 hf e he
        exact this (decide_eq_true her)
      cases hbp : st.blocks pr with
      | none => rfl
      | some X => exact absurd ((hH.1 pr).1 (by rw [hbp]; rfl)) hno
    | some e =>
      dsimp only
      have he : e ∈ v.blocks := List.mem_of_find?_eq_some hf
      have her : e.1 = pr := by
        have := List.find?_some hf
        exact of_decide_eq_true this
      have hprt : pr ∈ v.tree.map Prod.fst := (mem_tree v pr).2 ⟨e, he, her⟩
      have hanc := anc_insert hH hw blk hp c2 hprt hFb
      rw [← hF] at hanc
      by_cases c3 : anc v.tree v.F pr = true
      · rw [ite_eq_left c3]
        have hcond : ¬ ((st.blocks blk.root).isSome ∨ (st.blocks pr).isNone ∨
            ¬ Consensus.Goldilocks.Anc (insert blk st.tree) st.F blk) := by
          rintro (h | h | h)
          · exact c2 ((hH.1 _).1 h)
          · have := (hH.1 pr).2 hprt
            rw [Option.isNone_iff_eq_none.1 h] at this
            exact absurd this Bool.false_ne_true
          · exact h (hanc.2 c3)
        have hsc : SameChain e.2.2 (st.σ pr) := by rw [← her]; exact hS e he
        rcases stateTransition_same P hsc ⟨blk.root, blk.slot, blk.proposer, blk.fgPayload⟩ with
          ⟨h1, h2⟩ | ⟨σ', τ', h1, h2, hst⟩
        · rw [h1]; exact .inl ⟨rfl, .inl (onBlock_fail hp hcond h2)⟩
        · rw [h1]; dsimp only
          refine .inr ⟨_, _, rfl, onBlock_ok hp hcond h2, c1, ?_⟩
          obtain ⟨hH₁, hw₁, -⟩ := held_insert hH hw blk hp c2 hprt
          have hmemt : ∀ b ∈ v.blocks, b.1 ∈ v.tree.map Prod.fst := fun b hb =>
            (mem_tree v b.1).2 ⟨b, hb, rfl⟩
          have hne : ∀ r ∈ v.tree.map Prod.fst, r ≠ blk.root := fun r hr e => c2 (e ▸ hr)
          have hR : Tracks ((blk.root, some pr) :: v.tree)
              ((v.blocks ++ [(blk.root, some pr, (kept σ' : FG.ChainState P.n))]).map
                fun e => (e.1, e.2.2.h)) v.F v.J v.hj v.hmax
              ({ st with blocks := Function.update st.blocks blk.root (some blk),
                         σ := Function.update st.σ blk.root τ' } : Store P ACP) := by
            refine ⟨hH₁, hw₁, ?_, ?_, ⟨hF.symm, ?_⟩, ⟨hJ.symm, ?_⟩, hhj.symm, hmx.symm⟩
            · intro x hx
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
              dsimp only
              rcases List.mem_append.1 hb with hb | hb
              · have h1 := hmemt b hb
                rw [Function.update_of_ne (hne _ h1), Function.update_of_ne (hne _ h1)]
                exact ⟨(hH.1 _).2 h1, (hS b hb).h_eq⟩
              · rw [List.mem_singleton.1 hb]
                dsimp only
                rw [Function.update_self, Function.update_self]
                exact ⟨rfl, hst.h_eq⟩
            · intro r hr
              dsimp only at hr ⊢
              by_cases e : r = blk.root
              · rw [e, Function.update_self]
                refine List.mem_map.2 ⟨(blk.root, some pr, kept σ'),
                  List.mem_append_right _ List.mem_cons_self, ?_⟩
                dsimp only
                rw [hst.h_eq]; rfl
              · rw [Function.update_of_ne e] at hr ⊢
                obtain ⟨b, hb, rfl⟩ := (mem_tree v r).1 ((hH.1 r).1 hr)
                refine List.mem_map.2 ⟨b, List.mem_append_left _ hb, ?_⟩
                rw [(hS b hb).h_eq]
            · dsimp only
              rw [Function.update_of_ne (hne _ ((hH.1 _).1 (by rw [hFb]; rfl)))]; exact hFb
            · dsimp only
              rw [Function.update_of_ne (hne _ ((hH.1 _).1 (by rw [hJb]; rfl)))]; exact hJb
          obtain ⟨hR₂, b₂, s₂, a₂⟩ := upJ_tracks hR τ'
          obtain ⟨hR₃, b₃, s₃, a₃⟩ := upF_tracks hR₂ τ'
          rw [← updateFinality_eq] at hR₃ b₃ s₃ a₃
          rw [hst.h_eq, hst.J_eq, hst.hj_eq, hst.F_eq] at hR₃
          obtain ⟨hH₃, -, -, -, ⟨hF₃, hFb₃⟩, ⟨hJ₃, hJb₃⟩, hhj₃, hmx₃⟩ := hR₃
          rw [b₃, b₂] at hH₃
          rw [addAtts_eq blk.fgPayload (Store.updateFinality _ τ')]
          have htree : ((v.blocks ++ [(blk.root, some pr, (kept σ' : FG.ChainState P.n))]).map
              fun e => (e.1, e.2.1)).reverse = (blk.root, some pr) :: v.tree := by
            simp only [AbsValue.tree, List.map_append, List.reverse_append, List.map_cons,
              List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append]
          refine ⟨⟨?_, ?_, ?_, ⟨hF₃.symm, hFb₃⟩, ⟨hJ₃.symm, hJb₃⟩, hhj₃.symm, hmx₃.symm⟩, ?_, ?_,
            ?_⟩
          · show (st.addAtts blk.fgPayload).atts = addList blk.fgPayload
              (Store.updateFinality _ τ').atts
            rw [a₃, a₂, hadd, hat]
          · show Held ((v.blocks ++ [(blk.root, some pr, (kept σ' : FG.ChainState P.n))]).map
              fun e => (e.1, e.2.1)).reverse _
            rw [htree]
            show Held _ (Store.updateFinality _ τ').blocks
            rw [b₃, b₂]; exact hH₃
          · intro b hb
            show SameChain b.2.2 ((Store.updateFinality _ τ').σ b.1)
            rw [s₃, s₂]
            dsimp only
            rcases List.mem_append.1 hb with hb | hb
            · rw [Function.update_of_ne (hne _ (hmemt b hb))]; exact hS b hb
            · rw [List.mem_singleton.1 hb]
              dsimp only
              rw [Function.update_self]; exact hst.kept
          · show ParentsFirst ((v.blocks ++
            [(blk.root, some pr, (kept σ' : FG.ChainState P.n))]).map
              fun e => (e.1, e.2.1)).reverse
            rw [htree]; exact hw₁
          · exact List.length_append
          · exact Nat.le_of_not_lt fun h => c1 (.inr (.inr h))
      · rw [ite_eq_right c3]
        exact .inl ⟨rfl, .inl (onBlock_reject hp (.inr (.inr fun h => c3 (hanc.1 h))))⟩

/-! ## From abstract values to concrete states -/

/-- The tree of the abstract value of a concrete state is the tree of the concrete state. -/
theorem tree_absValue (n : Nat) (B : List UInt8) : (absValue n B).tree = tree B := by
  simp only [AbsValue.tree, absValue, tree, List.map_map, Function.comp_def]

/-- The abstraction relation of a concrete state is the one of its abstract value. -/
theorem Abs_iff {B : List UInt8} {st : Store P ACP} : Abs B st ↔ AbsD (absValue P.n B) st := by
  have hm1 : ∀ r, r ∈ (tree B).map Prod.fst ↔ ∃ i, i < blockCount B ∧ blockRoot B i = r := by
    intro r
    simp only [tree, List.map_reverse, List.mem_reverse, List.map_map, List.mem_map,
      List.mem_range, Function.comp_def]
  have hm2 : ∀ e, e ∈ tree B ↔ ∃ i, i < blockCount B ∧ (blockRoot B i, blockParent B i) = e := by
    intro e
    simp only [tree, List.mem_reverse, List.mem_map, List.mem_range]
  have hm3 : ∀ e, e ∈ (absValue P.n B).blocks ↔
      ∃ i, i < blockCount B ∧ (blockRoot B i, blockParent B i, blockChain P.n B i) = e := by
    intro e
    simp only [absValue, List.mem_map, List.mem_range]
  unfold AbsD
  rw [tree_absValue]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, ⟨fun r => (h2 r).trans (hm1 r).symm, fun e he => ?_⟩, fun e he =>
      ?_, h4, h5, h6, h7⟩
    · obtain ⟨i, hi, rfl⟩ := (hm2 e).1 he
      obtain ⟨X, a, b, c, -⟩ := h3 i hi
      exact ⟨X, a, b, c⟩
    · obtain ⟨i, hi, rfl⟩ := (hm3 e).1 he
      obtain ⟨X, -, -, -, d⟩ := h3 i hi
      exact d
  · rintro ⟨h1, hH, hS, h4, h5, h6, h7⟩
    refine ⟨h1, fun r => (hH.1 r).trans (hm1 r), fun i hi => ?_, h4, h5, h6, h7⟩
    obtain ⟨X, a, b, c⟩ := hH.2 _ ((hm2 _).2 ⟨i, hi, rfl⟩)
    exact ⟨X, a, b, c, hS _ ((hm3 _).2 ⟨i, hi, rfl⟩)⟩

theorem length_absValue (n : Nat) (B : List UInt8) :
    (absValue n B).blocks.length = blockCount B := by
  simp only [absValue, List.length_map, List.length_range]

/-- **The block handler on abstract values agrees with `Store.onBlock`.** For parameters `P` of the
abstract specification, a concrete state `B` that satisfies the representation invariant, and every
store `st` that `B` is in the abstraction relation with:

- an argument that does not have an abstract value is rejected;
- for every abstract value `a` of a block argument and every block `blk` with those fields (`a.Of
  blk`), the function rejects exactly when `Store.onBlock st blk` is none, or the concrete state is
  full of blocks, or the block carries more attestations than `blockAttCapacity`, or the
  attestations of the store with those of the block added are more than `attCapacity`;
- and when it accepts with the value `v'`, `Store.onBlock st blk` is some store `st'`, and every
  concrete state whose abstract value is `v'` is in the abstraction relation with `st'`.

The only hypotheses are the representation invariant and the abstraction relation. -/
theorem onBlockExecutable_spec (P : Params) {ACP : Type} (B : ConcreteState) (st : Store P ACP)
    (hI : Inv P.n B.bytes) (hA : Abs B.bytes st) :
    onBlockExecutable P (absValue P.n B.bytes) none = none ∧
    ∀ (a : BlockArg P.n) (blk : NodeBlock P ACP), a.Of blk →
      (onBlockExecutable P (absValue P.n B.bytes) (some a) = none ↔
        (Store.onBlock st blk = none ∨ blockCount B.bytes = blockCapacity ∨
          blockAttCapacity < blk.fgPayload.length ∨
          attCapacity < (st.addAtts blk.fgPayload).atts.length)) ∧
      ∀ v', onBlockExecutable P (absValue P.n B.bytes) (some a) = some v' →
        ∃ st', Store.onBlock st blk = some st' ∧
          ∀ B' : ConcreteState, absValue P.n B'.bytes = v' → Abs B'.bytes st' := by
  refine ⟨rfl, fun a blk hb => ?_⟩
  have hw : ParentsFirst (absValue P.n B.bytes).tree := by rw [tree_absValue]; exact hI.parentsFirst
  have hfull : blockCapacity ≤ (absValue P.n B.bytes).blocks.length ↔
      blockCount B.bytes = blockCapacity := by
    rw [length_absValue]
    exact ⟨fun h => Nat.le_antisymm hI.blockCount_le h, fun h => Nat.le_of_eq h.symm⟩
  rcases onBlockExecutable_absValue (Abs_iff.1 hA) hw hb with
    ⟨hn, hd⟩ | ⟨v', st', hs, ho, hc, hv', -, -, -⟩
  · refine ⟨⟨fun _ => ?_, fun _ => hn⟩, fun w h => ?_⟩
    · rcases hd with h | h | h
      · exact .inl h
      · exact .inr (.inl (hfull.1 h))
      · exact .inr (.inr h)
    · rw [hn] at h; exact absurd h (by simp)
  · refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun w h => ?_⟩
    · rw [hs] at h; exact absurd h (by simp)
    · rcases h with h | h | h
      · rw [ho] at h; exact absurd h (by simp)
      · exact absurd (.inl (hfull.2 h)) hc
      · exact absurd (.inr h) hc
    · rw [hs] at h
      rw [← Option.some.inj h]
      exact ⟨st', ho, fun B' hB' => Abs_iff.2 (by rw [hB']; exact hv')⟩

/-- When the function accepts, a concrete state whose abstract value is the value it returns has one
more block, and its tree is again one in which the `parent` of each block is an older block: the
part of the representation invariant that concerns the blocks is kept. -/
theorem onBlockExecutable_tree (P : Params) {ACP : Type} (B : ConcreteState) (st : Store P ACP)
    (hI : Inv P.n B.bytes) (hA : Abs B.bytes st) (a : BlockArg P.n) (blk : NodeBlock P ACP)
    (hb : a.Of blk) (v' : AbsValue P.n)
    (h : onBlockExecutable P (absValue P.n B.bytes) (some a) = some v') (B' : ConcreteState)
    (hB' : absValue P.n B'.bytes = v') :
    blockCount B'.bytes = blockCount B.bytes + 1 ∧ blockCount B'.bytes ≤ blockCapacity ∧
    ParentsFirst (tree B'.bytes) := by
  have hw : ParentsFirst (absValue P.n B.bytes).tree := by rw [tree_absValue]; exact hI.parentsFirst
  rcases onBlockExecutable_absValue (Abs_iff.1 hA) hw hb with
    ⟨hn, -⟩ | ⟨w, st', hs, -, hc, -, hw', hl, -⟩
  · rw [hn] at h; exact absurd h (by simp)
  · rw [hs] at h
    rw [Option.some.inj h, ← hB', length_absValue, length_absValue] at hl
    rw [Option.some.inj h, ← hB', tree_absValue] at hw'
    have hlt : ¬ blockCapacity ≤ blockCount B.bytes := fun h' =>
      hc (.inl (by rw [length_absValue]; exact h'))
    exact ⟨hl, by omega, hw'⟩

end GoldilocksAsm
