module

public import GoldilocksAsm.AcToFG.Executable
public import GoldilocksAsm.Common.Ac.BasicSpec

/-! # `ac_to_fg` on abstract values agrees with the abstract specification

`acToFGExecutable` (`AcToFG/Executable.lean`) computes `ac_to_fg` on the abstract value of a
concrete state with all its parts. This file proves `acToFGExecutable_spec`: for a concrete state
that satisfies the representation invariant, every store and every AC state the concrete state is in
the abstraction relation with, the function rejects exactly in the cases it names, the value it
returns is in the abstraction relation of the AC state with the state `AC.acToFG` returns for the
frame of the store, and the root it returns is that of the block `AC.acToFG` returns.

The block `AC.acToFG` returns is the deepest block of a set stated with the live locks, the viable
tree and the anchor; each is what its form on abstract values computes (`Common/Ac/BasicSpec.lean`).
Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- Each pair of two lists in a relation, as they are zipped, is in the relation. -/
private theorem forall₂_zip {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁.zip l₂, R x.1 x.2
  | _, _, .nil, _, hx => nomatch hx
  | _, _, .cons h t, x, hx => by
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact h
    · exact forall₂_zip t x hx

/-- Each element of the first of two lists in a relation is zipped with one of the second. -/
private theorem forall₂_zip_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂
  | _, _, .nil, _, ha => nomatch ha
  | _, _, .cons (b := b) _ t, a, ha => by
    rcases List.mem_cons.1 ha with e | ha
    · exact ⟨b, by rw [e]; exact List.mem_cons_self⟩
    · obtain ⟨b', hb'⟩ := forall₂_zip_left t a ha
      exact ⟨b', List.mem_cons_of_mem _ hb'⟩

/-- **The block `ac_to_fg` considers.** At a time of the slot `s`, the root of the block
`AC.fgSource` returns for the frame of the store, if there is one, is what `fgSourceValue`
computes. -/
theorem fgSource_root (sp : AC.ACParams) {v : AbsNodeValue sp.n}
    {st : Store sp.toParams (AC.Payload sp.n)} {A : AC.ACState sp.n} (hv : AbsD v.sigma st)
    (hw : ParentsFirst v.sigma.tree) (hA : AbsAC v A) {t : Time} {s : Nat}
    (hs : sp.slot t = s) :
    (AC.fgSource sp A (Store.toFrame st) t).map (fun X => X.root) = fgSourceValue sp v s := by
  have hne : ((Store.toFrame st).viableTree (Store.toFrame st).tree).Nonempty ↔
      v.sigma.tree.any (fun e => inViableTree v.sigma e.1) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨X, hX⟩
      obtain ⟨e, he, her⟩ := frame_root_mem hv hX.1
      exact ⟨e, he, by rw [her]; exact (viableTree_iff hv hw hX.1).1 hX⟩
    · rintro ⟨e, he, h⟩
      have hin : inFrame v.sigma e.1 = true := by
        unfold inViableTree at h
        rw [Bool.and_eq_true] at h
        exact h.1
      obtain ⟨X, hX, hr⟩ := frame_of_root hv hw hin
      exact ⟨X, (viableTree_iff hv hw hX).2 (by rw [hr]; exact h)⟩
  have hlive : ∀ l', l' ∈ AC.liveLocks sp A.locks (Store.toFrame st) t ↔
      l' ∈ liveLocksValue v.sigma v.locks s := by
    intro l'
    rw [hA.locks]
    exact liveLocks_iff hv hw hs l'
  -- The deepest block under a live fast lock of the slot `s − 2` or later.
  have hfast := (deepest_root hv hw
    (R := ((liveLocksValue v.sigma v.locks s).filter fun l =>
      l.fast && decide (s ≤ l.slot + 2)).map fun l => l.block)
    (S := {X | X ∈ (Store.toFrame st).tree ∧ ∃ l ∈ AC.liveLocks sp A.locks (Store.toFrame st) t,
      l.block = X.root ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2})
    (fun r hr => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact liveLocksValue_inFrame hv hw (List.mem_filter.1 hl).1)
    (fun X => by
      show (_ ∧ _) ↔ _
      refine and_congr_right fun _ => ?_
      rw [List.mem_map]
      constructor
      · rintro ⟨l, hl, hb, hf, hsl⟩
        refine ⟨l, List.mem_filter.2 ⟨(hlive l).1 hl, ?_⟩, hb⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, ← hs]
        exact ⟨hf, hsl⟩
      · rintro ⟨l, hl, hb⟩
        obtain ⟨hl, hc⟩ := List.mem_filter.1 hl
        rw [Bool.and_eq_true, decide_eq_true_eq, ← hs] at hc
        exact ⟨l, (hlive l).2 hl, hb, hc.1, hc.2⟩)).2
  -- The anchor: the block of the highest live lock, or `F`.
  have hhigh := deepest_root hv hw
    (R := (liveLocksValue v.sigma v.locks s).map fun l => l.block)
    (S := AC.liveLockBlocks sp A.locks (Store.toFrame st) t)
    (fun r hr => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      exact liveLocksValue_inFrame hv hw hl)
    (fun X => by
      show (_ ∧ _) ↔ _
      refine and_congr_right fun _ => ?_
      rw [List.mem_map]
      exact ⟨fun ⟨l, hl, hb⟩ => ⟨l, (hlive l).1 hl, hb⟩,
        fun ⟨l, hl, hb⟩ => ⟨l, (hlive l).2 hl, hb⟩⟩)
  have hanchor : AC.getAnchor sp A (Store.toFrame st) t ∈ (Store.toFrame st).tree ∧
      (AC.getAnchor sp A (Store.toFrame st) t).root = anchorValue v.sigma v.locks s := by
    unfold AC.getAnchor AC.highestLiveLock anchorValue
    rw [← hhigh.2]
    cases hd : AC.deepest (Store.toFrame st)
        (AC.liveLockBlocks sp A.locks (Store.toFrame st) t) with
    | none => exact ⟨frame_F hv, hv.2.2.2.1.1.symm⟩
    | some X => exact ⟨hhigh.1 X hd, rfl⟩
  -- The deepest block at or below the anchor, other than genesis, received in time.
  have hdeep : ∀ D : Nat, (AC.deepest (Store.toFrame st)
      {X | X ∈ (Store.toFrame st).tree ∧
        (Store.toFrame st).Anc X (AC.getAnchor sp A (Store.toFrame st) t) ∧
        X.root ≠ sp.genesisRoot ∧
        A.blockStamp X.root ≤ AC.ETime.of (sp.ts ((sp.slot t : Int) - D))}).map
        (fun X => X.root) =
      deepestValue v.sigma
        (((v.sigma.blocks.zip v.metadata).filter fun x =>
          inFrame v.sigma x.1.1 && anc v.sigma.tree x.1.1 (anchorValue v.sigma v.locks s) &&
            decide (x.1.1 ≠ sp.genesisRoot) &&
            decide (x.2.stamp ≤ AC.ETime.of (4 * sp.Δ * ((s : Int) - (D : Int))))).map
          fun x => x.1.1) := by
    intro D
    refine (deepest_root hv hw (fun r hr => ?_) (fun X => ?_)).2
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      have hc := (List.mem_filter.1 hx).2
      simp only [Bool.and_eq_true] at hc
      exact hc.1.1.1
    · show (_ ∧ _) ↔ _
      refine and_congr_right fun hX => ?_
      rw [List.mem_map, hs, frame_anc_iff hv hw hX hanchor.1, hanchor.2]
      constructor
      · rintro ⟨ha, hg, hst⟩
        obtain ⟨e, he, her⟩ := (mem_tree v.sigma X.root).1
          (List.mem_map.2 (frame_root_mem hv hX))
        obtain ⟨f, hf⟩ := forall₂_zip_left hA.stamps e he
        have hstamp : A.blockStamp e.1 = f.stamp := forall₂_zip hA.stamps _ hf
        refine ⟨(e, f), List.mem_filter.2 ⟨hf, ?_⟩, her⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [her, ← hstamp, her]
        exact ⟨⟨⟨((mem_frame hv hw).1 hX).2, ha⟩, hg⟩, hst⟩
      · rintro ⟨x, hx, hxr⟩
        obtain ⟨hx, hc⟩ := List.mem_filter.1 hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hstamp : A.blockStamp x.1.1 = x.2.stamp := forall₂_zip hA.stamps _ hx
        rw [← hstamp, hxr] at hc
        exact ⟨hc.1.1.2, hc.1.2, hc.2⟩
  unfold AC.fgSource fgSourceValue
  by_cases c : ((Store.toFrame st).viableTree (Store.toFrame st).tree).Nonempty
  · rw [ite_eq_right (not_not.2 c), ite_eq_left (hne.1 c)]
    dsimp only
    cases hD : sp.deepDepth with
    | none => exact hfast
    | some D =>
      dsimp only
      rw [← hfast, ← hdeep D]
      cases AC.deepest (Store.toFrame st)
        {X | X ∈ (Store.toFrame st).tree ∧
          ∃ l ∈ AC.liveLocks sp A.locks (Store.toFrame st) t,
            l.block = X.root ∧ l.fast = true ∧ sp.slot t ≤ l.slot + 2} <;> rfl
  · rw [ite_eq_left c, ite_eq_right (fun h => c (hne.2 h))]
    rfl

/-- `ac_to_fg` on abstract values agrees with `AC.acToFG`, for a value that need not be the abstract
value of a concrete state: the node handler of a tick calls `ac_to_fg` on the value the calls before
it return. -/
theorem acToFGExecutable_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (t s : Nat)
    (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hA : AbsAC v A) :
    (acToFGExecutable sp v t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < v.m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2)) ∧
      ∀ v' r, acToFGExecutable sp v t s = some (v', r) →
        v'.sigma = v.sigma ∧
        v'.record = v.record ∧
        v'.metadata = v.metadata ∧
        v'.m = s ∧ v'.poolBefore = (advanceSlot v s).poolBefore ∧
        AbsAC v' (AC.acToFG sp A (Store.toFrame st) (t : Int)).1 ∧
        r = (AC.acToFG sp A (Store.toFrame st) (t : Int)).2.map fun X => X.root := by
  unfold acToFGExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      rcases h with h | h | h | h
      · exact absurd ⟨h1, h2⟩ h
      · omega
      · omega
      · exact absurd h5 (Int.not_lt.2 h)
    · rw [ite_eq_right hc]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
      · by_cases h3 : v.m ≤ s
        · by_cases h4 : t < timeLimit
          · exact .inr (.inr (.inr (Int.not_lt.1 fun h5 => hc ⟨h1.1, h1.2, h3, h4, h5⟩)))
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl h1
  · intro v' r hr
    split at hr
    case isFalse => exact nomatch hr
    case isTrue hc =>
      have hs : sp.slot (t : Int) = s := slot_of_range sp hc.1 hc.2.1
      cases hr
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · have h1 : (AC.acToFG sp A (Store.toFrame st) (t : Int)).1 = A := by
          unfold AC.acToFG
          split <;> rfl
        rw [h1]
        exact hA.advanceSlot hc.2.2.1
      · unfold AC.acToFG
        by_cases hj : AC.joined sp A (t : Int)
        · rw [ite_eq_right (not_not.2 hj), ite_eq_left ((joined_iff hA hs).1 hj)]
          exact (fgSource_root sp hv hw hA hs).symm
        · rw [ite_eq_left hj, ite_eq_right (fun h => hj ((joined_iff hA hs).2 h))]
          rfl

/-- **`ac_to_fg` on abstract values agrees with `AC.acToFG`.** For parameters `sp` of the abstract
specification, a concrete state `B` that satisfies the representation invariant, every store `st`
and every AC state `A` that `B` is in the abstraction relation with, every time `t` and slot `s`:
`acToFGExecutable` rejects exactly when `t` is not a time of the slot `s`, `s` is before `m`, or `t`
or `4Δ·(s + k + 2)` reaches the upper bound on times; and when it returns a value and a root, the
part of `Σ`, the record and the metadata of the blocks stay, the value is in the abstraction
relation of the AC state with the state `AC.acToFG` returns for the frame of `st`, and the root is
that of the block `AC.acToFG` returns, none when it returns none.

The only hypotheses are the representation invariant and the abstraction relation. -/
theorem acToFGExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (t s : Nat)
    (hI : Inv sp.n B.bytes) (hS : Abs B.bytes st) (hA : AbsAC (absNodeValue sp.n B.bytes) A) :
    (acToFGExecutable sp (absNodeValue sp.n B.bytes) t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2)) ∧
      ∀ v' r, acToFGExecutable sp (absNodeValue sp.n B.bytes) t s = some (v', r) →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        v'.metadata = (absNodeValue sp.n B.bytes).metadata ∧
        AbsAC v' (AC.acToFG sp A (Store.toFrame st) (t : Int)).1 ∧
        r = (AC.acToFG sp A (Store.toFrame st) (t : Int)).2.map fun X => X.root := by
  have hw : ParentsFirst (absNodeValue sp.n B.bytes).sigma.tree := by
    show ParentsFirst (absValue sp.n B.bytes).tree
    rw [tree_absValue]; exact hI.parentsFirst
  have hv : AbsD (absNodeValue sp.n B.bytes).sigma st := Abs_iff.1 hS
  have h := acToFGExecutable_absValue sp _ st A t s hv hw hA
  exact ⟨h.1, fun v' r hr => by
    obtain ⟨g1, g2, g3, -, -, g4, g5⟩ := h.2 v' r hr
    exact ⟨g1, g2, g3, g4, g5⟩⟩

end GoldilocksAsm
