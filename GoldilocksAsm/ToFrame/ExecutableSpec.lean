module

public import GoldilocksAsm.ToFrame.Executable
public import GoldilocksAsm.OnBlock.ExecutableSpec

/-! # The FG frame on abstract values agrees with the abstract specification

`toFrameExecutable` (`ToFrame/Executable.lean`) computes the FG frame on the abstract value of a
concrete state. This file proves `toFrameExecutable_spec`: for a concrete state that satisfies the
representation invariant and every store `st` the concrete state is in the abstraction relation
with, the value the function returns is in the abstraction relation of frames with `Store.toFrame
st`.

Ancestry among the blocks a store holds is what `anc` computes on the tree of the concrete state
(`anc_iff`, `OnBlock/ExecutableSpec.lean`); with it the test of `F` being an ancestor
(`extends_iff`) and the test of viability (`viable_iff`) are those of the abstract specification.
Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

variable {P : Params} {ACP : Type}

/-- `F` of a store is an ancestor of a block it holds exactly when `anc` says so on the tree of
the value. -/
theorem extends_iff {v : AbsValue P.n} {st : Store P ACP} (hv : AbsD v st)
    (hw : ParentsFirst v.tree) {X : NodeBlock P ACP} (hX : st.blocks X.root = some X) :
    st.Anc st.F X ↔ anc v.tree v.F X.root = true := by
  obtain ⟨-, hH, -, ⟨hF, hFb⟩, -, -, -⟩ := hv
  rw [hF]; exact anc_iff hH hw hFb hX

/-- A block a store holds is viable exactly when `viable` says so, with the height of the chain
state the value has for it. -/
theorem viable_iff {v : AbsValue P.n} {st : Store P ACP} (hv : AbsD v st)
    (hw : ParentsFirst v.tree) {X : NodeBlock P ACP} (hX : st.blocks X.root = some X)
    {e : Nat × Option Nat × FG.ChainState P.n} (he : e ∈ v.blocks) (hr : e.1 = X.root) :
    st.IsViable X ↔ viable v.tree v.J v.hj v.hmax e.1 e.2.2.h = true := by
  obtain ⟨-, hH, hS, -, ⟨hJ, hJb⟩, hhj, hmx⟩ := hv
  have hh : (st.σ X.root).h = e.2.2.h := by rw [← hr]; exact (hS e he).h_eq
  have ha : st.Anc st.J X ↔ anc v.tree v.J e.1 = true := by
    rw [hJ, hr]; exact anc_iff hH hw hJb hX
  unfold viable Store.IsViable
  rw [decide_eq_true_eq, hh, ← hmx, ← hhj, ha]

/-- The FG frame on an abstract value in the abstraction relation with a store is in the abstraction
relation of frames with the frame of the store. -/
theorem toFrameExecutable_absValue {v : AbsValue P.n} {st : Store P ACP} (hv : AbsD v st)
    (hw : ParentsFirst v.tree) : AbsFrame (toFrameExecutable v) (Store.toFrame st) := by
  have hH : Held v.tree st.blocks := hv.2.1
  refine ⟨fun r p => ?_, hv.2.2.2.1.1, fun r => ?_⟩
  · show (r, p) ∈ v.tree.filter (fun e => anc v.tree v.F e.1) ↔
      ∃ X, (st.blocks X.root = some X ∧ st.Anc st.F X) ∧ X.root = r ∧ X.parent = p
    rw [List.mem_filter]
    constructor
    · rintro ⟨hm, ha⟩
      obtain ⟨X, hX, hr, hp⟩ := hH.2 _ hm
      dsimp only at hX hr hp ha
      have hXb : st.blocks X.root = some X := by rw [hr]; exact hX
      exact ⟨X, ⟨hXb, (extends_iff hv hw hXb).2 (by rw [hr]; exact ha)⟩, hr, hp⟩
    · rintro ⟨X, ⟨hXb, ha⟩, rfl, rfl⟩
      have hm : X.root ∈ v.tree.map Prod.fst := (hH.1 _).1 (by rw [hXb]; rfl)
      obtain ⟨e, he, hr⟩ := List.mem_map.1 hm
      obtain ⟨Y, hY, -, hp⟩ := hH.2 e he
      rw [hr, hXb] at hY
      rw [← Option.some.inj hY] at hp
      have ee : e = (X.root, X.parent) := Prod.ext hr hp.symm
      rw [← ee]
      exact ⟨he, by rw [ee]; exact (extends_iff hv hw hXb).1 ha⟩
  · show r ∈ (v.blocks.filter fun e =>
        anc v.tree v.F e.1 && viable v.tree v.J v.hj v.hmax e.1 e.2.2.h).map (fun e => e.1) ↔
      ∃ X, (st.blocks X.root = some X ∧ st.Anc st.F X ∧ st.IsViable X) ∧ X.root = r
    rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, hc⟩ := List.mem_filter.1 he
      rw [Bool.and_eq_true] at hc
      have hm : e.1 ∈ v.tree.map Prod.fst := (mem_tree v e.1).2 ⟨e, he, rfl⟩
      obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 ((hH.1 _).2 hm)
      have hr := hH.root hX
      have hXb : st.blocks X.root = some X := by rw [hr]; exact hX
      exact ⟨X, ⟨hXb, (extends_iff hv hw hXb).2 (by rw [hr]; exact hc.1),
        (viable_iff hv hw hXb he hr.symm).2 hc.2⟩, hr⟩
    · rintro ⟨X, ⟨hXb, ha, hvi⟩, rfl⟩
      have hm : X.root ∈ v.tree.map Prod.fst := (hH.1 _).1 (by rw [hXb]; rfl)
      obtain ⟨e, he, hr⟩ := (mem_tree v X.root).1 hm
      refine ⟨e, List.mem_filter.2 ⟨he, ?_⟩, hr⟩
      rw [Bool.and_eq_true]
      exact ⟨by rw [hr]; exact (extends_iff hv hw hXb).1 ha, (viable_iff hv hw hXb he hr).1 hvi⟩

/-- **The FG frame on abstract values agrees with `Store.toFrame`.** For parameters `P` of the
abstract specification, a concrete state `B` that satisfies the representation invariant, and every
store `st` that `B` is in the abstraction relation with, the value `toFrameExecutable` returns for
the abstract value of `B` is in the abstraction relation of frames with `Store.toFrame st`. The
function never rejects.

The only hypotheses are the representation invariant and the abstraction relation. -/
theorem toFrameExecutable_spec (P : Params) {ACP : Type} (B : ConcreteState) (st : Store P ACP)
    (hI : Inv P.n B.bytes) (hA : Abs B.bytes st) :
    AbsFrame (toFrameExecutable (absValue P.n B.bytes)) (Store.toFrame st) := by
  have hw : ParentsFirst (absValue P.n B.bytes).tree := by rw [tree_absValue]; exact hI.parentsFirst
  exact toFrameExecutable_absValue (Abs_iff.1 hA) hw

end GoldilocksAsm
