module

public import GoldilocksAsm.NodeRestart.Executable
public import GoldilocksAsm.AcRestart.ExecutableSpec
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers

/-! # The node handler of a restart on abstract values agrees with the abstract specification

`nodeRestartExecutable` (`NodeRestart/Executable.lean`) computes the node handler of a restart on
the abstract value of a concrete state with all its parts. This file proves
`nodeRestartExecutable_spec`: for a concrete state that satisfies the representation invariant and
every node state the concrete state is in the abstraction relation with, the function rejects
exactly in the cases it names, and every concrete state whose abstract value is the value it returns
is in the abstraction relation with the node state `Node.restart` returns.

`Node.restart` is one call of `ac_restart` with the frame of the store, so the proof is
`acRestartExecutable_spec` and the observation that the store and the record of the node state stay.
Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- **The node handler of a restart on abstract values agrees with `Node.restart`.** For parameters
`sp` of the abstract specification, a concrete state `B` that satisfies the representation
invariant, every node state `st` with the Goldilocks AC that `B` is in the abstraction relation
with, every validator `self`, time `t` and slot `s`: `nodeRestartExecutable` rejects exactly when
`t` is not a time of the slot `s`, `s` is before `m`, or `t` or `4Δ·(s + k + 2)` reaches the upper
bound on times; and when it returns a value, every concrete state whose abstract value is that value
is in the abstraction relation with the node state `Node.restart` returns, and the one cut of
`Node.restart` is the call of `ac_restart` with the frame of the store, which emits nothing.

The only hypotheses are the representation invariant and the abstraction relation. -/
theorem nodeRestartExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n) (t s : Nat)
    (hI : Inv sp.n B.bytes) (hA : AbsNode sp B.bytes st) :
    (nodeRestartExecutable sp (absNodeValue sp.n B.bytes) t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2)) ∧
      ∀ v', nodeRestartExecutable sp (absNodeValue sp.n B.bytes) t s = some v' →
        (∀ B' : ConcreteState, absNodeValue sp.n B'.bytes = v' →
          AbsNode sp B'.bytes (Node.restart self st (t : Int)).1) ∧
        (Node.restart self st (t : Int)).2 = [.ac ⟨.restart, Store.toFrame st.fg, []⟩] := by
  obtain ⟨hrej, hacc⟩ := acRestartExecutable_spec sp B st.fg st.ac self t s hI hA.store hA.ac
  refine ⟨hrej, fun v' hv => ?_⟩
  obtain ⟨hσ, hrec, hinf, hac, hem⟩ := hacc v' hv
  refine ⟨fun B' hB' => ?_, ?_⟩
  · subst hB'
    have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
    refine ⟨Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hA.store), ?_, ?_, hac⟩
    · show List.Forall₂ _ (absNodeValue sp.n B'.bytes).sigma.blocks _
      rw [hσ]
      exact forall₂_comp (fun e f f' h₁ h₂ blk hb => by
        rw [h₂.1, h₂.2.1, h₂.2.2]; exact h₁ blk hb) hA.metadata hinf
    · show AbsRecord (absNodeValue sp.n B'.bytes).record st.record
      rw [hrec]; exact hA.record
  · show [Cut.ac ⟨.restart, Store.toFrame st.fg,
      (AC.acRestart sp self st.ac (Store.toFrame st.fg) (t : Int)).2⟩] = _
    rw [hem]

end GoldilocksAsm
