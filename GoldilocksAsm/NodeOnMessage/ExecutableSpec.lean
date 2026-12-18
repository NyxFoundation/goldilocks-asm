module

public import GoldilocksAsm.NodeOnMessage.Executable
public import GoldilocksAsm.AcOnMessage.ExecutableSpec
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers

/-! # The node handler of an AC message on abstract values agrees with the abstract specification

`nodeOnMessageExecutable` (`NodeOnMessage/Executable.lean`) computes the node handler of an AC
message on the abstract value of a concrete state with all its parts. This file proves
`nodeOnMessageExecutable_spec`: for a concrete state that satisfies the representation invariant and
every node state the concrete state is in the abstraction relation with, the function rejects
exactly in the cases it names, every concrete state whose abstract value is the value it returns is
in the abstraction relation with the node state `Node.onMessage` returns, and the vote it returns is
the message of the one cut of `Node.onMessage`.

`Node.onMessage` is one call of `ac_on_message` with the frame of the store, so the proof is
`acOnMessageExecutable_spec` and the observation that the store and the record of the node state
stay. Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- **The node handler of an AC message on abstract values agrees with `Node.onMessage`.** For
parameters `sp` of the abstract specification, a concrete state `B` that satisfies the
representation invariant with all its parts, every node state `st` with the Goldilocks AC that `B`
is in the abstraction relation with, every validator `self`, every vote `x`, every time `t` and slot
`s`, and the vote permission `mv` of the AC state of `st` for the slot `s`:
`nodeOnMessageExecutable` rejects exactly when `t` is not a time of the slot `s`, `s` is before `m`,
`t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the AC state of the node state
`Node.onMessage` returns has more locks than the capacity of the locks, more votes of the slot `s`
than the capacity of a pool or, in a slot after 0, more votes of the slot `s − 1` than the capacity
of a pool; and when it returns a value and a vote, the declared head votes of the value are still
each of the slot before that of their block, every concrete state whose abstract value is the value
is in the abstraction relation with the node state `Node.onMessage` returns, and the one cut of
`Node.onMessage` is the call of `ac_on_message` with the vote and the frame of the store, whose
emissions carry the vote as their message, none when there is none.

The only hypotheses are the representation invariant, the abstraction relation, and that `mv` is the
vote permission of the slot. -/
theorem nodeOnMessageExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n)))) (self : Fin sp.n) (mv : Bool)
    (x : AC.Vote sp.n) (t s : Nat)
    (hI : InvNode sp.n B.bytes) (hA : AbsNode sp B.bytes st) (hmv : st.ac.mayVote s = mv) :
    (nodeOnMessageExecutable sp (absNodeValue sp.n B.bytes) self mv t s x = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < (Node.onMessage self st (t : Int) x).1.ac.locks.ncard ∨
        voteCapacity < ((Node.onMessage self st (t : Int) x).1.ac.entries s).length ∨
        0 < s ∧ voteCapacity <
          ((Node.onMessage self st (t : Int) x).1.ac.entries (s - 1)).length) ∧
      ∀ v' r, nodeOnMessageExecutable sp (absNodeValue sp.n B.bytes) self mv t s x = some (v', r) →
        DeclSlots v' ∧
        (∀ B' : ConcreteState, absNodeValue sp.n B'.bytes = v' →
          AbsNode sp B'.bytes (Node.onMessage self st (t : Int) x).1) ∧
        ∃ es, (Node.onMessage self st (t : Int) x).2 =
            [.ac ⟨.message x, Store.toFrame st.fg, es⟩] ∧
          es.map (fun e => e.msg) = r.toList := by
  obtain ⟨hrej, hacc⟩ :=
    acOnMessageExecutable_spec sp B st.fg st.ac self mv x t s hI hA.store hA.metadata hA.ac hmv
  refine ⟨hrej, fun v' r hv => ?_⟩
  obtain ⟨hσ, hrec, hinf, hD, hac, hem⟩ := hacc v' r hv
  refine ⟨hD, fun B' hB' => ?_, _, rfl, hem⟩
  subst hB'
  have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
  refine ⟨Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hA.store), ?_, ?_, hac⟩
  · show List.Forall₂ _ (absNodeValue sp.n B'.bytes).sigma.blocks
      (absNodeValue sp.n B'.bytes).metadata
    rw [hσ, hinf]
    exact hA.metadata
  · show AbsRecord (absNodeValue sp.n B'.bytes).record st.record
    rw [hrec]; exact hA.record

end GoldilocksAsm
