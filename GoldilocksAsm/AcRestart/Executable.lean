module

public import GoldilocksAsm.ToFrame.Executable
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import ConsensusLean.Instances.Goldilocks.Spec.AC.Restart

/-! # The restart of the AC on abstract values

The function `acRestartExecutable`: from the abstract value of a concrete state with all its parts,
the time `t` of the restart and its slot `s`, it computes the value after `ac_restart`, or rejects.

`AC.acRestart` of the abstract specification cannot be run: it stamps the roots of the tree of the
frame, a set of blocks. `acRestartExecutable` runs: it reads the tree from `toFrameExecutable`. That
the two agree is `acRestartExecutable_spec` (`AcRestart/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The time a restart at the time `t` stamps the block with root `r` with: −∞ for genesis, `t`
for another block of the tree `tree` of the frame, and +∞ for any other block. -/
def restartStamp (g : Nat) (tree : List (Nat × Option Nat)) (t r : Nat) : AC.ETime :=
  if r = g then ⊥
  else if tree.any (fun e => e.1 == r) then AC.ETime.of ((t : Int) : Time)
  else ((⊤ : WithTop Time) : WithBot (WithTop Time))

/-- **The restart of the AC on abstract values.** From the abstract value `v` of a concrete state
with all its parts, the time `t` and its slot `s`: none when it rejects, else the value after the
restart.

It rejects when `t` is not a time of the slot `s`, when `s` is before `m`, and when `t` or
`4Δ·(s + k + 2)` reaches the upper bound on times. Else `m` is `s`, the pools are empty, there is
no `saved` and no `voted_slot`, `restart_time` is `t`, and each block is stamped as
`restartStamp` says; the locks, `latest_confirmed` and the other parts stay. -/
def acRestartExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :
    Option (AbsNodeValue sp.n) :=
  if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then
    some
      { v with
        metadata := List.zipWith (fun e f =>
          { f with stamp := restartStamp sp.genesisRoot (toFrameExecutable v.sigma).tree t e.1 })
          v.sigma.blocks v.metadata
        m := s
        poolBefore := []
        pool := []
        saved := List.replicate lockWindowLimit none
        votedSlot := none
        restartTime := some t }
  else none

end GoldilocksAsm
