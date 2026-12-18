module

public import GoldilocksAsm.AcRestart.Executable

/-! # The node handler of a restart on abstract values

The function `nodeRestartExecutable`: from the abstract value of a concrete state with all its
parts, the time `t` of the restart and its slot `s`, it computes the value after the node handler of
a restart, or rejects.

`Node.restart` of the abstract specification is one call of `ac_restart` with the frame of the
store; `Σ` and `Λ` are kept. So the function is `acRestartExecutable` (`AcRestart/Executable.lean`).
That it agrees with `Node.restart` is `nodeRestartExecutable_spec`
(`NodeRestart/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- **The node handler of a restart on abstract values.** From the abstract value `v` of a concrete
state with all its parts, the time `t` and its slot `s`: none when it rejects, else the value after
the restart. It is the restart of the AC: the node handler calls nothing else. -/
def nodeRestartExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :
    Option (AbsNodeValue sp.n) :=
  acRestartExecutable sp v t s

end GoldilocksAsm
