module

public import GoldilocksAsm.AcOnMessage.Executable

/-! # The node handler of an AC message on abstract values

The function `nodeOnMessageExecutable`: from the abstract value of a concrete state with all its
parts, the validator `self`, its vote permission `mv` of the slot, the time `t` of the call, its
slot `s` and the vote `x` of the message, it computes the value after the node handler of an AC
message and the vote the handler emits, if it emits one, or rejects.

`Node.onMessage` of the abstract specification is one call of `ac_on_message` with the frame of
the store; `Σ` and `Λ` are kept. So the function is `acOnMessageExecutable`
(`AcOnMessage/Executable.lean`). That it agrees with `Node.onMessage` is
`nodeOnMessageExecutable_spec` (`NodeOnMessage/ExecutableSpec.lean`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- **The node handler of an AC message on abstract values.** From the abstract value `v` of a
concrete state with all its parts, the validator `self`, its vote permission `mv` of the slot, the
time `t`, its slot `s` and the vote `x` of the message: none when it rejects, else the value after
the call and the vote the handler emits, if it emits one. It is `ac_on_message`: the node handler
calls nothing else. -/
def nodeOnMessageExecutable (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) (x : AC.Vote sp.n) : Option (AbsNodeValue sp.n × Option (AC.Vote sp.n)) :=
  acOnMessageExecutable sp v self mv t s x

end GoldilocksAsm
