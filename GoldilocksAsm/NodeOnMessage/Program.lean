module

public import GoldilocksAsm.AcOnMessage.Program

/-! # The node handler of an AC message: the assembly

The procedure of the handler a node runs when it receives a message of the AC, as a value of
kraken's `Program` type. The proof (`NodeOnMessage/Correctness.lean`) and the `.s` output (the
executable `emit`) use this very definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the node handler of an AC message for the parameters of `acOnMessageProg`:
x86-64 assembly inside Lean. The handler of the abstract specification, `Node.onMessage`, is one
call of the AC, `ac_on_message`, with the frame of the FG store of the node; it writes neither the
FG store nor the record. So the procedure is a tail call of the procedure of `ac_on_message`, which
reads that frame from the concrete state itself: the entry `nodeOnMessage` jumps to `acOnMessage`
with the registers and the stack as its caller left them.

The calling convention, the arguments and the results are therefore those of `acOnMessageProg`. A
kraken program is closed, so this one holds the procedure of `ac_on_message` after its own entry. -/
def nodeOnMessageProg (Δ k c n committee : Nat) (on : Bool) : Program :=
  [ .label "nodeOnMessage"
  , jumpTo "acOnMessage" ] ++                          -- jmp acOnMessage    ; as a tail call
  acOnMessageProg Δ k c n committee on

end GoldilocksAsm
