module

public import GoldilocksAsm.OnAttestation.Program

/-! # The node handler of an attestation: the assembly

The procedure of `on_attestation`, the handler a node runs when it receives an attestation, as a
value of kraken's `Program` type. The proof (`NodeOnAttestation/Correctness.lean`) and the `.s`
output (the executable `emit`) use this very definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the node handler `on_attestation` for `n` validators: x86-64 assembly
inside Lean. The handler of the abstract specification, `Node.onAttestation`, is one call of the
FG, `fg_on_attestation`, on the FG store of the node; it reads and writes neither the AC state
nor the record. So the procedure is a tail call of the attestation procedure: the entry
`nodeOnAttestation` jumps to `onAttestation` with the registers and the stack as its caller left
them, and the attestation procedure returns to that caller.

The calling convention, the arguments and the return value are therefore those of
`onAttestationProg`: the pointer to the concrete state in `rdi`, the six quadwords of the
attestation in `rsi`, `rdx`, `rcx`, `r8`, `r9` and the stack slot above the return address, and 1 in
`rax` (accepted) or 0 (rejected).

A kraken program is closed: a jump goes to a label of the same program. So this program holds the
attestation procedure after its own entry, and the label `onAttestation` in it is the target of
the jump. -/
def nodeOnAttestationProg (n : Nat) : Program :=
  [ .label "nodeOnAttestation"
    -- jmp onAttestation     ; the one call of the handler, as a tail call
  , ins (.jmp (.rel (.sub (.label "onAttestation") .after_current_instruction))) ] ++
  onAttestationProg n

end GoldilocksAsm
