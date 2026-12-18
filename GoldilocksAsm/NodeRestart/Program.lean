module

public import GoldilocksAsm.AcRestart.Program

/-! # The node handler of a restart: the assembly

The procedure of the handler a node runs when it restarts, as a value of kraken's `Program` type.
The proof (`NodeRestart/Correctness.lean`) and the `.s` output (the executable `emit`) use this very
definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the node handler of a restart for the parameters `Δ` and `k` of the AC and
the genesis root `g`: x86-64 assembly inside Lean. The handler of the abstract specification,
`Node.restart`, is one call of the AC, `ac_restart`, with the frame of the FG store of the node; it
writes neither the FG store nor the record. So the procedure is a tail call of the procedure of the
restart of the AC, which reads the tree of that frame from the concrete state itself: the entry
`nodeRestart` jumps to `acRestart` with the registers and the stack as its caller left them, and the
procedure of the restart of the AC returns to that caller.

The calling convention, the arguments and the return value are therefore those of `acRestartProg`:
the pointer to the concrete state in `rdi`, the time `t` of the restart in `rsi`, its slot `s` in
`rdx`, and 1 in `rax` (restarted) or 0 (rejected, and the concrete state is not written).

A kraken program is closed: a jump goes to a label of the same program. So this program holds the
procedure of the restart of the AC after its own entry, and the label `acRestart` in it is the
target of the jump. -/
def nodeRestartProg (Δ k g : Nat) : Program :=
  [ .label "nodeRestart"
    -- jmp acRestart         ; the one call of the handler, as a tail call
  , ins (.jmp (.rel (.sub (.label "acRestart") .after_current_instruction))) ] ++
  acRestartProg Δ k g

end GoldilocksAsm
