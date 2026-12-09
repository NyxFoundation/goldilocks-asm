import GoldilocksAsm.Machine

/-! # x86-64 assembly inside Lean

Only the instruction list of the implementation lives here. It depends on nothing but the
hand-written semantics `Machine`, so both the proof (`SlotOf.lean`) and the `.s` output
(`Emit.lean`, the executable `emit`) use this very definition. -/

namespace GoldilocksAsm

/-- The implementation of `slotOf`: x86-64 assembly inside Lean.

The calling convention is System V AMD64: the first argument `t` is in `rdi`, the second argument
`slotLen` is in `rsi`, and the return value is in `rax`. -/
def slotOfCode : List Instr :=
  [ .movRR .rax .rdi      -- mov   rax, rdi   ; rax := t
  , .cqo                  -- cqo              ; rdx:rax := sign extension of t
  , .idivR .rsi           -- idiv  rsi        ; rax := quotient of t by slotLen (truncated toward zero)
  , .xorRR .rdx .rdx      -- xor   rdx, rdx   ; rdx := 0
  , .testRR .rdi .rdi     -- test  rdi, rdi   ; SF := (t < 0)
  , .cmovsRR .rax .rdx    -- cmovs rax, rdx   ; rax := 0 if t < 0
  , .ret ]                -- ret

end GoldilocksAsm
