module

public import Kraken.X64.Syntax

/-! # x86-64 assembly inside Lean

Only the program of the implementation lives here, written as a value of kraken's `Program` type.
Both the proof (`SlotOf.lean`) and the `.s` output (the executable `emit`) use this very
definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- A 64-bit instruction as a kraken directive. -/
abbrev ins (op : Operation .W64) : Directive := .instr (.regular .W64 .W64 op)

/-- The implementation of `slotOf`: x86-64 assembly inside Lean.

The calling convention is System V AMD64: the first argument `t` is in `rdi`, the second argument
`slotLen` is in `rsi`, and the return value is in `rax`. kraken has no division instruction, so the
quotient is computed by 64 rounds of shift-and-subtract: `rdi` holds the bits of `t` not yet
consumed, `rdx` the running remainder, `rax` the running quotient, `rcx` the rounds left. -/
def slotOfProg : Program :=
  [ .label "slotOf"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax   ; quotient := 0
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx   ; remainder := 0
  , ins (.test (.reg .rdi) (.reg .rdi))                -- testq %rdi, %rdi  ; SF := (t < 0)
  , ins (.cmovcc .s .rdi (.reg .rdx))                  -- cmovs %rdx, %rdi  ; a negative time counts as 0
  , ins (.mov (.reg .rcx) (.imm (.int64 64)))          -- movq $64, %rcx    ; 64 rounds
  , .label ".Lround"
  , ins (.add (.reg .rdi) (.reg .rdi))                 -- addq %rdi, %rdi   ; CF := next bit of t
  , ins (.adc (.reg .rdx) (.reg .rdx))                 -- adcq %rdx, %rdx   ; remainder := 2 * remainder + CF
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax   ; quotient := 2 * quotient
  , ins (.mov (.reg .r8) (.reg .rdx))                  -- movq %rdx, %r8
  , ins (.sub (.reg .r8) (.reg .rsi))                  -- subq %rsi, %r8    ; CF := (remainder < slotLen)
  , ins (.cmovcc .nc .rdx (.reg .r8))                  -- cmovae %r8, %rdx  ; remainder -= slotLen unless CF
  , ins (.sbb (.reg .rax) (.imm (.int64 (-1))))        -- sbbq $-1, %rax    ; quotient += 1 unless CF
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".Lround")                           -- jne .Lround
  , ins .ret ]                                         -- ret

end GoldilocksAsm
