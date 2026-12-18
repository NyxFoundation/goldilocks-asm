module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Program

/-! # The attestation handler: the assembly

The procedure that adds one attestation to a concrete state, as a value of kraken's `Program` type.
The proofs (`OnAttestation/Correctness/Symbolic.lean`, `OnAttestation/Correctness.lean`) and the
`.s` output (the executable `emit`) use this very definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the attestation handler for `n` validators: x86-64 assembly inside Lean.
It adds one attestation to a concrete state, and returns 1 in `rax` (accepted) or 0 (rejected).

The calling convention is System V AMD64 with seven integer arguments: the pointer to the concrete
state in `rdi`, then the six quadwords of the attestation: `val` in `rsi`, `h` in `rdx`, `T` in
`rcx`, the flags in `r8` (bit 0: timeout, bit 1: a finality pair is present), and the finality pair
in `r9` and in the stack slot above the return address.

The procedure reads and writes only the attestations of the concrete state: one quadword holding the
number of items, followed by `attCapacity` items of six quadwords. The argument is first brought to
the form in which items are stored (only the two low bits of the flags are kept, and an absent
finality pair is stored as two zeros), so that two attestations are equal exactly when their six
quadwords are. Then `val` is compared with `n`, the items are scanned for an equal one (`rax` points
to the item, `r11` counts the items left), and an attestation that is not there is appended unless
the concrete state is full. -/
def onAttestationProg (n : Nat) : Program :=
  [ .label "onAttestation"
  , ins (.mov (.reg .r10) (.mem (at_ .rsp 8)))         -- movq 8(%rsp), %r10
                                                       --   second value of the pair
  , ins (.and (.reg .r8) (.imm (.int64 3)))            -- andq $3, %r8       ; keep the low two bits
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11
  , ins (.test (.reg .r8) (.imm (.int64 2)))           -- testq $2, %r8
                                                       --   ZF := no finality pair
  , ins (.cmovcc .z .r9 (.reg .r11))                   -- cmove %r11, %r9
                                                       --   an absent pair is two zeros
  , ins (.cmovcc .z .r10 (.reg .r11))                  -- cmove %r11, %r10
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .rsi) (.reg .rax))                 -- cmpq %rax, %rsi    ; CF := (val < n)
  , ins (.jcc .nc ".Lreject")                          -- jae .Lreject
  , ins (.mov (.reg .r11) (.mem (at_ .rdi 0)))         -- movq (%rdi), %r11  ; the number of items
  , ins (.lea .rax (at_ .rdi 8))                       -- leaq 8(%rdi), %rax ; the first item
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11
  , ins (.jcc .z ".Labsent")                           -- je .Labsent
  , .label ".Lscan"
  , ins (.cmp (.mem (at_ .rax 0)) (.reg .rsi))         -- cmpq %rsi, (%rax)
  , ins (.jcc .nz ".Lnext")                            -- jne .Lnext
  , ins (.cmp (.mem (at_ .rax 8)) (.reg .rdx))         -- cmpq %rdx, 8(%rax)
  , ins (.jcc .nz ".Lnext")                            -- jne .Lnext
  , ins (.cmp (.mem (at_ .rax 16)) (.reg .rcx))        -- cmpq %rcx, 16(%rax)
  , ins (.jcc .nz ".Lnext")                            -- jne .Lnext
  , ins (.cmp (.mem (at_ .rax 24)) (.reg .r8))         -- cmpq %r8, 24(%rax)
  , ins (.jcc .nz ".Lnext")                            -- jne .Lnext
  , ins (.cmp (.mem (at_ .rax 32)) (.reg .r9))         -- cmpq %r9, 32(%rax)
  , ins (.jcc .nz ".Lnext")                            -- jne .Lnext
  , ins (.cmp (.mem (at_ .rax 40)) (.reg .r10))        -- cmpq %r10, 40(%rax)
  , ins (.jcc .nz ".Lnext")                            -- jne .Lnext
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
                                                       --   already there: accepted
  , ins .ret                                           -- ret
  , .label ".Lnext"
  , ins (.add (.reg .rax) (.imm (.int64 48)))          -- addq $48, %rax     ; the next item
  , ins (.dec (.reg .r11))                             -- decq %r11
  , ins (.jcc .nz ".Lscan")                            -- jne .Lscan
  , .label ".Labsent"
  , ins (.mov (.reg .r11) (.mem (at_ .rdi 0)))         -- movq (%rdi), %r11  ; the number of items
  , ins (.cmp (.reg .r11) (.imm (.int64 (.ofNat attCapacity))))  -- cmpq $16, %r11
  , ins (.jcc .z ".Lreject")                           -- je .Lreject        ; full: rejected
  , ins (.mov (.mem (at_ .rax 0)) (.reg .rsi))         -- movq %rsi, (%rax)  ; append the item
  , ins (.mov (.mem (at_ .rax 8)) (.reg .rdx))         -- movq %rdx, 8(%rax)
  , ins (.mov (.mem (at_ .rax 16)) (.reg .rcx))        -- movq %rcx, 16(%rax)
  , ins (.mov (.mem (at_ .rax 24)) (.reg .r8))         -- movq %r8, 24(%rax)
  , ins (.mov (.mem (at_ .rax 32)) (.reg .r9))         -- movq %r9, 32(%rax)
  , ins (.mov (.mem (at_ .rax 40)) (.reg .r10))        -- movq %r10, 40(%rax)
  , ins (.inc (.reg .r11))                             -- incq %r11
  , ins (.mov (.mem (at_ .rdi 0)) (.reg .r11))         -- movq %r11, (%rdi)  ; one more item
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax      ; accepted
  , ins .ret                                           -- ret
  , .label ".Lreject"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; rejected
  , ins .ret ]                                         -- ret

end GoldilocksAsm
