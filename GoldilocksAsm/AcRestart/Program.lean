module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Ac.Program

/-! # The restart of the AC: the assembly

The procedure that restarts the part of `𝒜` of a concrete state at a time and stamps the blocks, as
a value of kraken's `Program` type. The proofs (`AcRestart/Correctness/Symbolic.lean`,
`AcRestart/Correctness.lean`) and the `.s` output (the executable `emit`) use this very
definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the restart of the AC (`ac_restart`) for the parameters `Δ` and `k` of the
AC and the genesis root `g`: x86-64 assembly inside Lean. It returns in `rax` 1 when it restarted
the concrete state and 0 when it rejects the call, and it writes the concrete state only when it
returns 1.

The calling convention is System V AMD64 with three integer arguments: the pointer to the concrete
state in `rdi`, the time `t` of the restart in `rsi`, and its slot `s` in `rdx`.

First the checks on the time and the slot, which the calls of the AC share (`slotCheck`,
`Common/Ac/Program.lean`): a call whose `t` is not a time of the slot `s`, whose `s` is below `m`,
or whose `4Δ·(s + k + 2)` reaches the upper bound on times is rejected.

The part of `𝒜`: `m` becomes `s`, the numbers of votes of the two pools become 0, the sixteen
quadwords of `saved` and the two of `voted_slot` become 0, and `restart_time` becomes `t`. The
locks and `latest_confirmed` are not written.

The stamps. A concrete state with no blocks is done (`.LrestartDone`). Otherwise one loop takes
`rdx` past the last block and `r11` past the time of the last block in the metadata (`.LrestartEnd`;
`rcx` counts the blocks to step over). The loop over the blocks goes from the newest to the oldest
(`.LrestartBlock`; `rdx` points to the block, `r11` to the kind of its time, `rax` counts the blocks
left). The block with the root `g` gets the kind 0, for −∞ (`.LrestartGenesis`). For another block a
walk up the tree decides whether `F` is the block or one of its ancestors, as in the procedure of
the FG frame (`.LrestartAnc`; `r8` points past the block it looks at, `rcx` counts the blocks left,
the root of `F` is in `r9` and the root it looks for in `r10`). A block of the tree gets the kind 1
and the time `t` (`.LrestartTree`), any other block the kind 2, for +∞. The quadword of the time is
0 when the kind is not 1. All ways reach `.LrestartSkip`. -/
def acRestartProg (Δ k g : Nat) : Program :=
  [ .label "acRestart" ] ++ slotCheck Δ k ".LrestartReject" ++
  [ ins (.mov (.mem (at_ .rdi 6309432)) (.reg .r8))    -- movq %r8, 6309432(%rdi) ; m := s
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.mov (.mem (at_ .rdi 6309440)) (.reg .rax))   -- movq %rax, 6309440(%rdi)
                                                       --   no vote of the slot m − 1
  , ins (.mov (.mem (at_ .rdi 6309832)) (.reg .rax))   -- movq %rax, 6309832(%rdi)
                                                       --   no vote of the slot m
  , ins (.mov (.mem (at_ .rdi 6310224)) (.reg .rax))   -- movq %rax, 6310224(%rdi) ; no saved
  , ins (.mov (.mem (at_ .rdi 6310232)) (.reg .rax))   -- movq %rax, 6310232(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310240)) (.reg .rax))   -- movq %rax, 6310240(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310248)) (.reg .rax))   -- movq %rax, 6310248(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310256)) (.reg .rax))   -- movq %rax, 6310256(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310264)) (.reg .rax))   -- movq %rax, 6310264(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310272)) (.reg .rax))   -- movq %rax, 6310272(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310280)) (.reg .rax))   -- movq %rax, 6310280(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310288)) (.reg .rax))   -- movq %rax, 6310288(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310296)) (.reg .rax))   -- movq %rax, 6310296(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310304)) (.reg .rax))   -- movq %rax, 6310304(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310312)) (.reg .rax))   -- movq %rax, 6310312(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310320)) (.reg .rax))   -- movq %rax, 6310320(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310328)) (.reg .rax))   -- movq %rax, 6310328(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310336)) (.reg .rax))   -- movq %rax, 6310336(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310344)) (.reg .rax))   -- movq %rax, 6310344(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310880)) (.reg .rax))   -- movq %rax, 6310880(%rdi)
                                                       --   no voted_slot
  , ins (.mov (.mem (at_ .rdi 6310888)) (.reg .rax))   -- movq %rax, 6310888(%rdi)
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.mov (.mem (at_ .rdi 6310896)) (.reg .rcx))   -- movq %rcx, 6310896(%rdi)
                                                       --   there is a restart_time
  , ins (.mov (.mem (at_ .rdi 6310904)) (.reg .rsi))   -- movq %rsi, 6310904(%rdi) ; it is t
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LrestartDone")                      -- je .LrestartDone
  , ins (.lea .rdx (at_ .rdi 816))                     -- leaq 816(%rdi), %rdx ; the first block
  , ins (.lea .r11 (at_ .rdi 6295112))                 -- leaq 6295112(%rdi), %r11
                                                       --   the kind of its time
  , ins (.mov (.reg .rcx) (.reg .rax))                 -- movq %rax, %rcx
                                                       --   the blocks to step over
  , .label ".LrestartEnd"
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , ins (.add (.reg .r11) (.imm (.int64 936)))         -- addq $936, %r11    ; the next time
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LrestartEnd")                      -- jne .LrestartEnd
  , .label ".LrestartBlock"
  , ins (.sub (.reg .rdx) (.imm (.int64 393336)))      -- subq $393336, %rdx ; the block before
  , ins (.sub (.reg .r11) (.imm (.int64 936)))         -- subq $936, %r11    ; the time before
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 0)))         -- movq (%rdx), %r10  ; the root of the block
  , ins (.mov (.reg .r9) (.imm (.int64 (.ofNat g))))   -- movq $g, %r9
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10     ; ZF := it is genesis
  , ins (.jcc .z ".LrestartGenesis")                   -- je .LrestartGenesis
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.reg .rcx) (.reg .rax))                 -- movq %rax, %rcx
                                                       --   this block and the older ones
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8 ; past this block
  , .label ".LrestartAnc"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LrestartNext")                     -- jne .LrestartNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LrestartTree")                      -- je .LrestartTree
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LrestartOutside")                   -- je .LrestartOutside
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LrestartNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LrestartAnc")                      -- jne .LrestartAnc
  , .label ".LrestartOutside"
  , ins (.mov (.reg .rcx) (.imm (.int64 2)))           -- movq $2, %rcx
  , ins (.mov (.mem (at_ .r11 0)) (.reg .rcx))         -- movq %rcx, (%r11)  ; the kind of +∞
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx
  , ins (.mov (.mem (at_ .r11 8)) (.reg .rcx))         -- movq %rcx, 8(%r11)
    -- jmp .LrestartSkip
  , ins (.jmp (.rel (.sub (.label ".LrestartSkip") .after_current_instruction)))
  , .label ".LrestartTree"
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.mov (.mem (at_ .r11 0)) (.reg .rcx))         -- movq %rcx, (%r11)
                                                       --   the kind of a finite time
  , ins (.mov (.mem (at_ .r11 8)) (.reg .rsi))         -- movq %rsi, 8(%r11) ; the time t
    -- jmp .LrestartSkip
  , ins (.jmp (.rel (.sub (.label ".LrestartSkip") .after_current_instruction)))
  , .label ".LrestartGenesis"
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx
  , ins (.mov (.mem (at_ .r11 0)) (.reg .rcx))         -- movq %rcx, (%r11)  ; the kind of −∞
  , ins (.mov (.mem (at_ .r11 8)) (.reg .rcx))         -- movq %rcx, 8(%r11)
  , .label ".LrestartSkip"
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LrestartBlock")                    -- jne .LrestartBlock
  , .label ".LrestartDone"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins .ret                                           -- ret
  , .label ".LrestartReject"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins .ret ]                                         -- ret

end GoldilocksAsm
