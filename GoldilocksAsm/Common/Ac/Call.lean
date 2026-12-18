module

public import GoldilocksAsm.Common.Ac.Program

/-! # What the procedures of the calls of the AC and of the node handlers have in common

A call that rejects leaves its concrete state as it was. The calls that vote or that receive a block
know only at the end whether what they computed fits in the concrete state, so they write the
concrete state as they go, keep a copy of what they can write on the stack, and write the copy back
when they reject. This file holds the copies as subroutines (`acCopySubroutines`, and for the node
handlers that add a block also `blockCopySubroutines`), what the procedures of `ac_on_tick`,
`ac_on_message` and `ac_on_block` start and end with (`callStart`, which is `callChecks` and
`callFrame`, and `callEnd`), and the list of the subroutines these three need (`voteSubroutines`).

The procedures that work on the part of `𝒜` read the pools of votes, the locks and the metadata of
the blocks by the numbers the concrete state gives, and need these numbers to be at most the
capacities of `Common/Layout.lean`. The representation invariant with all the parts of a concrete
state says that they are (`InvNode`, `Common/ConcreteState/Node.lean`).

The subroutines here keep the convention of `Common/Ac/Program.lean`: the pointer to the concrete
state is in `rdi`, they are reached by `call`, and each says which registers it writes. -/

@[expose] public section

namespace GoldilocksAsm

/-- **A copy of quadwords** (`.Lcopy`): the number of quadwords in `rcx` is copied from `r8` to
`r9`, the last one first. It writes `rax` and `rcx`, and no memory but the quadwords at `r9`. -/
def quadwordCopy : Program :=
  [ .label ".Lcopy"
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx   ; ZF := none is left
  , ins (.jcc .z ".LcopyDone")                         -- je .LcopyDone
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.mov (.reg .rax) (.mem (at2_ .r8 .rcx 0)))    -- movq (%r8,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .r9 .rcx 0)) (.reg .rax))    -- movq %rax, (%r9,%rcx,8)
  , jumpTo ".Lcopy"                                    -- jmp .Lcopy
  , .label ".LcopyDone"
  , ins .ret ]                                         -- ret

/-- **The copy of the part of `𝒜`** (`.LacSave`): for a concrete state in `rdi`, the `acCopyQwords`
quadwords at `r11` get the part of `𝒜`, and after it the kind and the time of each of the
`blockCapacity` items of the metadata of the blocks: all that a call of the AC can write. It writes
`rax`, `rcx` and `r8` to `r10`, and no memory but the copy and the return address of `.Lcopy`.

One loop goes over the items of the metadata (`.LacSaveTime`; `r10` counts the items left). -/
def acSave : Program :=
  [ .label ".LacSave"
  , ins (.lea .r8 (at_ .rdi 6309432))                  -- leaq 6309432(%rdi), %r8 ; the part of 𝒜
  , ins (.mov (.reg .r9) (.reg .r11))                  -- movq %r11, %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 185)))         -- movq $185, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.lea .r8 (at_ .rdi 6295112))                  -- leaq 6295112(%rdi), %r8 ; the first time
  , ins (.lea .r9 (at_ .r11 1480))                     -- leaq 1480(%r11), %r9
  , ins (.mov (.reg .r10) (.imm (.int64 16)))          -- movq $16, %r10
  , .label ".LacSaveTime"
  , ins (.mov (.reg .rcx) (.imm (.int64 2)))           -- movq $2, %rcx
                                                       --   its kind, and the time
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.add (.reg .r8) (.imm (.int64 936)))          -- addq $936, %r8     ; the next time
  , ins (.add (.reg .r9) (.imm (.int64 16)))           -- addq $16, %r9
  , ins (.dec (.reg .r10))                             -- decq %r10
  , ins (.jcc .nz ".LacSaveTime")                      -- jne .LacSaveTime
  , ins .ret ]                                         -- ret

/-- **The part of `𝒜` from its copy** (`.LacRestore`): the quadwords `.LacSave` copied from the
concrete state in `rdi` to `r11` go back to the concrete state. It writes the registers `.LacSave`
writes, and no memory but those quadwords of the concrete state and the return address of
`.Lcopy`. -/
def acRestore : Program :=
  [ .label ".LacRestore"
  , ins (.mov (.reg .r8) (.reg .r11))                  -- movq %r11, %r8
  , ins (.lea .r9 (at_ .rdi 6309432))                  -- leaq 6309432(%rdi), %r9 ; the part of 𝒜
  , ins (.mov (.reg .rcx) (.imm (.int64 185)))         -- movq $185, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.lea .r8 (at_ .r11 1480))                     -- leaq 1480(%r11), %r8
  , ins (.lea .r9 (at_ .rdi 6295112))                  -- leaq 6295112(%rdi), %r9 ; the first time
  , ins (.mov (.reg .r10) (.imm (.int64 16)))          -- movq $16, %r10
  , .label ".LacRestoreTime"
  , ins (.mov (.reg .rcx) (.imm (.int64 2)))           -- movq $2, %rcx
                                                       --   its kind, and the time
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.add (.reg .r8) (.imm (.int64 16)))           -- addq $16, %r8
  , ins (.add (.reg .r9) (.imm (.int64 936)))          -- addq $936, %r9     ; the next time
  , ins (.dec (.reg .r10))                             -- decq %r10
  , ins (.jcc .nz ".LacRestoreTime")                   -- jne .LacRestoreTime
  , ins .ret ]                                         -- ret

/-- **The copy of what a block changes** (`.LblockSave`): for a concrete state in `rdi`, the
`blockCopyQwords` quadwords at `r11` get the quadwords before the blocks (the attestations, the
number of blocks, the roots of `F` and `J`, `hj` and `hmax`) and, when the concrete state has room
for one more block, the quadwords of the block after the last one and those of its metadata. It
writes `rax`, `rcx`, `rdx`, `r8` and `r9`, and no memory but the copy and the return address of
`.Lcopy`. -/
def blockSave : Program :=
  [ .label ".LblockSave"
  , ins (.mov (.reg .r8) (.reg .rdi))                  -- movq %rdi, %r8
  , ins (.mov (.reg .r9) (.reg .r11))                  -- movq %r11, %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 102)))         -- movq $102, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rdx
                                                       --   the number of blocks
  , ins (.cmp (.reg .rdx) (.imm (.int64 16)))          -- cmpq $16, %rdx     ; CF := there is room
  , ins (.jcc .nc ".LblockSaveDone")                   -- jae .LblockSaveDone
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.lea .r8 (at2_ .rdi .rcx 816))                -- leaq 816(%rdi,%rcx,8), %r8
                                                       --   the block after the last one
  , ins (.lea .r9 (at_ .r11 816))                      -- leaq 816(%r11), %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.lea .r8 (at2_ .rdi .rcx 6294192))            -- leaq 6294192(%rdi,%rcx,8), %r8
                                                       --   its metadata
  , ins (.lea .r9 (at_ .r11 394152))                   -- leaq 394152(%r11), %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , .label ".LblockSaveDone"
  , ins .ret ]                                         -- ret

/-- **What a block changed, from its copy** (`.LblockRestore`): the quadwords `.LblockSave` copied
from the concrete state in `rdi` to `r11` go back to the concrete state. The number of blocks is one
of them, and goes back first. It writes the registers `.LblockSave` writes, and no memory but those
quadwords of the concrete state and the return address of `.Lcopy`. -/
def blockRestore : Program :=
  [ .label ".LblockRestore"
  , ins (.mov (.reg .r8) (.reg .r11))                  -- movq %r11, %r8
  , ins (.mov (.reg .r9) (.reg .rdi))                  -- movq %rdi, %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 102)))         -- movq $102, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rdx
                                                       --   the number of blocks
  , ins (.cmp (.reg .rdx) (.imm (.int64 16)))          -- cmpq $16, %rdx     ; CF := there was room
  , ins (.jcc .nc ".LblockRestoreDone")                -- jae .LblockRestoreDone
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.lea .r9 (at2_ .rdi .rcx 816))                -- leaq 816(%rdi,%rcx,8), %r9
                                                       --   the block after the last one
  , ins (.lea .r8 (at_ .r11 816))                      -- leaq 816(%r11), %r8
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.lea .r9 (at2_ .rdi .rcx 6294192))            -- leaq 6294192(%rdi,%rcx,8), %r9
                                                       --   its metadata
  , ins (.lea .r8 (at_ .r11 394152))                   -- leaq 394152(%r11), %r8
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , .label ".LblockRestoreDone"
  , ins .ret ]                                         -- ret

/-- The subroutines of the copy of the part of `𝒜`, one after the other: `quadwordCopy`, `acSave`
and `acRestore`. -/
def acCopySubroutines : Program := quadwordCopy ++ acSave ++ acRestore

/-- The subroutines of the copy of what a block changes, one after the other: `blockSave` and
`blockRestore`. They call `.Lcopy`, so a procedure has them besides those of `acCopySubroutines`. -/
def blockCopySubroutines : Program := blockSave ++ blockRestore

/-- **The checks a call that can vote starts with**, for the parameters `Δ` and `k` of the AC, the
number `n` of validators and the prefix `l` of the labels of the procedure. The call has the
concrete state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the validator `self` in
`rcx`, its vote permission of the slot in `r8` and one more argument in `r9`. The callee-saved
registers go to the stack, and `self`, the permission and that argument to `r12`, `r13` and `r14`.
The call is rejected, at `lRefuse`, by the checks of `slotCheck` and when `self` is not below
`n`. -/
def callChecks (l : String) (Δ k n : Nat) : Program :=
  [ ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; self
  , ins (.mov (.reg .r13) (.reg .r8))                  -- movq %r8, %r13     ; the permission
  , ins (.mov (.reg .r14) (.reg .r9)) ] ++             -- movq %r9, %r14
  slotCheck Δ k (l ++ "Refuse") ++
  [ ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .r12) (.reg .rax))                 -- cmpq %rax, %r12    ; CF := (self < n)
  , ins (.jcc .nc (l ++ "Refuse")) ]                   -- jae …Refuse

/-- **The frame of a call that can vote.** The call takes `callFrameBytes` bytes of stack for a
block table, with its view table and its lock table, at `rsi`, and for the copy of the part of `𝒜`
after them (`.LacSave`); `rbx` becomes `s` and `rbp` becomes `t`; the current slot moves to `s`
(`.LadvanceSlot`), the block table is filled (`.LblockTable`), and the locks go to the lock table
(`.LlockLoad`). -/
def callFrame : Program :=
  [ ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .rbp) (.reg .rsi))                 -- movq %rsi, %rbp    ; t
  , ins (.sub (.reg .rsp) (.imm (.int64 11200)))       -- subq $11200, %rsp
  , ins (.mov (.reg .rsi) (.reg .rsp))                 -- movq %rsp, %rsi    ; the tables
  , ins (.lea .r11 (at_ .rsi 9464))                    -- leaq 9464(%rsi), %r11
  , callTo ".LacSave"                                  -- call .LacSave
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".LadvanceSlot"                             -- call .LadvanceSlot
  , callTo ".LblockTable"                              -- call .LblockTable
  , callTo ".LlockLoad" ]                              -- call .LlockLoad

/-- **The start of a call that can vote**, for the parameters `Δ` and `k` of the AC, the number `n`
of validators and the prefix `l` of the labels of the procedure: the checks (`callChecks`), the
instructions `more`, which can reject the call at `lRefuse` too, and then the frame of the call
(`callFrame`). -/
def callStart (l : String) (Δ k n : Nat) (more : Program) : Program :=
  callChecks l Δ k n ++ more ++ callFrame

/-- **The end of a call that can vote** (`lEnd`), for the prefix `l` of the labels of the procedure.
`rax` is 2 when the node votes, with the root of the head it votes for in `rdx`, 1 when it does not,
and 0 when a vote did not fit in its pool. The locks of the lock table go back to the concrete state
(`.LlockStore`), and the call returns `rax`, with the root in `rdx` after 2 and 0 there after 1.
When `rax` is 0 or the locks do not fit, the concrete state is written back from its copy (`lBack`,
`.LacRestore`), and the call returns 0 in both, as a call rejected before it wrote anything
(`lRefuse`). -/
def callEnd (l : String) : Program :=
  [ .label (l ++ "End")
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
                                                       --   ZF := a vote did not fit
  , ins (.jcc .z (l ++ "Back"))                        -- je …Back
  , ins (.mov (.reg .r12) (.reg .rax))                 -- movq %rax, %r12
  , ins (.mov (.reg .r13) (.reg .rdx))                 -- movq %rdx, %r13
  , callTo ".LlockStore"                               -- call .LlockStore
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
                                                       --   ZF := the locks do not fit
  , ins (.jcc .z (l ++ "Back"))                        -- je …Back
  , ins (.mov (.reg .rax) (.reg .r12))                 -- movq %r12, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , ins (.cmp (.reg .rax) (.imm (.int64 2)))           -- cmpq $2, %rax      ; ZF := the node votes
  , ins (.jcc .nz (l ++ "Out"))                        -- jne …Out
  , ins (.mov (.reg .rdx) (.reg .r13))                 -- movq %r13, %rdx    ; for this root
  , .label (l ++ "Out")
  , ins (.add (.reg .rsp) (.imm (.int64 11200)))       -- addq $11200, %rsp
  , .label (l ++ "Leave")
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret                                           -- ret
  , .label (l ++ "Back")
  , ins (.lea .r11 (at_ .rsi 9464))                    -- leaq 9464(%rsi), %r11
  , callTo ".LacRestore"                               -- call .LacRestore
  , ins (.add (.reg .rsp) (.imm (.int64 11200)))       -- addq $11200, %rsp
  , .label (l ++ "Refuse")
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , jumpTo (l ++ "Leave") ]                            -- jmp …Leave

/-- The subroutines a call that can vote needs, for the parameters `Δ`, `k` and `c` of the AC, the
number `n` of validators, the parameter `committeeSize`, `committee`, and the switch `on` of the
optimistic confirmation: those of `Common/Ac/Program.lean` up to the voting transition, and those of
the copy of the part of `𝒜`. -/
def voteSubroutines (Δ k c n committee : Nat) (on : Bool) : Program :=
  acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++ unlock committee ++ head ++
    voteDomain Δ ++ fastLock k c ++ optimistic Δ n committee on ++ tryVote Δ ++ acCopySubroutines

/-! The byte offsets of this file, tied to the constants of the layout: the part of `𝒜` and the
times of the blocks, the quadwords before the blocks, a block and its metadata; the two copies; and
the stack of a call. -/

example : 8 * acAt = 6309432 ∧ stateQwords - acAt = 185 ∧ 8 * 185 = 1480 := ⟨rfl, rfl, rfl⟩
example : 8 * (metaAt 0 + metaStampAt) = 6295112 ∧ 8 * metaQwords = 936 ∧
    8 * metaAt 0 = 6294192 ∧ metaQwords = 117 := ⟨rfl, rfl, rfl, rfl⟩
example : attQwords + 5 = 102 ∧ 8 * 102 = 816 ∧ blockQwords = 49167 ∧
    8 * (102 + blockQwords) = 394152 := ⟨rfl, rfl, rfl, rfl⟩
example : 8 * (lockTableAt + lockTableQwords) = 9464 ∧ callFrameBytes = 11200 := ⟨rfl, rfl⟩

end GoldilocksAsm
