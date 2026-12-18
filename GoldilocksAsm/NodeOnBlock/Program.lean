module

public import GoldilocksAsm.OnBlock.Program
public import GoldilocksAsm.AcOnBlock.Program

/-! # The node handler of a block: the assembly

The procedure of the handler a node runs when it receives a block, as a value of kraken's `Program`
type. The `.s` output (the executable `emit`) uses this very definition, and so does the theorem of
its total correctness, `nodeOnBlock_spec` (`NodeOnBlock/Correctness.lean`). -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of the node handler of a block, without the two procedures and
the subroutines it calls: see `nodeOnBlockProg`. -/
def nodeOnBlockCode (n : Nat) : Program :=
  [ .label "nodeOnBlock"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .rbx) (.reg .rdi))                 -- movq %rdi, %rbx    ; the concrete state
  , ins (.mov (.reg .rbp) (.reg .rsi))                 -- movq %rsi, %rbp    ; t
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; self
  , ins (.mov (.reg .r13) (.reg .r8))                  -- movq %r8, %r13     ; the permission
  , ins (.mov (.reg .r14) (.reg .r9))                  -- movq %r9, %r14     ; the block
  , ins (.mov (.reg .r15) (.mem (at_ .rsp 56)))        -- movq 56(%rsp), %r15 ; the AC payload
  , ins (.cmp (.reg .rdx) (.mem (at_ .r14 24)))        -- cmpq 24(%r14), %rdx
                                                       --   CF := the block is of a later slot
  , ins (.jcc .c ".LnodeBlockRefuse")                  -- jb .LnodeBlockRefuse
  , ins (.mov (.reg .rcx) (.mem (at_ .r15 0)))         -- movq (%r15), %rcx  ; the number of votes
  , ins (.cmp (.reg .rcx) (.imm (.int64 17)))          -- cmpq $17, %rcx
                                                       --   CF := the metadata has room
  , ins (.jcc .nc ".LnodeBlockRefuse")                 -- jae .LnodeBlockRefuse
  , ins (.lea .r8 (at_ .r15 8))                        -- leaq 8(%r15), %r8  ; the first vote
  , .label ".LnodeBlockVote"
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx   ; ZF := none is left
  , ins (.jcc .z ".LnodeBlockRoom")                    -- je .LnodeBlockRoom
  , ins (.mov (.reg .r9) (.mem (at_ .r8 0)))           -- movq (%r8), %r9    ; val
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .r9) (.reg .rax))                  -- cmpq %rax, %r9     ; CF := (val < n)
  , ins (.jcc .nc ".LnodeBlockRefuse")                 -- jae .LnodeBlockRefuse
  , ins (.mov (.reg .rax) (.mem (at_ .r8 8)))          -- movq 8(%r8), %rax  ; the slot of the vote
  , ins (.add (.reg .rax) (.imm (.int64 1)))           -- addq $1, %rax
  , ins (.jcc .c ".LnodeBlockRefuse")                  -- jb .LnodeBlockRefuse ; above every slot
  , ins (.cmp (.reg .rax) (.mem (at_ .r14 24)))        -- cmpq 24(%r14), %rax
                                                       --   ZF := of the slot before the block
  , ins (.jcc .nz ".LnodeBlockRefuse")                 -- jne .LnodeBlockRefuse
  , ins (.add (.reg .r8) (.imm (.int64 32)))           -- addq $32, %r8      ; the next vote
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , jumpTo ".LnodeBlockVote"                           -- jmp .LnodeBlockVote
  , .label ".LnodeBlockRoom"
  , ins (.cmp (.mem (at_ .rdi 776)) (.imm (.int64 16))) -- cmpq $16, 776(%rdi)
                                                       --   CF := there is room for a block
  , ins (.jcc .nc ".LnodeBlockRefuse")                 -- jae .LnodeBlockRefuse
  , ins (.sub (.reg .rsp) (.imm (.int64 395096)))      -- subq $395096, %rsp
  , ins (.mov (.mem (at_ .rsp 0)) (.reg .rdx))         -- movq %rdx, (%rsp)  ; s
  , ins (.lea .r11 (at_ .rsp 8))                       -- leaq 8(%rsp), %r11
  , callTo ".LblockSave"                               -- call .LblockSave
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .r14))                 -- movq %r14, %rsi
  , callTo "onBlock"                                   -- call onBlock
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
                                                       --   ZF := rejected, nothing written
  , ins (.jcc .z ".LnodeBlockNone")                    -- je .LnodeBlockNone
  , ins (.mov (.reg .rdx) (.mem (at_ .rsp 784)))       -- movq 784(%rsp), %rdx
                                                       --   the index of the new block
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.lea .r10 (at2_ .rbx .rcx 6294192))           -- leaq 6294192(%rbx,%rcx,8), %r10
                                                       --   its metadata
  , ins (.mov (.reg .rax) (.mem (at_ .r14 24)))        -- movq 24(%r14), %rax
  , ins (.mov (.mem (at_ .r10 0)) (.reg .rax))         -- movq %rax, (%r10)  ; its slot
  , ins (.lea .r8 (at_ .r14 40))                       -- leaq 40(%r14), %r8
  , ins (.lea .r9 (at_ .r10 8))                        -- leaq 8(%r10), %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 49)))          -- movq $49, %rcx
                                                       --   the attestations it carries
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.mov (.reg .r8) (.reg .r15))                  -- movq %r15, %r8
  , ins (.lea .r9 (at_ .r10 400))                      -- leaq 400(%r10), %r9
  , ins (.mov (.reg .rcx) (.imm (.int64 65)))          -- movq $65, %rcx
                                                       --   the declared head votes
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.mov (.mem (at_ .r10 920)) (.reg .rax))       -- movq %rax, 920(%r10)
                                                       --   not received yet: −∞
  , ins (.mov (.mem (at_ .r10 928)) (.reg .rax))       -- movq %rax, 928(%r10)
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .rbp))                 -- movq %rbp, %rsi
  , ins (.mov (.reg .rdx) (.mem (at_ .rsp 0)))         -- movq (%rsp), %rdx
  , ins (.mov (.reg .rcx) (.reg .r12))                 -- movq %r12, %rcx
  , ins (.mov (.reg .r8) (.reg .r13))                  -- movq %r13, %r8
  , ins (.mov (.reg .r9) (.mem (at_ .r14 0)))          -- movq (%r14), %r9   ; the root of the block
  , callTo "acOnBlock"                                 -- call acOnBlock
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .nz ".LnodeBlockOut")                    -- jne .LnodeBlockOut
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.lea .r11 (at_ .rsp 8))                       -- leaq 8(%rsp), %r11
  , callTo ".LblockRestore"                            -- call .LblockRestore
  , .label ".LnodeBlockNone"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , .label ".LnodeBlockOut"
  , ins (.add (.reg .rsp) (.imm (.int64 395096)))      -- addq $395096, %rsp
  , .label ".LnodeBlockLeave"
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret                                           -- ret
  , .label ".LnodeBlockRefuse"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , jumpTo ".LnodeBlockLeave" ]                        -- jmp .LnodeBlockLeave

/-- The implementation of the node handler of a block for the parameters `Δ`, `k` and `c` of the AC,
the number `n` of validators, the timeout delay `δt`, the parameter `committeeSize`, `committee`,
and the switch `on` of the optimistic confirmation: x86-64 assembly inside Lean. It returns in `rax`

* 0 when it rejects the call: the block is of a slot after `s`; the declared head votes are more
  than `declCapacity`, the `val` of one is not below `n`, or one is not of the slot before that of
  the block; the procedure of the block handler rejects the block; or that of `ac_on_block` rejects
  its call;
* 1 when the block is added and the node emits no vote;
* 2 when the block is added and the node emits the vote of `self` in the slot `s` for the root in
  `rdx`.

`rdx` is 0 after 0 and 1. The concrete state is as it was when the call is rejected.

The calling convention is System V AMD64 with seven integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the validator `self` in `rcx`, its
vote permission of the slot in `r8` (every quadword but 0 is a permission), the pointer to the block
argument in `r9`, and at `8(%rsp)` the pointer to the AC payload argument. The three do not overlap,
and the two arguments are not written. The result is a pair of quadwords, which the convention
returns in `rax` and `rdx`.

One loop checks the declared head votes (`.LnodeBlockVote`; `r8` points to the vote, `rcx` counts
the votes left). Then the call takes stack for `s` and for a copy of what a block changes
(`.LblockSave`), and calls the procedure of the block handler (`onBlock`). When that accepts, the
metadata of the new block is written: its slot, the attestations it carries, its declared head
votes, and −∞ as the time it was received. Then it calls the procedure of `ac_on_block`, which
stamps the block. When that rejects, it has left the part of `𝒜` and the times as they were, and the
rest goes back from the copy (`.LblockRestore`).

A kraken program is closed, so this one holds both procedures after its own instructions, and the
subroutines they share once. -/
def nodeOnBlockProg (Δ k c n δt committee : Nat) (on : Bool) : Program :=
  nodeOnBlockCode n ++ onBlockProg n δt ++ acOnBlockCode Δ k n ++
    blockCopySubroutines ++ voteSubroutines Δ k c n committee on

/-! The byte offsets of this procedure, tied to the constants of the layout: its stack, the number
of blocks in the copy, and in the metadata of a block the declared head votes and the time. -/

example : 8 * (1 + blockCopyQwords) = 395096 ∧ 8 * (1 + attQwords) = 784 := ⟨rfl, rfl⟩
example : 8 * metaDeclAt = 400 ∧ 8 * metaStampAt = 920 ∧ payloadQwords = 65 ∧
    1 + itemQwords * blockAttCapacity = 49 := ⟨rfl, rfl, rfl, rfl⟩

end GoldilocksAsm
