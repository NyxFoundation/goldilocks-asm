module

public import GoldilocksAsm.Common.Ac.Program

/-! # `ac_proposal`: the assembly

The procedure of `ac_proposal`, as a value of kraken's `Program` type. The `.s` output (the
executable `emit`) uses this very definition, and the theorem about it (`acProposal_spec` in
`AcProposal/Correctness.lean`) is stated for the same one. -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of `ac_proposal`, without the subroutines it calls: see
`acProposalProg`. -/
def acProposalCode (Δ k n : Nat) : Program :=
  [ .label "acProposal"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.mov (.reg .rbp) (.reg .rcx)) ] ++            -- movq %rcx, %rbp    ; the payload
  slotCheck Δ k ".LacProposalRefuse" ++
  [ ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.sub (.reg .rsp) (.imm (.int64 9464)))        -- subq $9464, %rsp
  , ins (.mov (.reg .rsi) (.reg .rsp))                 -- movq %rsp, %rsi    ; the tables
  , callTo ".LadvanceSlot"                             -- call .LadvanceSlot
  , callTo ".LblockTable"                              -- call .LblockTable
  , callTo ".LlockLoad"                                -- call .LlockLoad
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".Ljoined"                                  -- call .Ljoined
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := not joined
  , ins (.jcc .z ".LacProposalNone")                   -- je .LacProposalNone
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx
  , ins (.xor (.reg .r8) (.reg .r8))                   -- xorq %r8, %r8
  , ins (.mov (.reg .r9) (.imm (.int64 3)))            -- movq $3, %r9       ; both times are +∞
  , callTo ".LpoolView"                                -- call .LpoolView
  , callTo ".LviewSeal"                                -- call .LviewSeal
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
                                                       --   the locks are moved too
  , callTo ".Lunlock"                                  -- call .Lunlock
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".Lanchor"                                  -- call .Lanchor
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 152)))       -- movq 152(%rsi), %rcx ; the viable tree
  , ins (.mov (.reg .r8) (.reg .rbx))                  -- movq %rbx, %r8
  , callTo ".Lhead"                                    -- call .Lhead
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.mov (.reg .r12) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %r12
                                                       --   the root of the parent
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.mov (.mem (at_ .rbp 0)) (.reg .rax))         -- movq %rax, (%rbp)  ; no vote yet
  , ins (.test (.reg .rbx) (.reg .rbx))                -- testq %rbx, %rbx   ; ZF := the slot 0
  , ins (.jcc .z ".LacProposalDone")                   -- je .LacProposalDone
  , ins (.dec (.reg .rbx))                             -- decq %rbx          ; s − 1
  , ins (.lea .r9 (at_ .rbp 8))                        -- leaq 8(%rbp), %r9
                                                       --   the first vote to write
  , ins (.xor (.reg .r10) (.reg .r10))                 -- xorq %r10, %r10
                                                       --   the vote 0 of the pool
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11
  , .label ".LacProposalVote"
  , ins (.cmp (.reg .r10) (.mem (at_ .rdi 6309440)))   -- cmpq 6309440(%rdi), %r10
                                                       --   CF := a vote is left
  , ins (.jcc .nc ".LacProposalDone")                  -- jae .LacProposalDone
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .r11 6309448))) -- movq 6309448(%rdi,%r11,8), %rax ; val
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat n))))  -- movq $n, %rcx
  , ins (.cmp (.reg .rax) (.reg .rcx))                 -- cmpq %rcx, %rax    ; CF := (val < n)
  , ins (.jcc .nc ".LacProposalNext")                  -- jae .LacProposalNext
  , ins (.mov (.reg .r8) (.mem (at2_ .rdi .r11 6309456))) -- movq 6309456(%rdi,%r11,8), %r8 ; head
  , ins (.lea .rcx (at_ .rsi 176))                     -- leaq 176(%rsi), %rcx
                                                       --   the first vote of the view
  , .label ".LacProposalFind"
  , ins (.cmp (.mem (at_ .rcx 0)) (.reg .rax))         -- cmpq %rax, (%rcx)  ; ZF := the same val
  , ins (.jcc .nz ".LacProposalOther")                 -- jne .LacProposalOther
  , ins (.cmp (.mem (at_ .rcx 8)) (.reg .r8))          -- cmpq %r8, 8(%rcx)  ; ZF := the same head
  , ins (.jcc .z ".LacProposalFound")                  -- je .LacProposalFound
  , .label ".LacProposalOther"
  , ins (.add (.reg .rcx) (.imm (.int64 32)))          -- addq $32, %rcx
                                                       --   the next vote of the view
  , jumpTo ".LacProposalFind"                          -- jmp .LacProposalFind
  , .label ".LacProposalFound"
  , ins (.mov (.reg .rdx) (.mem (at_ .rcx 24)))        -- movq 24(%rcx), %rdx
                                                       --   the flags of the vote
  , ins (.and (.reg .rdx) (.imm (.int64 1)))           -- andq $1, %rdx
                                                       --   whether it is in the support
  , ins (.mov (.mem (at_ .r9 0)) (.reg .rax))          -- movq %rax, (%r9)
  , ins (.mov (.mem (at_ .r9 8)) (.reg .rbx))          -- movq %rbx, 8(%r9)
  , ins (.mov (.mem (at_ .r9 16)) (.reg .r8))          -- movq %r8, 16(%r9)
  , ins (.mov (.mem (at_ .r9 24)) (.reg .rdx))         -- movq %rdx, 24(%r9)
  , ins (.add (.reg .r9) (.imm (.int64 32)))           -- addq $32, %r9
  , ins (.mov (.reg .rdx) (.mem (at_ .rbp 0)))         -- movq (%rbp), %rdx
  , ins (.inc (.reg .rdx))                             -- incq %rdx
  , ins (.mov (.mem (at_ .rbp 0)) (.reg .rdx))         -- movq %rdx, (%rbp)  ; one vote more
  , .label ".LacProposalNext"
  , ins (.inc (.reg .r10))                             -- incq %r10
  , ins (.add (.reg .r11) (.imm (.int64 3)))           -- addq $3, %r11      ; three quadwords each
  , jumpTo ".LacProposalVote"                          -- jmp .LacProposalVote
  , .label ".LacProposalDone"
  , ins (.mov (.reg .rax) (.imm (.int64 2)))           -- movq $2, %rax
  , ins (.mov (.reg .rdx) (.reg .r12))                 -- movq %r12, %rdx
                                                       --   the root of the parent
  , jumpTo ".LacProposalOut"                           -- jmp .LacProposalOut
  , .label ".LacProposalNone"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , .label ".LacProposalOut"
  , ins (.add (.reg .rsp) (.imm (.int64 9464)))        -- addq $9464, %rsp
  , .label ".LacProposalLeave"
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret                                           -- ret
  , .label ".LacProposalRefuse"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , jumpTo ".LacProposalLeave" ]                       -- jmp .LacProposalLeave

/-- The implementation of `ac_proposal` for the parameters `Δ` and `k` of the AC, the number `n` of
validators and the parameter `committeeSize`, `committee`: x86-64 assembly inside Lean. It returns
in `rax`

* 0 when it rejects the call: `t` is not a time of the slot `s`, `s` is below `m`, or `t` or
  `4Δ·(s + k + 2)` reaches the upper bound on times;
* 1 when it ran and `ac_proposal` returns nothing, as the node has not joined;
* 2 when it ran and `ac_proposal` returns the parent with the root in `rdx` and the payload at the
  last argument.

`rdx` is 0 after 0 and 1. The concrete state is not written when the call is rejected; else the
current slot moves to `s` (`.LadvanceSlot`), and nothing else of it is written. The payload is
written only when the call returns 2: the number of votes and the votes, and no quadword after them.

The calling convention is System V AMD64 with four integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, and in `rcx` the pointer to
`payloadQwords` quadwords for the payload, in memory that does not overlap the concrete state, with
the layout of an AC payload argument (`Common/Layout.lean`). The votes of the payload are those of
the pool of the slot `s − 1`, in the order of the pool, and the support flag of a vote says whether
it is also in the support. The result is a pair of quadwords, which the convention returns in `rax`
and `rdx`.

After the checks (`slotCheck`) the call takes stack for a block table, with its view table and its
lock table, at `rsi`, and fills the block table and the lock table. For a node that has joined
(`.Ljoined`), the view table gets the view of the whole pool (`.LpoolView`, `.LviewSeal`), the locks
of the lock table are unlocked against it (`.Lunlock`), and the parent is the head of the walk
through the viable tree (`.Lhead`) from the anchor (`.Lanchor`); its root goes to `r12`. One loop
then goes over the votes of the pool (`.LacProposalVote`; `r10` is the index, `r11` three times
that, `r9` points to the vote to write), finds each in the view table (`.LacProposalFind`) and
writes it with the bit 0 of its flags there. -/
def acProposalProg (Δ k n committee : Nat) : Program :=
  acProposalCode Δ k n ++ acSubroutines ++ joined Δ ++ poolView n ++ unlock committee ++ head

end GoldilocksAsm
