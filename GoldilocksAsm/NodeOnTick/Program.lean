module

public import GoldilocksAsm.AcOnTick.Program
public import GoldilocksAsm.AcProposal.Program
public import GoldilocksAsm.AcToFG.Program
public import GoldilocksAsm.Attest.Program
public import GoldilocksAsm.MkBlock.Program
public import GoldilocksAsm.NodeOnBlock.Program

/-! # The node handler of a tick: the assembly

The procedure of the handler a node runs at a tick, as a value of kraken's `Program` type. The `.s`
output (the executable `emit`) uses this very definition. Its total correctness is `nodeOnTick_spec`
(`NodeOnTick/Correctness.lean`). -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of the node handler of a tick, without the procedures and the
subroutines it calls: see `nodeOnTickProg`. -/
def nodeOnTickCode (Δ n : Nat) : Program :=
  [ .label "nodeOnTick"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.sub (.reg .rsp) (.imm (.int64 396840)))      -- subq $396840, %rsp
  , ins (.mov (.reg .rbx) (.reg .rdi))                 -- movq %rdi, %rbx    ; the concrete state
  , ins (.mov (.reg .rbp) (.reg .rsi))                 -- movq %rsi, %rbp    ; t
  , ins (.mov (.reg .r12) (.reg .rdx))                 -- movq %rdx, %r12    ; s
  , ins (.mov (.reg .r13) (.reg .rcx))                 -- movq %rcx, %r13    ; self
  , ins (.mov (.reg .r14) (.reg .r9))                  -- movq %r9, %r14     ; the permission
  , ins (.mov (.reg .r15) (.mem (at_ .rsp 396912)))    -- movq 396912(%rsp), %r15 ; the tick output
  , ins (.mov (.mem (at_ .rsp 0)) (.reg .r8))          -- movq %r8, (%rsp)   ; the proposer
  , ins (.lea .r11 (at_ .rsp 16))                      -- leaq 16(%rsp), %r11
  , callTo ".LacSave"                                  -- call .LacSave
  , ins (.lea .r11 (at_ .rsp 1752))                    -- leaq 1752(%rsp), %r11
  , callTo ".LblockSave"                               -- call .LblockSave
  , callTo ".LtickWipe"                                -- call .LtickWipe
  , ins (.mov (.reg .rcx) (.mem (at_ .rsp 0)))         -- movq (%rsp), %rcx
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .rcx) (.reg .rax))                 -- cmpq %rax, %rcx
                                                       --   CF := (the proposer < n)
  , ins (.jcc .nc ".LtickReject")                      -- jae .LtickReject
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .rbp))                 -- movq %rbp, %rsi
  , ins (.mov (.reg .rdx) (.reg .r12))                 -- movq %r12, %rdx
  , ins (.mov (.reg .rcx) (.reg .r13))                 -- movq %r13, %rcx
  , ins (.mov (.reg .r8) (.reg .r14))                  -- movq %r14, %r8
  , callTo "acOnTick"                                  -- call acOnTick
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .z ".LtickReject")                       -- je .LtickReject
  , ins (.cmp (.reg .rax) (.imm (.int64 2)))           -- cmpq $2, %rax      ; ZF := a vote
  , ins (.jcc .nz ".LtickProposal")                    -- jne .LtickProposal
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .r15 0)) (.reg .rax))         -- movq %rax, (%r15)
  , ins (.mov (.mem (at_ .r15 8)) (.reg .rdx))         -- movq %rdx, 8(%r15) ; its head
  , .label ".LtickProposal"
  , ins (.test (.reg .r12) (.reg .r12))                -- testq %r12, %r12   ; ZF := the slot 0
  , ins (.jcc .z ".LtickFG")                           -- je .LtickFG
  , ins (.cmp (.mem (at_ .rsp 0)) (.reg .r13))         -- cmpq %r13, (%rsp)
                                                       --   ZF := self is the proposer
  , ins (.jcc .nz ".LtickFG")                          -- jne .LtickFG
  , ins (.mov (.reg .rdx) (.reg .r12))                 -- movq %r12, %rdx
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .rax (.reg .rax))                  -- mulxq %rax, %rax, %rcx
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax    ; 4Δ·s
  , ins (.cmp (.reg .rbp) (.reg .rax))                 -- cmpq %rax, %rbp
                                                       --   ZF := the start of the slot
  , ins (.jcc .nz ".LtickFG")                          -- jne .LtickFG
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .rbp))                 -- movq %rbp, %rsi
  , ins (.lea .rcx (at_ .r15 472))                     -- leaq 472(%r15), %rcx ; the payload
  , callTo "acProposal"                                -- call acProposal
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .z ".LtickReject")                       -- je .LtickReject
  , ins (.cmp (.reg .rax) (.imm (.int64 2)))           -- cmpq $2, %rax      ; ZF := a parent
  , ins (.jcc .nz ".LtickFG")                          -- jne .LtickFG
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .rbp))                 -- movq %rbp, %rsi
  , ins (.mov (.reg .r8) (.reg .rdx))                  -- movq %rdx, %r8     ; its root
  , ins (.mov (.reg .rdx) (.reg .r12))                 -- movq %r12, %rdx
  , ins (.mov (.reg .rcx) (.reg .r13))                 -- movq %r13, %rcx
  , ins (.mov (.reg .r9) (.mem (at_ .rsp 396904)))     -- movq 396904(%rsp), %r9 ; the digest
  , ins (.lea .rax (at_ .r15 40))                      -- leaq 40(%r15), %rax ; the block
  , ins (.push (.reg .rax))                            -- pushq %rax
  , callTo "mkBlock"                                   -- call mkBlock
  , ins (.pop (.reg .rcx))                             -- popq %rcx
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .z ".LtickReject")                       -- je .LtickReject
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .rbp))                 -- movq %rbp, %rsi
  , ins (.mov (.reg .rdx) (.reg .r12))                 -- movq %r12, %rdx
  , ins (.mov (.reg .rcx) (.reg .r13))                 -- movq %r13, %rcx
  , ins (.mov (.reg .r8) (.reg .r14))                  -- movq %r14, %r8
  , ins (.lea .r9 (at_ .r15 40))                       -- leaq 40(%r15), %r9 ; the block
  , ins (.lea .rax (at_ .r15 472))                     -- leaq 472(%r15), %rax ; the payload
  , ins (.push (.reg .rax))                            -- pushq %rax
  , callTo "nodeOnBlock"                               -- call nodeOnBlock
  , ins (.pop (.reg .rcx))                             -- popq %rcx
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .z ".LtickReject")                       -- je .LtickReject
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.mov (.mem (at_ .r15 32)) (.reg .rcx))        -- movq %rcx, 32(%r15) ; a block is proposed
  , ins (.cmp (.reg .rax) (.imm (.int64 2)))           -- cmpq $2, %rax      ; ZF := a vote
  , ins (.jcc .nz ".LtickFG")                          -- jne .LtickFG
  , ins (.mov (.mem (at_ .r15 16)) (.reg .rcx))        -- movq %rcx, 16(%r15)
  , ins (.mov (.mem (at_ .r15 24)) (.reg .rdx))        -- movq %rdx, 24(%r15) ; its head
  , .label ".LtickFG"
  , ins (.cmp (.mem (at_ .rsp 396896)) (.imm (.int64 0))) -- cmpq $0, 396896(%rsp)
                                                       --   ZF := no FG update is due
  , ins (.jcc .z ".LtickAccept")                       -- je .LtickAccept
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .rbp))                 -- movq %rbp, %rsi
  , ins (.mov (.reg .rdx) (.reg .r12))                 -- movq %r12, %rdx
  , callTo "acToFG"                                    -- call acToFG
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .z ".LtickReject")                       -- je .LtickReject
  , ins (.cmp (.reg .rax) (.imm (.int64 2)))           -- cmpq $2, %rax      ; ZF := a block
  , ins (.jcc .nz ".LtickAccept")                      -- jne .LtickAccept
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .r15 992)) (.reg .rax))       -- movq %rax, 992(%r15)
  , ins (.mov (.mem (at_ .r15 1000)) (.reg .rdx))      -- movq %rdx, 1000(%r15)
                                                       --   its root, the source
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.mov (.reg .rsi) (.reg .r13))                 -- movq %r13, %rsi
  , ins (.lea .rcx (at_ .r15 1016))                    -- leaq 1016(%r15), %rcx ; the attestation
  , callTo "attest"                                    -- call attest
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := rejected
  , ins (.jcc .z ".LtickReject")                       -- je .LtickReject
  , ins (.cmp (.reg .rax) (.imm (.int64 2)))           -- cmpq $2, %rax      ; ZF := an attestation
  , ins (.jcc .nz ".LtickAccept")                      -- jne .LtickAccept
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .r15 1008)) (.reg .rax))      -- movq %rax, 1008(%r15)
  , .label ".LtickAccept"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , jumpTo ".LtickOut"                                 -- jmp .LtickOut
  , .label ".LtickReject"
  , ins (.mov (.reg .rdi) (.reg .rbx))                 -- movq %rbx, %rdi
  , ins (.lea .r11 (at_ .rsp 1752))                    -- leaq 1752(%rsp), %r11
  , callTo ".LblockRestore"                            -- call .LblockRestore
  , ins (.lea .r11 (at_ .rsp 16))                      -- leaq 16(%rsp), %r11
  , callTo ".LacRestore"                               -- call .LacRestore
  , callTo ".LtickWipe"                                -- call .LtickWipe
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , .label ".LtickOut"
  , ins (.add (.reg .rsp) (.imm (.int64 396840)))      -- addq $396840, %rsp
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret                                           -- ret
  , .label ".LtickWipe"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the quadword 0
  , .label ".LtickWipeQword"
  , ins (.mov (.mem (at2_ .r15 .rcx 0)) (.reg .rax))   -- movq %rax, (%r15,%rcx,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 133)))         -- cmpq $133, %rcx    ; CF := one is left
  , ins (.jcc .c ".LtickWipeQword")                    -- jb .LtickWipeQword
  , ins .ret ]                                         -- ret

/-- The implementation of the node handler of a tick for the parameters `Δ`, `k` and `c` of the AC,
the number `n` of validators, the timeout delay `δt`, the genesis root `g`, the parameter
`committeeSize`, `committee`, the switch `on` of the optimistic confirmation and the depth `deep` of
deep sources, if they are on: x86-64 assembly inside Lean. It returns in `rax` 1 when the tick ran,
and 0 when it rejects the call: the proposer is not below `n`, or one of the procedures it calls
rejects its call. The concrete state is as it was when the call is rejected.

The calling convention is System V AMD64 with nine integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the validator `self` in `rcx`, the
proposer of the slot in `r8`, the vote permission of `self` of the slot in `r9` (every quadword but
0 is a permission), at `8(%rsp)` whether the FG update is due (every quadword but 0 says so), at
`16(%rsp)` the digest the caller computed for the block of a proposal, and at `24(%rsp)` the pointer
to the tick output: `tickQwords` quadwords in memory that does not overlap the concrete state, with
the layout in `Common/Layout.lean`. Every quadword of the tick output is written, with zeros where
the tick has nothing to say, and with zeros alone when the call is rejected.

The steps of a tick are the calls of `Node.onTick`, in its order. First `ac_on_tick` (`acOnTick`).
Then, in a slot after 0, at its start and when `self` is the proposer (`.LtickProposal`),
`ac_proposal` (`acProposal`), and, when it returns a parent, the building of the block (`mkBlock`)
and the node handler of a block for it (`nodeOnBlock`), with the payload of the proposal. Then, when
the FG update is due (`.LtickFG`), `ac_to_fg` (`acToFG`), and, when it returns a block, the
attestation duty of the FG for that block (`attest`).

Each of these procedures leaves the concrete state as it was when it rejects its call, but the steps
before it have written. So the call keeps on its stack a copy of the part of `𝒜` with the times
(`.LacSave`) and one of what a block changes (`.LblockSave`), and writes both back at
`.LtickReject`. The record needs no copy: only the last step writes it. `.LtickWipe` writes the tick
output with zeros.

A kraken program is closed, so this one holds all these procedures after its own instructions, and
the subroutines they share once. -/
def nodeOnTickProg (Δ k c n δt g committee : Nat) (on : Bool) (deep : Option Nat) : Program :=
  nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ acProposalCode Δ k n ++ mkBlockCode Δ k n ++
    attCarried ++ nodeOnBlockCode n ++ onBlockProg n δt ++ acOnBlockCode Δ k n ++ acToFGCode Δ k ++
    attestProg n ++ blockCopySubroutines ++ voteSubroutines Δ k c n committee on ++
    confirmation Δ k g committee ++ fgSource Δ g deep

/-! The byte offsets of this procedure, tied to the constants of the layout: its stack (the
proposer, a quadword that is not used, the two copies, the six registers and the return address),
and the parts of a tick output. -/

example : 8 * (2 + acCopyQwords) = 1752 ∧ 8 * (2 + acCopyQwords + blockCopyQwords) = 396840 ∧
    396840 + 8 * 7 = 396896 := ⟨rfl, rfl, rfl⟩
example : 8 * tickBlockAt = 40 ∧ 8 * tickPayloadAt = 472 ∧ 8 * tickSourceAt = 992 ∧
    8 * tickAttAt = 1016 ∧ tickQwords = 133 := ⟨rfl, rfl, rfl, rfl, rfl⟩

end GoldilocksAsm
