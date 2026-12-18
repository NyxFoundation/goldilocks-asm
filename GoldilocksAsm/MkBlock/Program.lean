module

public import GoldilocksAsm.Common.Ac.Call

/-! # The block of a proposal: the assembly

The procedure that builds the block of a proposal, as a value of kraken's `Program` type. The `.s`
output (the executable `emit`) uses this very definition, and the theorem about it (`mkBlock_spec`
in `MkBlock/Correctness.lean`) is stated for the same one. -/

@[expose] public section

namespace GoldilocksAsm

/-- **Whether a chain carried an attestation** (`.LattCarried`): for a concrete state in `rdi`, the
pointer to an attestation of the concrete state in `rdx` and a set of blocks in `r10`, `rax` gets 1
when the metadata of one of the blocks has the attestation, and 0 otherwise. It writes `rcx`, `r8`,
`r9` and `r11`, and nothing to memory.

One loop goes over the blocks from the oldest on (`.LattCarriedBlock`; `rcx` is the index, `r8`
points to the metadata of the block) and ends at the first block whose bit is above the set. For a
block of the set, one goes over the attestations it carried (`.LattCarriedItem`; `r9` points to the
item, `r11` counts the items left). Two items are the same when `val`, `h` and `T` are equal, the
two low bits of the flags are equal, and, when there is a finality pair, the pairs are equal. -/
def attCarried : Program :=
  [ .label ".LattCarried"
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the block 0
  , ins (.lea .r8 (at_ .rdi 6294192))                  -- leaq 6294192(%rdi), %r8 ; its metadata
  , .label ".LattCarriedBlock"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .rcx)                  -- shlxq %rcx, %rax, %rax ; its bit
  , ins (.cmp (.reg .r10) (.reg .rax))                 -- cmpq %rax, %r10
                                                       --   CF := no block of the set is left
  , ins (.jcc .c ".LattCarriedNo")                     -- jb .LattCarriedNo
  , ins (.test (.reg .r10) (.reg .rax))                -- testq %rax, %r10   ; ZF := not in the set
  , ins (.jcc .z ".LattCarriedNextBlock")              -- je .LattCarriedNextBlock
  , ins (.mov (.reg .r11) (.mem (at_ .r8 8)))          -- movq 8(%r8), %r11
                                                       --   the number of attestations
  , ins (.lea .r9 (at_ .r8 16))                        -- leaq 16(%r8), %r9  ; the first one
  , .label ".LattCarriedItem"
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11   ; ZF := none is left
  , ins (.jcc .z ".LattCarriedNextBlock")              -- je .LattCarriedNextBlock
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rax  ; val
  , ins (.cmp (.mem (at_ .r9 0)) (.reg .rax))          -- cmpq %rax, (%r9)
  , ins (.jcc .nz ".LattCarriedNext")                  -- jne .LattCarriedNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.cmp (.mem (at_ .r9 8)) (.reg .rax))          -- cmpq %rax, 8(%r9)
  , ins (.jcc .nz ".LattCarriedNext")                  -- jne .LattCarriedNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.cmp (.mem (at_ .r9 16)) (.reg .rax))         -- cmpq %rax, 16(%r9)
  , ins (.jcc .nz ".LattCarriedNext")                  -- jne .LattCarriedNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax
                                                       --   the flags of the item
  , ins (.xor (.reg .rax) (.mem (at_ .r9 24)))         -- xorq 24(%r9), %rax
                                                       --   the bits in which they differ
  , ins (.test (.reg .rax) (.imm (.int64 3)))          -- testq $3, %rax
                                                       --   ZF := the two low bits agree
  , ins (.jcc .nz ".LattCarriedNext")                  -- jne .LattCarriedNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LattCarriedYes")                    -- je .LattCarriedYes
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %rax
                                                       --   the height of the pair
  , ins (.cmp (.mem (at_ .r9 32)) (.reg .rax))         -- cmpq %rax, 32(%r9)
  , ins (.jcc .nz ".LattCarriedNext")                  -- jne .LattCarriedNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax ; the root of the pair
  , ins (.cmp (.mem (at_ .r9 40)) (.reg .rax))         -- cmpq %rax, 40(%r9)
  , ins (.jcc .z ".LattCarriedYes")                    -- je .LattCarriedYes
  , .label ".LattCarriedNext"
  , ins (.add (.reg .r9) (.imm (.int64 48)))           -- addq $48, %r9      ; the next item
  , ins (.dec (.reg .r11))                             -- decq %r11
  , jumpTo ".LattCarriedItem"                          -- jmp .LattCarriedItem
  , .label ".LattCarriedNextBlock"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .r8) (.imm (.int64 936)))          -- addq $936, %r8     ; the next metadata
  , jumpTo ".LattCarriedBlock"                         -- jmp .LattCarriedBlock
  , .label ".LattCarriedYes"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins .ret                                           -- ret
  , .label ".LattCarriedNo"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins .ret ]                                         -- ret

/-- The instructions of the procedure of the block of a proposal, without the shared subroutines it
calls: see `mkBlockProg`. -/
def mkBlockCode (Δ k n : Nat) : Program :=
  [ .label "mkBlock"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; self
  , ins (.mov (.reg .r13) (.reg .r8))                  -- movq %r8, %r13
                                                       --   the root of the parent
  , ins (.mov (.reg .r14) (.reg .r9)) ] ++             -- movq %r9, %r14     ; the digest
  slotCheck Δ k ".LmkBlockRefuse" ++
  [ ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .r12) (.reg .rax))                 -- cmpq %rax, %r12    ; CF := (self < n)
  , ins (.jcc .nc ".LmkBlockRefuse")                   -- jae .LmkBlockRefuse
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.sub (.reg .rsp) (.imm (.int64 168)))         -- subq $168, %rsp
  , ins (.mov (.reg .rsi) (.reg .rsp))                 -- movq %rsp, %rsi    ; the block table
  , callTo ".LblockTable"                              -- call .LblockTable
  , ins (.mov (.reg .rdx) (.reg .r13))                 -- movq %r13, %rdx
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := no such block
  , ins (.jcc .z ".LmkBlockBack")                      -- je .LmkBlockBack
  , ins (.mov (.reg .r10) (.mem (at2_ .rsi .rax 0)))   -- movq (%rsi,%rax,8), %r10
                                                       --   the chain of the parent
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.lea .rbp (at2_ .rdi .rcx 816))               -- leaq 816(%rdi,%rcx,8), %rbp ; the parent
  , ins (.xor (.reg .r15) (.reg .r15))                 -- xorq %r15, %r15    ; none is taken yet
  , ins (.xor (.reg .rsi) (.reg .rsi))                 -- xorq %rsi, %rsi    ; the attestation 0
  , ins (.lea .rdx (at_ .rdi 8))                       -- leaq 8(%rdi), %rdx
  , .label ".LmkBlockAtt"
  , ins (.cmp (.reg .rsi) (.mem (at_ .rdi 0)))         -- cmpq (%rdi), %rsi  ; CF := one is left
  , ins (.jcc .nc ".LmkBlockChosen")                   -- jae .LmkBlockChosen
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.cmp (.mem (at_ .rbp 40)) (.reg .rax))        -- cmpq %rax, 40(%rbp)
                                                       --   ZF := h is that of the parent
  , ins (.jcc .nz ".LmkBlockPending")                  -- jne .LmkBlockPending
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.cmp (.mem (at_ .rbp 48)) (.reg .rax))        -- cmpq %rax, 48(%rbp)
                                                       --   ZF := T is Th of the parent
  , ins (.jcc .z ".LmkBlockValid")                     -- je .LmkBlockValid
  , jumpTo ".LmkBlockNext"                             -- jmp .LmkBlockNext
  , .label ".LmkBlockPending"
  , ins (.cmp (.reg .rax) (.mem (at_ .rbp 40)))        -- cmpq 40(%rbp), %rax
                                                       --   CF := (h < h of the parent)
  , ins (.jcc .nc ".LmkBlockNext")                     -- jae .LmkBlockNext
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rcx
                                                       --   the flags of the attestation
  , ins (.test (.reg .rcx) (.imm (.int64 2)))          -- testq $2, %rcx
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LmkBlockNext")                      -- je .LmkBlockNext
  , ins (.cmp (.mem (at_ .rbp 96)) (.imm (.int64 0)))  -- cmpq $0, 96(%rbp)  ; ZF := no pending pair
  , ins (.jcc .z ".LmkBlockNext")                      -- je .LmkBlockNext
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %rcx
                                                       --   the height of the pair
  , ins (.cmp (.mem (at_ .rbp 104)) (.reg .rcx))       -- cmpq %rcx, 104(%rbp)
                                                       --   ZF := the heights agree
  , ins (.jcc .nz ".LmkBlockNext")                     -- jne .LmkBlockNext
  , ins (.cmp (.reg .rcx) (.reg .rax))                 -- cmpq %rax, %rcx    ; CF := (it is below h)
  , ins (.jcc .nc ".LmkBlockNext")                     -- jae .LmkBlockNext
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rcx ; the root of the pair
  , ins (.cmp (.mem (at_ .rbp 112)) (.reg .rcx))       -- cmpq %rcx, 112(%rbp)
                                                       --   ZF := the roots agree
  , ins (.jcc .nz ".LmkBlockNext")                     -- jne .LmkBlockNext
  , .label ".LmkBlockValid"
  , callTo ".LattCarried"                              -- call .LattCarried
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
                                                       --   ZF := the chain did not carry it
  , ins (.jcc .nz ".LmkBlockNext")                     -- jne .LmkBlockNext
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .rsi)                  -- shlxq %rsi, %rax, %rax ; its bit
  , ins (.or (.reg .r15) (.reg .rax))                  -- orq %rax, %r15
  , .label ".LmkBlockNext"
  , ins (.inc (.reg .rsi))                             -- incq %rsi
  , ins (.add (.reg .rdx) (.imm (.int64 48)))          -- addq $48, %rdx     ; the next attestation
  , jumpTo ".LmkBlockAtt"                              -- jmp .LmkBlockAtt
  , .label ".LmkBlockChosen"
  , ins (.popcnt .rax (.reg .r15))                     -- popcntq %r15, %rax
  , ins (.cmp (.reg .rax) (.imm (.int64 9)))           -- cmpq $9, %rax
                                                       --   CF := a block can carry them
  , ins (.jcc .nc ".LmkBlockBack")                     -- jae .LmkBlockBack
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".LadvanceSlot"                             -- call .LadvanceSlot
  , ins (.mov (.reg .r9) (.mem (at_ .rsp 224)))        -- movq 224(%rsp), %r9 ; the block to write
  , ins (.mov (.mem (at_ .r9 0)) (.reg .r14))          -- movq %r14, (%r9)   ; its root
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .r9 8)) (.reg .rax))          -- movq %rax, 8(%r9)  ; it has a parent
  , ins (.mov (.mem (at_ .r9 16)) (.reg .r13))         -- movq %r13, 16(%r9)
  , ins (.mov (.mem (at_ .r9 24)) (.reg .rbx))         -- movq %rbx, 24(%r9) ; its slot
  , ins (.mov (.mem (at_ .r9 32)) (.reg .r12))         -- movq %r12, 32(%r9) ; its proposer
  , ins (.popcnt .rax (.reg .r15))                     -- popcntq %r15, %rax
  , ins (.mov (.mem (at_ .r9 40)) (.reg .rax))         -- movq %rax, 40(%r9)
                                                       --   the number of attestations
  , ins (.add (.reg .r9) (.imm (.int64 48)))           -- addq $48, %r9
                                                       --   the first item to write
  , ins (.lea .r8 (at_ .rdi 8))                        -- leaq 8(%rdi), %r8  ; the attestation 0
  , ins (.mov (.reg .rdx) (.imm (.int64 1)))           -- movq $1, %rdx      ; its bit
  , .label ".LmkBlockItem"
  , ins (.cmp (.reg .r15) (.reg .rdx))                 -- cmpq %rdx, %r15    ; CF := none is left
  , ins (.jcc .c ".LmkBlockPad")                       -- jb .LmkBlockPad
  , ins (.test (.reg .r15) (.reg .rdx))                -- testq %rdx, %r15   ; ZF := not taken
  , ins (.jcc .z ".LmkBlockItemNext")                  -- je .LmkBlockItemNext
  , ins (.mov (.reg .rcx) (.imm (.int64 6)))           -- movq $6, %rcx
  , callTo ".Lcopy"                                    -- call .Lcopy
  , ins (.add (.reg .r9) (.imm (.int64 48)))           -- addq $48, %r9
  , .label ".LmkBlockItemNext"
  , ins (.add (.reg .r8) (.imm (.int64 48)))           -- addq $48, %r8
  , ins (.add (.reg .rdx) (.reg .rdx))                 -- addq %rdx, %rdx
  , jumpTo ".LmkBlockItem"                             -- jmp .LmkBlockItem
  , .label ".LmkBlockPad"
  , ins (.mov (.reg .rcx) (.mem (at_ .rsp 224)))       -- movq 224(%rsp), %rcx
  , ins (.add (.reg .rcx) (.imm (.int64 432)))         -- addq $432, %rcx    ; past the block
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , .label ".LmkBlockZero"
  , ins (.cmp (.reg .r9) (.reg .rcx))                  -- cmpq %rcx, %r9
                                                       --   ZF := no quadword is left
  , ins (.jcc .z ".LmkBlockDone")                      -- je .LmkBlockDone
  , ins (.mov (.mem (at_ .r9 0)) (.reg .rax))          -- movq %rax, (%r9)
  , ins (.add (.reg .r9) (.imm (.int64 8)))            -- addq $8, %r9
  , jumpTo ".LmkBlockZero"                             -- jmp .LmkBlockZero
  , .label ".LmkBlockDone"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.add (.reg .rsp) (.imm (.int64 168)))         -- addq $168, %rsp
  , .label ".LmkBlockLeave"
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret                                           -- ret
  , .label ".LmkBlockBack"
  , ins (.add (.reg .rsp) (.imm (.int64 168)))         -- addq $168, %rsp
  , .label ".LmkBlockRefuse"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , jumpTo ".LmkBlockLeave" ]                          -- jmp .LmkBlockLeave

/-- The implementation of the building of the block to propose for the parameters `Δ` and `k` of the
AC and the number `n` of validators: x86-64 assembly inside Lean. It returns in `rax` 1 when it
wrote the block, and 0 when it rejects the call: `t` is not a time of the slot `s`, `s` is below
`m`, `4Δ·(s + k + 2)` reaches the upper bound on times, `self` is not below `n`, the concrete state
has no block with the root of the parent, or the attestations of the proposal are more than a block
can carry. A call that is rejected writes neither the concrete state nor the block. Else the current
slot moves to `s` (`.LadvanceSlot`), and nothing else of the concrete state is written.

The calling convention is System V AMD64 with seven integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the proposer `self` in `rcx`, the root
of the parent in `r8`, the digest the caller computed, which becomes the root of the block, in `r9`,
and at `8(%rsp)` the pointer to `argQwords` quadwords for the block, in memory that does not overlap
the concrete state. The block has the layout of a block argument; the quadwords after its
attestations are written with zeros.

After the checks (`slotCheck`) the call takes stack for a block table at `rsi`, fills it, and finds
the parent (`.LblockIndex`): `rbp` points to it and `r10` is its chain, the set of the parent and
its ancestors. One loop goes over the attestations of the concrete state (`.LmkBlockAtt`; `rsi` is
now the index, `rdx` points to the attestation). One is valid when it names the entry of the chain
state of the parent (`h` and `Th`), or is of a lower height and has the pending pair of that chain
state as its finality pair, at a height below its own (`.LmkBlockPending`). A valid one that the
chain did not carry (`.LattCarried`) is taken: its bit is set in `r15`. Then the block is written,
with the taken attestations in the order of the concrete state (`.LmkBlockItem`; `rdx` is the bit of
the attestation at `r8`, `r9` points to the item to write). -/
def mkBlockProg (Δ k n : Nat) : Program :=
  mkBlockCode Δ k n ++ attCarried ++ acSubroutines ++ quadwordCopy

end GoldilocksAsm
