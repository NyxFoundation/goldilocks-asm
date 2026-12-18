module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Program

/-! # The subroutines the calls of the AC share

The procedures of the calls of the AC start with the same checks on the time and the slot of the
call, and they read the tree of the frame the same way: which block is an ancestor of which, which
blocks are in the tree of the frame, which are viable heads, and how deep a block is. This file
holds that assembly once, as values of kraken's `Program` type: the checks as instructions a
procedure starts with (`slotCheck`), and the reading of the tree as subroutines, which a procedure
of a call puts after its own instructions and calls (`acSubroutines`). The calls that count votes do
it on a view table (`Common/Layout.lean`): the subroutines here fill one from the pool of the slot
before and from the declared head votes of the blocks, and count the voters, the equivocators, and
the supporters and the opponents of a block in it. The locks of a call are in a lock table
(`Common/Layout.lean`), which can hold more locks than a concrete state: a call copies the locks of
the concrete state there (`lockLoad`), works on them there, and writes them back at its end
(`lockStore`). The unlocking (`unlock`) moves the locks of the lock table back against a view table,
the walk to a head (`head`) goes by the counts of a view table, through a set of blocks such as the
viable tree of the vote domain (`voteDomain`), and the optimistic confirmation (`optimistic`) adds a
fast lock to the lock table. The voting transition (`tryVote`) puts these together, and admits the
vote of the node to the pool of its slot as a received vote is admitted (`admitVote`). The
confirmation update (`confirmation`) counts the votes of the slot before, and adds up to two locks.

The subroutines here have their own convention. The pointer to the concrete state is in `rdi` and
the pointer to a block table (`Common/Layout.lean`) in `rsi`; a block is named by its index in the
concrete state, and `blockCapacity` stands for no block. They keep `rdi`, `rsi`, `rsp` and the
callee-saved registers of System V, and each says which other registers it writes. They are reached
by `call`, so the caller needs eight bytes of stack below `rsp` for each call that is open at a
time, and each says what else it keeps there. -/

@[expose] public section

namespace GoldilocksAsm

/-- The checks on the time `t` (in `rsi`) and the slot `s` (in `rdx`) of a call, for the parameters
`Δ` and `k` of the AC and a concrete state in `rdi`: the instructions go on after the last one when
`4Δ·s ≤ t < 4Δ·(s + 1)`, `m ≤ s` and `4Δ·(s + k + 2)` is below the upper bound on times, and jump to
the label `reject` otherwise. They write nothing to memory. After them `s` is in `r8` and in `rdx`,
and `rax` and `rcx` are written.

A slot that is not below `2 ^ 62` is rejected: `4Δ·(s + k + 2)` then reaches the upper bound on
times, or `Δ` is 0 and no time is of the slot. The product `Δ·(s + k + 2)` is taken in 128 bits
(`mulx`); the call is rejected when the upper half is not 0 or the lower half is not below
`2 ^ 60`, that is, when `4Δ·(s + k + 2)` is not below the upper bound on times. After that
`4Δ·s` and `4Δ·(s + 1)` fit in a quadword, and the call is rejected when `t` is below the first or
not below the second, and when `s` is below `m`. A time `t` that passes is below the upper bound on
times. -/
def slotCheck (Δ k : Nat) (reject : String) : Program :=
  [ ins (.mov (.reg .r8) (.reg .rdx))                  -- movq %rdx, %r8     ; s
  , ins (.mov (.reg .rax) (.imm (.int64 4611686018427387904))) -- movq $2^62, %rax
  , ins (.cmp (.reg .r8) (.reg .rax))                  -- cmpq %rax, %r8     ; CF := (s < 2^62)
  , ins (.jcc .nc reject)                              -- jae reject
  , ins (.lea .rdx (at_ .r8 (.ofNat (k + 2))))         -- leaq k+2(%r8), %rdx ; s + k + 2
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .rax (.reg .rax))                  -- mulxq %rax, %rax, %rcx
                                                       --   rcx:rax := Δ·(s + k + 2)
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .nz reject)                              -- jne reject
  , ins (.mov (.reg .rcx) (.imm (.int64 1152921504606846976))) -- movq $2^60, %rcx
  , ins (.cmp (.reg .rax) (.reg .rcx))                 -- cmpq %rcx, %rax
                                                       --   CF := (Δ·(s + k + 2) < 2^60)
  , ins (.jcc .nc reject)                              -- jae reject
  , ins (.mov (.reg .rdx) (.reg .r8))                  -- movq %r8, %rdx     ; s
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .rax (.reg .rax))                  -- mulxq %rax, %rax, %rcx ; rax := Δ·s
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax    ; 4Δ·s
  , ins (.cmp (.reg .rsi) (.reg .rax))                 -- cmpq %rax, %rsi    ; CF := (t < 4Δ·s)
  , ins (.jcc .c reject)                               -- jb reject
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rcx
  , ins (.add (.reg .rcx) (.reg .rcx))                 -- addq %rcx, %rcx
  , ins (.add (.reg .rcx) (.reg .rcx))                 -- addq %rcx, %rcx    ; 4Δ
  , ins (.add (.reg .rax) (.reg .rcx))                 -- addq %rcx, %rax    ; 4Δ·(s + 1)
  , ins (.cmp (.reg .rsi) (.reg .rax))                 -- cmpq %rax, %rsi
                                                       --   CF := (t < 4Δ·(s + 1))
  , ins (.jcc .nc reject)                              -- jae reject
  , ins (.cmp (.reg .r8) (.mem (at_ .rdi 6309432)))    -- cmpq 6309432(%rdi), %r8 ; CF := (s < m)
  , ins (.jcc .c reject) ]                             -- jb reject

/-- The `call` of the subroutine at the label `l`. -/
abbrev callTo (l : String) : Directive :=
  ins (.call (.rel (.sub (.label l) .after_current_instruction)))

/-- The jump to the label `l`. -/
abbrev jumpTo (l : String) : Directive :=
  ins (.jmp (.rel (.sub (.label l) .after_current_instruction)))

/-- The quadword `(%base,%index,8)`: the entry `index` of a block table at `base`. -/
abbrev entry_ (base index : Reg64) : AddrExpr :=
  ⟨some (.reg base), some ⟨index, .W64⟩, .int64 0⟩

/-- **The index of the block with a root** (`.LblockIndex`): for the root in `rdx`, `rax` gets the
index of the newest block of the concrete state with that root, or `blockCapacity` when the concrete
state has no such block. It writes `rcx` and `r8`, and nothing to memory.

One loop goes over the blocks from the oldest to the newest (`.LblockIndexBlock`; `r8` is the
index, `rcx` points to the block) and keeps the index of each block with the root. -/
def blockIndex : Program :=
  [ .label ".LblockIndex"
  , ins (.mov (.reg .rax) (.imm (.int64 16)))          -- movq $16, %rax     ; no block yet
  , ins (.xor (.reg .r8) (.reg .r8))                   -- xorq %r8, %r8      ; the index 0
  , ins (.lea .rcx (at_ .rdi 816))                     -- leaq 816(%rdi), %rcx ; the first block
  , .label ".LblockIndexBlock"
  , ins (.cmp (.reg .r8) (.mem (at_ .rdi 776)))        -- cmpq 776(%rdi), %r8
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LblockIndexDone")                  -- jae .LblockIndexDone
  , ins (.cmp (.mem (at_ .rcx 0)) (.reg .rdx))         -- cmpq %rdx, (%rcx)  ; ZF := the root
  , ins (.jcc .nz ".LblockIndexNext")                  -- jne .LblockIndexNext
  , ins (.mov (.reg .rax) (.reg .r8))                  -- movq %r8, %rax     ; this block
  , .label ".LblockIndexNext"
  , ins (.inc (.reg .r8))                              -- incq %r8
  , ins (.add (.reg .rcx) (.imm (.int64 393336)))      -- addq $393336, %rcx ; the next block
  , jumpTo ".LblockIndexBlock"                         -- jmp .LblockIndexBlock
  , .label ".LblockIndexDone"
  , ins .ret ]                                         -- ret

/-- **The block table of a concrete state** (`.LblockTable`): it fills the block table at `rsi` from
the concrete state at `rdi`. It writes `rax`, `rcx`, `rdx` and `r8` to `r11`, and no memory but the
block table.

First all the quadwords of the table are set to 0 (`.LblockTableZero`).

The ancestors. One loop goes over the blocks from the oldest to the newest (`.LblockTableBlock`;
`rax` is the index, `rdx` points to the block). The set of a block starts as the block alone, in
`r8`. For a block with a parent, a loop looks for the root of the parent, in `r9`, among the older
blocks, the newest first (`.LblockTableParent`; `r10` is the index, `r11` points to the block);
when it finds it, the set of that block, which the table already has, is added. The set goes to
the entry of the block (`.LblockTableStore`).

The masks. The bit of the block with the root `F` goes to `r9`, and the set of that block starts
the ancestor candidates; the bit of the block with the root `J` goes to `r11`. For a root no block
has, the bit is that of `blockCapacity`, which is in no set, and the set is empty. A second loop
goes over the blocks (`.LblockTableHead`; `rax` is the index, `rdx` points to the block, `r8` is
its set and `r10` its bit). A block whose set has `F` is a block of the tree of the frame. It is a
viable head when its height `h` is at least `hmax`, or is one below `hmax` and either `hj` is
below `h` or its set has `J` (`.LblockTableKeep`); the set of a viable head is added to the viable
tree. At the end (`.LblockTableDone`) the viable tree is cut down to the blocks of the tree of the
frame, and added to the ancestor candidates. -/
def blockTable : Program :=
  [ .label ".LblockTable"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the entry 0
  , .label ".LblockTableZero"
  , ins (.mov (.mem (entry_ .rsi .rcx)) (.reg .rax))   -- movq %rax, (%rsi,%rcx,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 21)))          -- cmpq $21, %rcx     ; CF := one is left
  , ins (.jcc .c ".LblockTableZero")                   -- jb .LblockTableZero
  , ins (.lea .rdx (at_ .rdi 816))                     -- leaq 816(%rdi), %rdx ; the first block
  , .label ".LblockTableBlock"
  , ins (.cmp (.reg .rax) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %rax
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LblockTableMasks")                 -- jae .LblockTableMasks
  , ins (.mov (.reg .r8) (.imm (.int64 1)))            -- movq $1, %r8
  , ins (.shlx .r8 (.reg .r8) .rax)                    -- shlxq %rax, %r8, %r8 ; the block itself
  , ins (.cmp (.mem (at_ .rdx 8)) (.imm (.int64 0)))   -- cmpq $0, 8(%rdx)   ; ZF := no parent
  , ins (.jcc .z ".LblockTableStore")                  -- je .LblockTableStore
  , ins (.mov (.reg .r9) (.mem (at_ .rdx 16)))         -- movq 16(%rdx), %r9 ; the parent
  , ins (.mov (.reg .r10) (.reg .rax))                 -- movq %rax, %r10    ; the older blocks
  , ins (.mov (.reg .r11) (.reg .rdx))                 -- movq %rdx, %r11
  , .label ".LblockTableParent"
  , ins (.test (.reg .r10) (.reg .r10))                -- testq %r10, %r10
  , ins (.jcc .z ".LblockTableStore")                  -- je .LblockTableStore ; none is left
  , ins (.dec (.reg .r10))                             -- decq %r10
  , ins (.sub (.reg .r11) (.imm (.int64 393336)))      -- subq $393336, %r11 ; the block before
  , ins (.cmp (.mem (at_ .r11 0)) (.reg .r9))          -- cmpq %r9, (%r11)   ; ZF := the parent
  , ins (.jcc .nz ".LblockTableParent")                -- jne .LblockTableParent
  , ins (.or (.reg .r8) (.mem (entry_ .rsi .r10)))     -- orq (%rsi,%r10,8), %r8
                                                       --   and the ancestors of the parent
  , .label ".LblockTableStore"
  , ins (.mov (.mem (entry_ .rsi .rax)) (.reg .r8))    -- movq %r8, (%rsi,%rax,8)
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , jumpTo ".LblockTableBlock"                         -- jmp .LblockTableBlock
  , .label ".LblockTableMasks"
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 784)))       -- movq 784(%rdi), %rdx ; the root of F
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .r9) (.imm (.int64 1)))            -- movq $1, %r9
  , ins (.shlx .r9 (.reg .r9) .rax)                    -- shlxq %rax, %r9, %r9 ; the bit of F
  , ins (.mov (.reg .r10) (.mem (entry_ .rsi .rax)))   -- movq (%rsi,%rax,8), %r10
  , ins (.mov (.mem (at_ .rsi 160)) (.reg .r10))       -- movq %r10, 160(%rsi)
                                                       --   the ancestors of F are candidates
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 792)))       -- movq 792(%rdi), %rdx ; the root of J
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .r11) (.imm (.int64 1)))           -- movq $1, %r11
  , ins (.shlx .r11 (.reg .r11) .rax)                  -- shlxq %rax, %r11, %r11 ; the bit of J
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; the index 0
  , ins (.lea .rdx (at_ .rdi 816))                     -- leaq 816(%rdi), %rdx ; the first block
  , .label ".LblockTableHead"
  , ins (.cmp (.reg .rax) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %rax
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LblockTableDone")                  -- jae .LblockTableDone
  , ins (.mov (.reg .r8) (.mem (entry_ .rsi .rax)))    -- movq (%rsi,%rax,8), %r8
                                                       --   the ancestors of the block
  , ins (.test (.reg .r8) (.reg .r9))                  -- testq %r9, %r8     ; ZF := F is not one
  , ins (.jcc .z ".LblockTableSkip")                   -- je .LblockTableSkip
  , ins (.mov (.reg .r10) (.imm (.int64 1)))           -- movq $1, %r10
  , ins (.shlx .r10 (.reg .r10) .rax)                  -- shlxq %rax, %r10, %r10 ; its bit
  , ins (.or (.mem (at_ .rsi 136)) (.reg .r10))        -- orq %r10, 136(%rsi)
                                                       --   a block of the tree of the frame
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rcx ; h of the block
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 808)))       -- cmpq 808(%rdi), %rcx ; CF := (h < hmax)
  , ins (.jcc .nc ".LblockTableKeep")                  -- jae .LblockTableKeep ; at hmax: viable
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 808)))       -- cmpq 808(%rdi), %rcx
                                                       --   ZF := (h + 1 = hmax)
  , ins (.jcc .nz ".LblockTableSkip")                  -- jne .LblockTableSkip
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rcx ; h of the block
  , ins (.cmp (.mem (at_ .rdi 800)) (.reg .rcx))       -- cmpq %rcx, 800(%rdi)
                                                       --   CF := (hj + 1 < hmax)
  , ins (.jcc .c ".LblockTableKeep")                   -- jb .LblockTableKeep
  , ins (.test (.reg .r8) (.reg .r11))                 -- testq %r11, %r8    ; ZF := J is not one
  , ins (.jcc .z ".LblockTableSkip")                   -- je .LblockTableSkip
  , .label ".LblockTableKeep"
  , ins (.or (.mem (at_ .rsi 144)) (.reg .r10))        -- orq %r10, 144(%rsi) ; a viable head
  , ins (.or (.mem (at_ .rsi 152)) (.reg .r8))         -- orq %r8, 152(%rsi) ; and its ancestors
  , .label ".LblockTableSkip"
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , jumpTo ".LblockTableHead"                          -- jmp .LblockTableHead
  , .label ".LblockTableDone"
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 136)))       -- movq 136(%rsi), %rax
  , ins (.and (.mem (at_ .rsi 152)) (.reg .rax))       -- andq %rax, 152(%rsi)
                                                       --   the viable tree is in the tree
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 152)))       -- movq 152(%rsi), %rax
  , ins (.or (.mem (at_ .rsi 160)) (.reg .rax))        -- orq %rax, 160(%rsi)
                                                       --   its blocks are candidates
  , ins .ret ]                                         -- ret

/-- **The deepest block of a set** (`.Ldeepest`): for the set of blocks in `rdx` and the filled
block table at `rsi`, `rax` gets the index of the deepest block of the set, the one with the smaller
root for two of the same depth, or `blockCapacity` when the set is empty. The depth of a block is
the number of its ancestors that are in the tree of the frame. The set holds blocks of the concrete
state alone. It writes `rcx` and `r8` to `r11`, and nothing to memory.

One loop goes over the blocks from the oldest on (`.LdeepestBlock`; `rcx` is the index, `r8`
points to the block) and ends at the first block whose bit is above the set. For a block of the
set, its depth goes to `r11` (`popcnt`). It becomes the block to return (`.LdeepestTake`; its
depth in `r9`, its root in `r10`) when it is the first one, is deeper, or is as deep and has the
smaller root. -/
def deepest : Program :=
  [ .label ".Ldeepest"
  , ins (.mov (.reg .rax) (.imm (.int64 16)))          -- movq $16, %rax     ; no block yet
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the index 0
  , ins (.lea .r8 (at_ .rdi 816))                      -- leaq 816(%rdi), %r8 ; the first block
  , .label ".LdeepestBlock"
  , ins (.mov (.reg .r11) (.imm (.int64 1)))           -- movq $1, %r11
  , ins (.shlx .r11 (.reg .r11) .rcx)                  -- shlxq %rcx, %r11, %r11 ; its bit
  , ins (.cmp (.reg .rdx) (.reg .r11))                 -- cmpq %r11, %rdx
                                                       --   CF := no block of the set is left
  , ins (.jcc .c ".LdeepestDone")                      -- jb .LdeepestDone
  , ins (.test (.reg .rdx) (.reg .r11))                -- testq %r11, %rdx   ; ZF := not in the set
  , ins (.jcc .z ".LdeepestNext")                      -- je .LdeepestNext
  , ins (.mov (.reg .r11) (.mem (entry_ .rsi .rcx)))   -- movq (%rsi,%rcx,8), %r11
  , ins (.and (.reg .r11) (.mem (at_ .rsi 136)))       -- andq 136(%rsi), %r11
                                                       --   its ancestors in the tree of the frame
  , ins (.popcnt .r11 (.reg .r11))                     -- popcntq %r11, %r11 ; its depth
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := the first one
  , ins (.jcc .z ".LdeepestTake")                      -- je .LdeepestTake
  , ins (.cmp (.reg .r11) (.reg .r9))                  -- cmpq %r9, %r11     ; the two depths
  , ins (.jcc .c ".LdeepestNext")                      -- jb .LdeepestNext   ; less deep
  , ins (.jcc .nz ".LdeepestTake")                     -- jne .LdeepestTake  ; deeper
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   CF := its root is the smaller one
  , ins (.jcc .nc ".LdeepestNext")                     -- jae .LdeepestNext
  , .label ".LdeepestTake"
  , ins (.mov (.reg .rax) (.reg .rcx))                 -- movq %rcx, %rax    ; this block
  , ins (.mov (.reg .r9) (.reg .r11))                  -- movq %r11, %r9     ; its depth
  , ins (.mov (.reg .r10) (.mem (at_ .r8 0)))          -- movq (%r8), %r10   ; its root
  , .label ".LdeepestNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .r8) (.imm (.int64 393336)))       -- addq $393336, %r8  ; the next block
  , jumpTo ".LdeepestBlock"                            -- jmp .LdeepestBlock
  , .label ".LdeepestDone"
  , ins .ret ]                                         -- ret

/-- **The viable ancestor of a block** (`.LviableAncestor`): for the index of a block in `rdx`
and the filled block table at `rsi`, `rax` gets the index of the newest of its ancestors that is
an ancestor candidate, or `blockCapacity` when there is none, as for `blockCapacity` in `rdx`. It
writes `rcx`, `r8` and `r11`, and nothing to memory.

The ancestor candidates among the ancestors of the block go to `r8`. One loop goes over the
indices from 0 on (`.LviableAncestorBlock`; `rcx` is the index), keeps each index whose bit is in
`r8`, and ends at the first index whose bit is above `r8`. The ancestors of a block are on one
chain, so the newest of them is the deepest. -/
def viableAncestor : Program :=
  [ .label ".LviableAncestor"
  , ins (.mov (.reg .r8) (.mem (entry_ .rsi .rdx)))    -- movq (%rsi,%rdx,8), %r8
                                                       --   the ancestors of the block
  , ins (.and (.reg .r8) (.mem (at_ .rsi 160)))        -- andq 160(%rsi), %r8 ; the candidates
  , ins (.mov (.reg .rax) (.imm (.int64 16)))          -- movq $16, %rax     ; no block yet
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the index 0
  , .label ".LviableAncestorBlock"
  , ins (.mov (.reg .r11) (.imm (.int64 1)))           -- movq $1, %r11
  , ins (.shlx .r11 (.reg .r11) .rcx)                  -- shlxq %rcx, %r11, %r11 ; its bit
  , ins (.cmp (.reg .r8) (.reg .r11))                  -- cmpq %r11, %r8
                                                       --   CF := no candidate is left
  , ins (.jcc .c ".LviableAncestorDone")               -- jb .LviableAncestorDone
  , ins (.test (.reg .r8) (.reg .r11))                 -- testq %r11, %r8    ; ZF := not a candidate
  , ins (.jcc .z ".LviableAncestorNext")               -- je .LviableAncestorNext
  , ins (.mov (.reg .rax) (.reg .rcx))                 -- movq %rcx, %rax    ; a newer one
  , .label ".LviableAncestorNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , jumpTo ".LviableAncestorBlock"                     -- jmp .LviableAncestorBlock
  , .label ".LviableAncestorDone"
  , ins .ret ]                                         -- ret

/-- The quadword `disp(%base,%index,8)`. -/
abbrev at2_ (base index : Reg64) (disp : Int64) : AddrExpr :=
  ⟨some (.reg base), some ⟨index, .W64⟩, .int64 disp⟩

/-- **The move of the current slot** (`.LadvanceSlot`): for a concrete state in `rdi` and the slot
`s` of a call in `rdx`, with `m ≤ s`, the part of `𝒜` of the concrete state gets `m` moved to `s`.
Nothing is written when `s` is `m`. Else `m` becomes `s`; the pool of the slot `m − 1` gets the
quadwords of the pool of the slot `m` when `s` is `m + 1`, and no votes when `s` is later; the pool
of the slot `m` gets no votes; and each slot of `saved` gets the two quadwords of the slot `s − m`
places after it, or zeros when there is none. It writes `rax`, `rcx` and `r8` to `r10`, and no
memory but the part of `𝒜`; it keeps `rdx`.

`rax` is `s − m`. The copy of the pool is one loop over its 49 quadwords (`.LadvanceSlotCopy`;
`rcx` is the quadword). The loop over `saved` goes from the oldest slot on (`.LadvanceSlotSaved`;
`rcx` is the place, `r8` twice the place to read or to write, `r9` and `r10` the two quadwords), so
a place is read before it is written. -/
def advanceSlotSubroutine : Program :=
  [ .label ".LadvanceSlot"
  , ins (.mov (.reg .rax) (.reg .rdx))                 -- movq %rdx, %rax
  , ins (.sub (.reg .rax) (.mem (at_ .rdi 6309432)))   -- subq 6309432(%rdi), %rax ; s − m
  , ins (.jcc .z ".LadvanceSlotDone")                  -- je .LadvanceSlotDone
  , ins (.mov (.mem (at_ .rdi 6309432)) (.reg .rdx))   -- movq %rdx, 6309432(%rdi) ; m := s
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx
  , ins (.cmp (.reg .rax) (.imm (.int64 1)))           -- cmpq $1, %rax      ; ZF := the next slot
  , ins (.jcc .nz ".LadvanceSlotDrop")                 -- jne .LadvanceSlotDrop
  , .label ".LadvanceSlotCopy"
  , ins (.mov (.reg .r8) (.mem (at2_ .rdi .rcx 6309832))) -- movq 6309832(%rdi,%rcx,8), %r8
  , ins (.mov (.mem (at2_ .rdi .rcx 6309440)) (.reg .r8)) -- movq %r8, 6309440(%rdi,%rcx,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 49)))          -- cmpq $49, %rcx     ; CF := one is left
  , ins (.jcc .c ".LadvanceSlotCopy")                  -- jb .LadvanceSlotCopy
  , jumpTo ".LadvanceSlotPool"                         -- jmp .LadvanceSlotPool
  , .label ".LadvanceSlotDrop"
  , ins (.mov (.mem (at_ .rdi 6309440)) (.reg .rcx))   -- movq %rcx, 6309440(%rdi)
                                                       --   no vote of the slot m − 1
  , .label ".LadvanceSlotPool"
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the place 0
  , ins (.mov (.mem (at_ .rdi 6309832)) (.reg .rcx))   -- movq %rcx, 6309832(%rdi)
                                                       --   no vote of the slot m
  , .label ".LadvanceSlotSaved"
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; none
  , ins (.xor (.reg .r10) (.reg .r10))                 -- xorq %r10, %r10
  , ins (.mov (.reg .r8) (.reg .rcx))                  -- movq %rcx, %r8
  , ins (.add (.reg .r8) (.reg .rax))                  -- addq %rax, %r8     ; the place to read
  , ins (.jcc .c ".LadvanceSlotNone")                  -- jb .LadvanceSlotNone
  , ins (.cmp (.reg .r8) (.imm (.int64 8)))            -- cmpq $8, %r8       ; CF := saved has it
  , ins (.jcc .nc ".LadvanceSlotNone")                 -- jae .LadvanceSlotNone
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8
  , ins (.mov (.reg .r9) (.mem (at2_ .rdi .r8 6310224)))  -- movq 6310224(%rdi,%r8,8), %r9
  , ins (.mov (.reg .r10) (.mem (at2_ .rdi .r8 6310232))) -- movq 6310232(%rdi,%r8,8), %r10
  , .label ".LadvanceSlotNone"
  , ins (.mov (.reg .r8) (.reg .rcx))                  -- movq %rcx, %r8
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8      ; the place to write
  , ins (.mov (.mem (at2_ .rdi .r8 6310224)) (.reg .r9))  -- movq %r9, 6310224(%rdi,%r8,8)
  , ins (.mov (.mem (at2_ .rdi .r8 6310232)) (.reg .r10)) -- movq %r10, 6310232(%rdi,%r8,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 8)))           -- cmpq $8, %rcx      ; CF := one is left
  , ins (.jcc .c ".LadvanceSlotSaved")                 -- jb .LadvanceSlotSaved
  , .label ".LadvanceSlotDone"
  , ins .ret ]                                         -- ret

/-- **The blocks of the live locks** (`.LlockSet`): for a concrete state in `rdi`, the filled block
table at `rsi`, with the lock table of the call, the slot `s` of a call in `rdx` and a choice in
`rcx`, `rax` gets the set of the blocks the live locks at the slot `s` are on: for each lock of the
lock table that has not expired (`s ≤ expiry`) and whose block is in the tree of the frame, the
viable ancestor of its block, when there is one. When `rcx` is not 0, only the fast locks of the
slot `s − 2` or later count. It writes `rcx`, `rdx` and `r8` to `r11`, and no memory but the stack:
sixteen bytes below the return address, where it keeps `rbx` and `r12` (`s` and the choice go
there), and below them the return address of `.LblockIndex` or of `.LviableAncestor`.

One loop goes over the locks (`.LlockSetLock`; `r9` is the index of the lock, `r11` four times
that, `r10` the set). The index of the block of a lock comes from `.LblockIndex`, and its viable
ancestor from `.LviableAncestor`; for a lock whose block has no viable ancestor the bit of
`blockCapacity` is set, and it is dropped at the end (`.LlockSetDone`). -/
def lockSet : Program :=
  [ .label ".LlockSet"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; the choice
  , ins (.xor (.reg .r10) (.reg .r10))                 -- xorq %r10, %r10    ; the empty set
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; the lock 0
  , .label ".LlockSetLock"
  , ins (.cmp (.reg .r9) (.mem (at_ .rsi 8880)))       -- cmpq 8880(%rsi), %r9
                                                       --   CF := a lock is left
  , ins (.jcc .nc ".LlockSetDone")                     -- jae .LlockSetDone
  , ins (.mov (.reg .r11) (.reg .r9))                  -- movq %r9, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11    ; four quadwords each
  , ins (.cmp (.mem (at2_ .rsi .r11 8912)) (.reg .rbx)) -- cmpq %rbx, 8912(%rsi,%r11,8)
                                                       --   CF := (expiry < s)
  , ins (.jcc .c ".LlockSetNext")                      -- jb .LlockSetNext
  , ins (.test (.reg .r12) (.reg .r12))                -- testq %r12, %r12   ; ZF := every lock
  , ins (.jcc .z ".LlockSetTake")                      -- je .LlockSetTake
  , ins (.cmp (.mem (at2_ .rsi .r11 8904)) (.imm (.int64 0))) -- cmpq $0, 8904(%rsi,%r11,8)
                                                       --   ZF := not fast
  , ins (.jcc .z ".LlockSetNext")                      -- je .LlockSetNext
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .r11 8896))) -- movq 8896(%rsi,%r11,8), %rax
  , ins (.add (.reg .rax) (.imm (.int64 2)))           -- addq $2, %rax      ; its slot + 2
  , ins (.jcc .c ".LlockSetTake")                      -- jb .LlockSetTake   ; above every slot
  , ins (.cmp (.reg .rax) (.reg .rbx))                 -- cmpq %rbx, %rax    ; CF := (slot + 2 < s)
  , ins (.jcc .c ".LlockSetNext")                      -- jb .LlockSetNext
  , .label ".LlockSetTake"
  , ins (.mov (.reg .rdx) (.mem (at2_ .rsi .r11 8888))) -- movq 8888(%rsi,%r11,8), %rdx
                                                       --   the root of its block
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .rax)                  -- shlxq %rax, %rcx, %rcx ; its bit
  , ins (.test (.reg .rcx) (.mem (at_ .rsi 136)))      -- testq 136(%rsi), %rcx
                                                       --   ZF := not in the tree of the frame
  , ins (.jcc .z ".LlockSetNext")                      -- je .LlockSetNext
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , callTo ".LviableAncestor"                          -- call .LviableAncestor
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .rax)                  -- shlxq %rax, %rcx, %rcx
  , ins (.or (.reg .r10) (.reg .rcx))                  -- orq %rcx, %r10     ; the block it is on
  , .label ".LlockSetNext"
  , ins (.inc (.reg .r9))                              -- incq %r9
  , jumpTo ".LlockSetLock"                             -- jmp .LlockSetLock
  , .label ".LlockSetDone"
  , ins (.mov (.reg .rax) (.imm (.int64 65535)))       -- movq $65535, %rax
  , ins (.and (.reg .rax) (.reg .r10))                 -- andq %r10, %rax    ; blocks alone
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret ]                                         -- ret

/-- **The anchor** (`.Lanchor`): for a concrete state in `rdi`, the filled block table at `rsi`,
with the lock table of the call, and the slot `s` of a call in `rdx`, `rax` gets the index of the
block of the highest live lock at the slot `s`, the deepest block of `.LlockSet`, or the index of
the block with the root `F` when no lock is live. It writes `rcx`, `rdx` and `r8` to `r11`, and no
memory but the stack `.LlockSet` uses, below one more return address. -/
def anchor : Program :=
  [ .label ".Lanchor"
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; every lock
  , callTo ".LlockSet"                                 -- call .LlockSet
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , callTo ".Ldeepest"                                 -- call .Ldeepest
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := no live lock
  , ins (.jcc .nz ".LanchorDone")                      -- jne .LanchorDone
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 784)))       -- movq 784(%rdi), %rdx ; the root of F
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , .label ".LanchorDone"
  , ins .ret ]                                         -- ret

/-- **The locks of a concrete state, to a lock table** (`.LlockLoad`): for a concrete state in `rdi`
with at most `lockCapacity` locks and a block table at `rsi`, the lock table after its view table
gets the locks of the concrete state, in their order, each with 1 for a fast one and 0 for one that
is not. It writes `rax`, `rcx` and `r8`, and no memory but the lock table.

One loop goes over the locks (`.LlockLoadLock`; `rcx` is four times the index of the lock, and
`rax` four times their number). -/
def lockLoad : Program :=
  [ .label ".LlockLoad"
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 6310352)))   -- movq 6310352(%rdi), %rax
  , ins (.mov (.mem (at_ .rsi 8880)) (.reg .rax))      -- movq %rax, 8880(%rsi)
                                                       --   the number of locks
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax    ; four quadwords each
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the lock 0
  , .label ".LlockLoadLock"
  , ins (.cmp (.reg .rcx) (.reg .rax))                 -- cmpq %rax, %rcx    ; CF := a lock is left
  , ins (.jcc .nc ".LlockLoadDone")                    -- jae .LlockLoadDone
  , ins (.mov (.reg .r8) (.mem (at2_ .rdi .rcx 6310360))) -- movq 6310360(%rdi,%rcx,8), %r8
  , ins (.mov (.mem (at2_ .rsi .rcx 8888)) (.reg .r8)) -- movq %r8, 8888(%rsi,%rcx,8) ; its block
  , ins (.mov (.reg .r8) (.mem (at2_ .rdi .rcx 6310368))) -- movq 6310368(%rdi,%rcx,8), %r8
  , ins (.mov (.mem (at2_ .rsi .rcx 8896)) (.reg .r8)) -- movq %r8, 8896(%rsi,%rcx,8) ; its slot
  , ins (.xor (.reg .r8) (.reg .r8))                   -- xorq %r8, %r8
  , ins (.cmp (.mem (at2_ .rdi .rcx 6310376)) (.imm (.int64 0))) -- cmpq $0, 6310376(%rdi,%rcx,8)
                                                       --   ZF := not fast
  , ins (.jcc .z ".LlockLoadFast")                     -- je .LlockLoadFast
  , ins (.mov (.reg .r8) (.imm (.int64 1)))            -- movq $1, %r8
  , .label ".LlockLoadFast"
  , ins (.mov (.mem (at2_ .rsi .rcx 8904)) (.reg .r8)) -- movq %r8, 8904(%rsi,%rcx,8)
                                                       --   whether it is fast
  , ins (.mov (.reg .r8) (.mem (at2_ .rdi .rcx 6310384))) -- movq 6310384(%rdi,%rcx,8), %r8
  , ins (.mov (.mem (at2_ .rsi .rcx 8912)) (.reg .r8)) -- movq %r8, 8912(%rsi,%rcx,8) ; its expiry
  , ins (.add (.reg .rcx) (.imm (.int64 4)))           -- addq $4, %rcx      ; the next lock
  , jumpTo ".LlockLoadLock"                            -- jmp .LlockLoadLock
  , .label ".LlockLoadDone"
  , ins .ret ]                                         -- ret

/-- **The locks of a lock table, to the concrete state** (`.LlockStore`): for a concrete state in
`rdi` and a block table at `rsi`, with the lock table of the call, each lock of the lock table stays
once, at the place of the last of the locks equal to it, and the others keep their order. Then `rax`
gets 1 and the locks of the concrete state become those of the lock table, with their number, when
they are at most `lockCapacity`; else `rax` gets 0 and the concrete state is not written. It writes
`rcx`, `rdx` and `r8` to `r10`, and no memory but the lock table and the locks of the concrete
state.

One loop goes over the locks (`.LlockStoreLock`; `rcx` is four times the index of the lock to read,
`rdx` four times that of the lock to write, which is not above it, `r9` four times the number of
locks and `r10` the number of locks that stay). For each, a loop goes over the locks after it
(`.LlockStoreLater`; `r8` is four times the index) and drops the lock at the first one equal to it.
A lock that stays is written (`.LlockStoreKeep`). At the end (`.LlockStoreCount`) a loop copies the
quadwords of the locks to the concrete state (`.LlockStoreQword`; `rcx` is the quadword). -/
def lockStore : Program :=
  [ .label ".LlockStore"
  , ins (.mov (.reg .r9) (.mem (at_ .rsi 8880)))       -- movq 8880(%rsi), %r9
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9      ; four quadwords each
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the lock 0 to read
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx    ; the lock 0 to write
  , ins (.xor (.reg .r10) (.reg .r10))                 -- xorq %r10, %r10    ; none stays yet
  , .label ".LlockStoreLock"
  , ins (.cmp (.reg .rcx) (.reg .r9))                  -- cmpq %r9, %rcx     ; CF := a lock is left
  , ins (.jcc .nc ".LlockStoreCount")                  -- jae .LlockStoreCount
  , ins (.lea .r8 (at_ .rcx 4))                        -- leaq 4(%rcx), %r8  ; the lock after it
  , .label ".LlockStoreLater"
  , ins (.cmp (.reg .r8) (.reg .r9))                   -- cmpq %r9, %r8      ; CF := one is left
  , ins (.jcc .nc ".LlockStoreKeep")                   -- jae .LlockStoreKeep
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8888))) -- movq 8888(%rsi,%rcx,8), %rax
  , ins (.cmp (.reg .rax) (.mem (at2_ .rsi .r8 8888))) -- cmpq 8888(%rsi,%r8,8), %rax
                                                       --   ZF := the same block
  , ins (.jcc .nz ".LlockStoreOther")                  -- jne .LlockStoreOther
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8896))) -- movq 8896(%rsi,%rcx,8), %rax
  , ins (.cmp (.reg .rax) (.mem (at2_ .rsi .r8 8896))) -- cmpq 8896(%rsi,%r8,8), %rax
                                                       --   ZF := the same slot
  , ins (.jcc .nz ".LlockStoreOther")                  -- jne .LlockStoreOther
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8904))) -- movq 8904(%rsi,%rcx,8), %rax
  , ins (.cmp (.reg .rax) (.mem (at2_ .rsi .r8 8904))) -- cmpq 8904(%rsi,%r8,8), %rax
                                                       --   ZF := both fast, or neither
  , ins (.jcc .nz ".LlockStoreOther")                  -- jne .LlockStoreOther
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8912))) -- movq 8912(%rsi,%rcx,8), %rax
  , ins (.cmp (.reg .rax) (.mem (at2_ .rsi .r8 8912))) -- cmpq 8912(%rsi,%r8,8), %rax
                                                       --   ZF := the same expiry
  , ins (.jcc .z ".LlockStoreNext")                    -- je .LlockStoreNext ; it is there again
  , .label ".LlockStoreOther"
  , ins (.add (.reg .r8) (.imm (.int64 4)))            -- addq $4, %r8
  , jumpTo ".LlockStoreLater"                          -- jmp .LlockStoreLater
  , .label ".LlockStoreKeep"
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8888))) -- movq 8888(%rsi,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .rsi .rdx 8888)) (.reg .rax)) -- movq %rax, 8888(%rsi,%rdx,8) ; its block
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8896))) -- movq 8896(%rsi,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .rsi .rdx 8896)) (.reg .rax)) -- movq %rax, 8896(%rsi,%rdx,8) ; its slot
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8904))) -- movq 8904(%rsi,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .rsi .rdx 8904)) (.reg .rax)) -- movq %rax, 8904(%rsi,%rdx,8)
                                                       --   whether it is fast
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8912))) -- movq 8912(%rsi,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .rsi .rdx 8912)) (.reg .rax)) -- movq %rax, 8912(%rsi,%rdx,8) ; its expiry
  , ins (.add (.reg .rdx) (.imm (.int64 4)))           -- addq $4, %rdx
  , ins (.inc (.reg .r10))                             -- incq %r10          ; one lock more
  , .label ".LlockStoreNext"
  , ins (.add (.reg .rcx) (.imm (.int64 4)))           -- addq $4, %rcx      ; the next lock
  , jumpTo ".LlockStoreLock"                           -- jmp .LlockStoreLock
  , .label ".LlockStoreCount"
  , ins (.mov (.mem (at_ .rsi 8880)) (.reg .r10))      -- movq %r10, 8880(%rsi)
                                                       --   the number of locks
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; too many so far
  , ins (.mov (.reg .rcx) (.imm (.int64 16)))          -- movq $16, %rcx
  , ins (.cmp (.reg .rcx) (.reg .r10))                 -- cmpq %r10, %rcx    ; CF := too many
  , ins (.jcc .c ".LlockStoreDone")                    -- jb .LlockStoreDone
  , ins (.mov (.mem (at_ .rdi 6310352)) (.reg .r10))   -- movq %r10, 6310352(%rdi)
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the quadword 0
  , .label ".LlockStoreQword"
  , ins (.cmp (.reg .rcx) (.reg .rdx))                 -- cmpq %rdx, %rcx    ; CF := one is left
  , ins (.jcc .nc ".LlockStoreFits")                   -- jae .LlockStoreFits
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8888))) -- movq 8888(%rsi,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .rdi .rcx 6310360)) (.reg .rax)) -- movq %rax, 6310360(%rdi,%rcx,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , jumpTo ".LlockStoreQword"                          -- jmp .LlockStoreQword
  , .label ".LlockStoreFits"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , .label ".LlockStoreDone"
  , ins .ret ]                                         -- ret

/-- **The blocks no lock vetoes** (`.Lunvetoed`): for a concrete state in `rdi`, the filled block
table at `rsi`, with the lock table of the call, and the slot `s` of a call in `rdx`, `rax` gets the
set of the blocks of the tree of the frame the highest live lock at the slot `s` does not veto:
those that are an ancestor of its block or have its block as an ancestor, or all of them when no
lock is live. It writes `rcx`, `rdx` and `r8` to `r11`, and no memory but the stack `.LlockSet`
uses, below one more return address.

The block of the highest live lock is the deepest block of `.LlockSet`. One loop goes over the
entries of the block table from that block on, as the blocks it is an ancestor of are not older
(`.LunvetoedBlock`; `rcx` is the index, `r9` the bit of that block, `r8` the set, which starts as
the ancestors of that block). -/
def unvetoed : Program :=
  [ .label ".Lunvetoed"
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; every lock
  , callTo ".LlockSet"                                 -- call .LlockSet
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , callTo ".Ldeepest"                                 -- call .Ldeepest
  , ins (.mov (.reg .rcx) (.reg .rax))                 -- movq %rax, %rcx
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 136)))       -- movq 136(%rsi), %rax
                                                       --   the tree of the frame
  , ins (.cmp (.reg .rcx) (.imm (.int64 16)))          -- cmpq $16, %rcx     ; ZF := no live lock
  , ins (.jcc .z ".LunvetoedDone")                     -- je .LunvetoedDone
  , ins (.mov (.reg .r8) (.mem (entry_ .rsi .rcx)))    -- movq (%rsi,%rcx,8), %r8 ; its ancestors
  , ins (.mov (.reg .r9) (.imm (.int64 1)))            -- movq $1, %r9
  , ins (.shlx .r9 (.reg .r9) .rcx)                    -- shlxq %rcx, %r9, %r9 ; its bit
  , .label ".LunvetoedBlock"
  , ins (.test (.reg .r9) (.mem (entry_ .rsi .rcx)))   -- testq (%rsi,%rcx,8), %r9
                                                       --   ZF := it is no ancestor of this one
  , ins (.jcc .z ".LunvetoedNext")                     -- je .LunvetoedNext
  , ins (.mov (.reg .r10) (.imm (.int64 1)))           -- movq $1, %r10
  , ins (.shlx .r10 (.reg .r10) .rcx)                  -- shlxq %rcx, %r10, %r10
  , ins (.or (.reg .r8) (.reg .r10))                   -- orq %r10, %r8      ; a block after it
  , .label ".LunvetoedNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 16)))          -- cmpq $16, %rcx     ; CF := one is left
  , ins (.jcc .c ".LunvetoedBlock")                    -- jb .LunvetoedBlock
  , ins (.and (.reg .rax) (.reg .r8))                  -- andq %r8, %rax
  , .label ".LunvetoedDone"
  , ins .ret ]                                         -- ret

/-- **A new lock** (`.LlockAdd`): for a concrete state in `rdi`, the filled block table at `rsi`,
with the lock table of the call, the index of a block of the tree of the frame in `rdx`, a slot in
`rcx`, 1 for a fast lock or 0 for one that is not in `r8`, and an expiry in `r9`, the lock table
gets a lock on the viable ancestor of the block with these, after the others. The lock table needs
room for it. A block of the tree of the frame has a viable ancestor, as `F` is an ancestor
candidate. It writes `rax`, `rcx`, `rdx`, `r8`, `r10` and `r11`, and no memory but the lock table
and the stack: eight bytes below the return address, and below them the return address of
`.LviableAncestor`. -/
def lockAdd : Program :=
  [ .label ".LlockAdd"
  , ins (.mov (.reg .r10) (.reg .rcx))                 -- movq %rcx, %r10    ; the slot
  , ins (.push (.reg .r8))                             -- pushq %r8          ; whether it is fast
  , callTo ".LviableAncestor"                          -- call .LviableAncestor
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the block
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rax ; its root
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 8880)))      -- movq 8880(%rsi), %rcx
  , ins (.mov (.reg .r8) (.reg .rcx))                  -- movq %rcx, %r8
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8      ; after the locks
  , ins (.mov (.mem (at2_ .rsi .r8 8888)) (.reg .rax)) -- movq %rax, 8888(%rsi,%r8,8) ; its block
  , ins (.mov (.mem (at2_ .rsi .r8 8896)) (.reg .r10)) -- movq %r10, 8896(%rsi,%r8,8) ; its slot
  , ins (.pop (.reg .rax))                             -- popq %rax
  , ins (.mov (.mem (at2_ .rsi .r8 8904)) (.reg .rax)) -- movq %rax, 8904(%rsi,%r8,8)
                                                       --   whether it is fast
  , ins (.mov (.mem (at2_ .rsi .r8 8912)) (.reg .r9))  -- movq %r9, 8912(%rsi,%r8,8) ; its expiry
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.mov (.mem (at_ .rsi 8880)) (.reg .rcx))      -- movq %rcx, 8880(%rsi) ; one lock more
  , ins .ret ]                                         -- ret

/-- **The move of `latest_confirmed`** (`.LupdateLatest`): for a concrete state in `rdi`, the filled
block table at `rsi` and the index of a block of the tree of the frame in `rdx`, `latest_confirmed`
of the concrete state becomes the root of the block, unless it is the root of a block that has the
block as an ancestor. The tree of the frame is the blocks `F` is an ancestor of, so such a block is
in it too, and `latest_confirmed` needs no test of its own. It writes `rax`, `rcx`, `rdx`, `r8` and
`r9`, and no memory but `latest_confirmed`. -/
def updateLatest : Program :=
  [ .label ".LupdateLatest"
  , ins (.mov (.reg .r9) (.reg .rdx))                  -- movq %rdx, %r9     ; the block
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 6310872)))   -- movq 6310872(%rdi), %rdx
                                                       --   latest_confirmed
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .r9)                   -- shlxq %r9, %rcx, %rcx
  , ins (.test (.reg .rcx) (.mem (entry_ .rsi .rax)))  -- testq (%rsi,%rax,8), %rcx
                                                       --   ZF := the block is no ancestor of it
  , ins (.jcc .nz ".LupdateLatestDone")                -- jne .LupdateLatestDone
  , ins (.mov (.reg .rdx) (.reg .r9))                  -- movq %r9, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the block
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rax ; its root
  , ins (.mov (.mem (at_ .rdi 6310872)) (.reg .rax))   -- movq %rax, 6310872(%rdi)
  , .label ".LupdateLatestDone"
  , ins .ret ]                                         -- ret

/-- The quadword `disp(%rsi)` of the view table after the block table at `rsi`, and the items of
its votes: the number of votes is at 168, and the first vote at 176. -/
abbrev viewCount : AddrExpr := at_ .rsi 168

/-- **A vote for a view table** (`.LviewAdd`): for the block table at `rsi`, with the view table
after it, the `val` of a vote in `rdx`, its `head` in `rcx`, and 1 in `r8` when the vote is in the
support and 0 when it is not, the view table gets the vote. When it holds the vote already, the
vote stays once, and is in the support when either says so. A new vote goes after the others,
with the index of the block of its head (`.LblockIndex`). It writes `rax`, `rcx`, `rdx` and `r8`
to `r11`, and no memory but the view table. The table needs room for the vote.

One loop goes over the votes of the table (`.LviewAddVote`; `rax` is the index, `rcx` points to
the vote; `r11`, `r9` and `r10` are the `val`, the `head` and the support of the new one). -/
def viewAdd : Program :=
  [ .label ".LviewAdd"
  , ins (.mov (.reg .r11) (.reg .rdx))                 -- movq %rdx, %r11    ; val
  , ins (.mov (.reg .r9) (.reg .rcx))                  -- movq %rcx, %r9     ; head
  , ins (.mov (.reg .r10) (.reg .r8))                  -- movq %r8, %r10     ; the support
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; the vote 0
  , ins (.lea .rcx (at_ .rsi 176))                     -- leaq 176(%rsi), %rcx ; the first vote
  , .label ".LviewAddVote"
  , ins (.cmp (.reg .rax) (.mem viewCount))            -- cmpq 168(%rsi), %rax ; CF := one is left
  , ins (.jcc .nc ".LviewAddNew")                      -- jae .LviewAddNew
  , ins (.cmp (.mem (at_ .rcx 0)) (.reg .r11))         -- cmpq %r11, (%rcx)  ; ZF := the same val
  , ins (.jcc .nz ".LviewAddNext")                     -- jne .LviewAddNext
  , ins (.cmp (.mem (at_ .rcx 8)) (.reg .r9))          -- cmpq %r9, 8(%rcx)  ; ZF := the same head
  , ins (.jcc .nz ".LviewAddNext")                     -- jne .LviewAddNext
  , ins (.or (.mem (at_ .rcx 24)) (.reg .r10))         -- orq %r10, 24(%rcx) ; the vote is there
  , ins .ret                                           -- ret
  , .label ".LviewAddNext"
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.add (.reg .rcx) (.imm (.int64 32)))          -- addq $32, %rcx     ; the next vote
  , jumpTo ".LviewAddVote"                             -- jmp .LviewAddVote
  , .label ".LviewAddNew"
  , ins (.mov (.mem (at_ .rcx 0)) (.reg .r11))         -- movq %r11, (%rcx)
  , ins (.mov (.mem (at_ .rcx 8)) (.reg .r9))          -- movq %r9, 8(%rcx)
  , ins (.mov (.mem (at_ .rcx 24)) (.reg .r10))        -- movq %r10, 24(%rcx)
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.mov (.mem viewCount) (.reg .rax))            -- movq %rax, 168(%rsi) ; one vote more
  , ins (.mov (.reg .r11) (.reg .rcx))                 -- movq %rcx, %r11    ; the new vote
  , ins (.mov (.reg .rdx) (.reg .r9))                  -- movq %r9, %rdx
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.mem (at_ .r11 16)) (.reg .rax))        -- movq %rax, 16(%r11)
                                                       --   the block of its head
  , ins .ret ]                                         -- ret

/-- **Whether a pool has a vote, or two of its validator** (`.LpoolCounted`): for the `val` of a
vote in `rdx`, its `head` in `rcx` and the pointer to the pool of its slot in `r11`, `rax` gets 1
when the pool holds the vote, or holds two votes of its validator, and 0 otherwise. A declared head
vote should be counted when the first is so, and a vote is admitted when it is not. It writes `r8`
to `r11`, and nothing to memory; it keeps `rdx` and `rcx`.

One loop goes over the votes of the pool (`.LpoolCountedVote`; `r8` is the number of votes left,
`r11` points to the vote). `r9` becomes 1 at the first vote of the validator, whose head goes to
`r10`; a later vote of the validator with another head is a second one. -/
def poolCounted : Program :=
  [ .label ".LpoolCounted"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; not counted so far
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; no vote of it yet
  , ins (.mov (.reg .r8) (.mem (at_ .r11 0)))          -- movq (%r11), %r8   ; the number of votes
  , ins (.add (.reg .r11) (.imm (.int64 8)))           -- addq $8, %r11      ; the first vote
  , .label ".LpoolCountedVote"
  , ins (.test (.reg .r8) (.reg .r8))                  -- testq %r8, %r8     ; ZF := none is left
  , ins (.jcc .z ".LpoolCountedDone")                  -- je .LpoolCountedDone
  , ins (.cmp (.mem (at_ .r11 0)) (.reg .rdx))         -- cmpq %rdx, (%r11)  ; ZF := its validator
  , ins (.jcc .nz ".LpoolCountedNext")                 -- jne .LpoolCountedNext
  , ins (.cmp (.mem (at_ .r11 8)) (.reg .rcx))         -- cmpq %rcx, 8(%r11) ; ZF := the vote
  , ins (.jcc .z ".LpoolCountedYes")                   -- je .LpoolCountedYes
  , ins (.test (.reg .r9) (.reg .r9))                  -- testq %r9, %r9     ; ZF := the first one
  , ins (.jcc .z ".LpoolCountedFirst")                 -- je .LpoolCountedFirst
  , ins (.cmp (.mem (at_ .r11 8)) (.reg .r10))         -- cmpq %r10, 8(%r11) ; ZF := the same head
  , ins (.jcc .nz ".LpoolCountedYes")                  -- jne .LpoolCountedYes ; two votes
  , .label ".LpoolCountedFirst"
  , ins (.mov (.reg .r9) (.imm (.int64 1)))            -- movq $1, %r9
  , ins (.mov (.reg .r10) (.mem (at_ .r11 8)))         -- movq 8(%r11), %r10 ; its head
  , .label ".LpoolCountedNext"
  , ins (.dec (.reg .r8))                              -- decq %r8
  , ins (.add (.reg .r11) (.imm (.int64 24)))          -- addq $24, %r11     ; the next vote
  , jumpTo ".LpoolCountedVote"                         -- jmp .LpoolCountedVote
  , .label ".LpoolCountedYes"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , .label ".LpoolCountedDone"
  , ins .ret ]                                         -- ret

/-- **The admission of a vote** (`.LadmitVote`): for a concrete state in `rdi`, the `val` of a vote
in `rdx`, its `head` in `rcx`, the time it was received in `r8` and its slot in `r9`, the vote
enters the pool of its slot with that time, after the others, when its slot is `m` or `m − 1` and
the pool neither holds it nor holds two votes of its validator (`.LpoolCounted`). `rax` gets 0 when
the vote should enter and the pool holds `voteCapacity` votes already; nothing is written then, and
the call is to be rejected. Else `rax` gets 1. It writes `r8` to `r11`, and no memory but the pool
and the stack: sixteen bytes below the return address, where it keeps `rbx` and `r12` (the time and
the pointer to the pool go there), and below them the return address of `.LpoolCounted`. -/
def admitVote : Program :=
  [ .label ".LadmitVote"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.lea .r11 (at_ .rdi 6309832))                 -- leaq 6309832(%rdi), %r11
                                                       --   the pool of the slot m
  , ins (.cmp (.reg .r9) (.mem (at_ .rdi 6309432)))    -- cmpq 6309432(%rdi), %r9 ; ZF := of it
  , ins (.jcc .z ".LadmitVotePool")                    -- je .LadmitVotePool
  , ins (.lea .r11 (at_ .rdi 6309440))                 -- leaq 6309440(%rdi), %r11
                                                       --   the pool of the slot m − 1
  , ins (.add (.reg .r9) (.imm (.int64 1)))            -- addq $1, %r9       ; its slot + 1
  , ins (.jcc .c ".LadmitVoteOut")                     -- jb .LadmitVoteOut  ; above every slot
  , ins (.cmp (.reg .r9) (.mem (at_ .rdi 6309432)))    -- cmpq 6309432(%rdi), %r9 ; ZF := of it
  , ins (.jcc .nz ".LadmitVoteOut")                    -- jne .LadmitVoteOut
  , .label ".LadmitVotePool"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.mov (.reg .rbx) (.reg .r8))                  -- movq %r8, %rbx     ; the time
  , ins (.mov (.reg .r12) (.reg .r11))                 -- movq %r11, %r12    ; the pool
  , callTo ".LpoolCounted"                             -- call .LpoolCounted
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := it enters
  , ins (.jcc .nz ".LadmitVoteDone")                   -- jne .LadmitVoteDone
  , ins (.mov (.reg .r9) (.mem (at_ .r12 0)))          -- movq (%r12), %r9   ; the number of votes
  , ins (.cmp (.reg .r9) (.imm (.int64 16)))           -- cmpq $16, %r9      ; CF := there is room
  , ins (.jcc .nc ".LadmitVoteDone")                   -- jae .LadmitVoteDone
  , ins (.mov (.reg .r8) (.reg .r9))                   -- movq %r9, %r8
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8
  , ins (.add (.reg .r8) (.reg .r9))                   -- addq %r9, %r8      ; three quadwords each
  , ins (.mov (.mem (at2_ .r12 .r8 8)) (.reg .rdx))    -- movq %rdx, 8(%r12,%r8,8)  ; val
  , ins (.mov (.mem (at2_ .r12 .r8 16)) (.reg .rcx))   -- movq %rcx, 16(%r12,%r8,8) ; head
  , ins (.mov (.mem (at2_ .r12 .r8 24)) (.reg .rbx))   -- movq %rbx, 24(%r12,%r8,8) ; the time
  , ins (.inc (.reg .r9))                              -- incq %r9
  , ins (.mov (.mem (at_ .r12 0)) (.reg .r9))          -- movq %r9, (%r12)   ; one vote more
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , .label ".LadmitVoteDone"
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , .label ".LadmitVoteOut"
  , ins .ret ]                                         -- ret

/-- **The receipt of a block** (`.LblockReceipt`): for a concrete state in `rdi`, the root of a
block in `rdx` and the time `t` of a call in `rcx`, the block of the concrete state with that root
(`.LblockIndex`), when it has one, gets `t` as the time it was received. It writes `rax`, `rcx`,
`rdx`, `r8` and `r9`, and no memory but that time with its kind. -/
def blockReceipt : Program :=
  [ .label ".LblockReceipt"
  , ins (.mov (.reg .r9) (.reg .rcx))                  -- movq %rcx, %r9     ; t
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := no such block
  , ins (.jcc .z ".LblockReceiptDone")                 -- je .LblockReceiptDone
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := its metadata
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax      ; a finite time
  , ins (.mov (.mem (at2_ .rdi .rcx 6295112)) (.reg .rax)) -- movq %rax, 6295112(%rdi,%rcx,8)
  , ins (.mov (.mem (at2_ .rdi .rcx 6295120)) (.reg .r9)) -- movq %r9, 6295120(%rdi,%rcx,8)
  , .label ".LblockReceiptDone"
  , ins .ret ]                                         -- ret

/-- **The flags of the validators of a view table** (`.LviewSeal`): for the block table at `rsi`,
with a view table after it that has all its votes, each vote gets the bit 1 of its flags set when
the table has another vote of its validator, and the bit 2 when no vote before it is of its
validator. It writes `rax`, `rcx`, `rdx` and `r8` to `r10`, and no memory but the flags of the
votes.

One loop goes over the votes (`.LviewSealVote`; `rax` is the index, `rcx` points to the vote, `r8`
is its `val`, `r9` the bits). For each, a loop goes over all the votes (`.LviewSealOther`; `rdx`
is the index, `r10` points to the vote): one of the same validator before it leaves the bit 1
alone, and one after it adds the bit 1. -/
def viewSeal : Program :=
  [ .label ".LviewSeal"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; the vote 0
  , ins (.lea .rcx (at_ .rsi 176))                     -- leaq 176(%rsi), %rcx
  , .label ".LviewSealVote"
  , ins (.cmp (.reg .rax) (.mem viewCount))            -- cmpq 168(%rsi), %rax ; CF := one is left
  , ins (.jcc .nc ".LviewSealDone")                    -- jae .LviewSealDone
  , ins (.mov (.reg .r8) (.mem (at_ .rcx 0)))          -- movq (%rcx), %r8   ; its val
  , ins (.mov (.reg .r9) (.imm (.int64 4)))            -- movq $4, %r9       ; the first so far
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx    ; the vote 0
  , ins (.lea .r10 (at_ .rsi 176))                     -- leaq 176(%rsi), %r10
  , .label ".LviewSealOther"
  , ins (.cmp (.reg .rdx) (.mem viewCount))            -- cmpq 168(%rsi), %rdx ; CF := one is left
  , ins (.jcc .nc ".LviewSealStore")                   -- jae .LviewSealStore
  , ins (.cmp (.mem (at_ .r10 0)) (.reg .r8))          -- cmpq %r8, (%r10)   ; ZF := its validator
  , ins (.jcc .nz ".LviewSealNext")                    -- jne .LviewSealNext
  , ins (.cmp (.reg .rdx) (.reg .rax))                 -- cmpq %rax, %rdx    ; the two indices
  , ins (.jcc .z ".LviewSealNext")                     -- je .LviewSealNext  ; the vote itself
  , ins (.jcc .nc ".LviewSealLater")                   -- jae .LviewSealLater
  , ins (.mov (.reg .r9) (.imm (.int64 2)))            -- movq $2, %r9       ; one before it
  , jumpTo ".LviewSealNext"                            -- jmp .LviewSealNext
  , .label ".LviewSealLater"
  , ins (.or (.reg .r9) (.imm (.int64 2)))             -- orq $2, %r9        ; one after it
  , .label ".LviewSealNext"
  , ins (.inc (.reg .rdx))                             -- incq %rdx
  , ins (.add (.reg .r10) (.imm (.int64 32)))          -- addq $32, %r10     ; the next vote
  , jumpTo ".LviewSealOther"                           -- jmp .LviewSealOther
  , .label ".LviewSealStore"
  , ins (.or (.mem (at_ .rcx 24)) (.reg .r9))          -- orq %r9, 24(%rcx)
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.add (.reg .rcx) (.imm (.int64 32)))          -- addq $32, %rcx     ; the next vote
  , jumpTo ".LviewSealVote"                            -- jmp .LviewSealVote
  , .label ".LviewSealDone"
  , ins .ret ]                                         -- ret

/-- **The voters and the equivocators of a view table** (`.LviewTally`): for the block table at
`rsi`, with a view table after it that has its flags (`.LviewSeal`), `rax` gets the number of
validators with a vote in the view, and `rdx` the number of those with two. It writes `rcx`, `r8`
and `r9`, and nothing to memory.

One loop goes over the votes (`.LviewTallyVote`; `rcx` is the index, `r8` points to the vote, `r9`
is its flags) and counts each validator at its first vote. -/
def viewTally : Program :=
  [ .label ".LviewTally"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; no voter yet
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx    ; no equivocator yet
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the vote 0
  , ins (.lea .r8 (at_ .rsi 176))                      -- leaq 176(%rsi), %r8
  , .label ".LviewTallyVote"
  , ins (.cmp (.reg .rcx) (.mem viewCount))            -- cmpq 168(%rsi), %rcx ; CF := one is left
  , ins (.jcc .nc ".LviewTallyDone")                   -- jae .LviewTallyDone
  , ins (.mov (.reg .r9) (.mem (at_ .r8 24)))          -- movq 24(%r8), %r9  ; its flags
  , ins (.test (.reg .r9) (.imm (.int64 4)))           -- testq $4, %r9      ; ZF := not the first
  , ins (.jcc .z ".LviewTallyNext")                    -- je .LviewTallyNext
  , ins (.inc (.reg .rax))                             -- incq %rax          ; a voter
  , ins (.test (.reg .r9) (.imm (.int64 2)))           -- testq $2, %r9      ; ZF := one vote
  , ins (.jcc .z ".LviewTallyNext")                    -- je .LviewTallyNext
  , ins (.inc (.reg .rdx))                             -- incq %rdx          ; an equivocator
  , .label ".LviewTallyNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .r8) (.imm (.int64 32)))           -- addq $32, %r8      ; the next vote
  , jumpTo ".LviewTallyVote"                           -- jmp .LviewTallyVote
  , .label ".LviewTallyDone"
  , ins .ret ]                                         -- ret

/-- **The supporters of a block in a view table** (`.LviewSupporters`): for the filled block table
at `rsi`, with a view table after it that has its flags, and the index of a block in `rdx`, `rax`
gets the number of validators that are not equivocators and have a vote in the support whose head
has the block as an ancestor. It writes `rcx` and `r8` to `r10`, and nothing to memory; it keeps
`rdx`.

One loop goes over the votes (`.LviewSupportersVote`; `rcx` is the index, `r8` points to the vote,
`r9` is its flags and then the index of the block of its head; `r10` is the bit of the block of the
call). A validator that is not an equivocator has one vote, and the head of a vote of the support is
a block of the tree of the frame. -/
def viewSupporters : Program :=
  [ .label ".LviewSupporters"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; none yet
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the vote 0
  , ins (.lea .r8 (at_ .rsi 176))                      -- leaq 176(%rsi), %r8
  , ins (.mov (.reg .r10) (.imm (.int64 1)))           -- movq $1, %r10
  , ins (.shlx .r10 (.reg .r10) .rdx)                  -- shlxq %rdx, %r10, %r10
                                                       --   the bit of the block
  , .label ".LviewSupportersVote"
  , ins (.cmp (.reg .rcx) (.mem viewCount))            -- cmpq 168(%rsi), %rcx ; CF := one is left
  , ins (.jcc .nc ".LviewSupportersDone")              -- jae .LviewSupportersDone
  , ins (.mov (.reg .r9) (.mem (at_ .r8 24)))          -- movq 24(%r8), %r9  ; its flags
  , ins (.and (.reg .r9) (.imm (.int64 3)))            -- andq $3, %r9
  , ins (.cmp (.reg .r9) (.imm (.int64 1)))            -- cmpq $1, %r9
                                                       --   ZF := in the support, one vote
  , ins (.jcc .nz ".LviewSupportersNext")              -- jne .LviewSupportersNext
  , ins (.mov (.reg .r9) (.mem (at_ .r8 16)))          -- movq 16(%r8), %r9  ; the block of its head
  , ins (.test (.reg .r10) (.mem (entry_ .rsi .r9)))   -- testq (%rsi,%r9,8), %r10
                                                       --   ZF := the block is no ancestor of it
  , ins (.jcc .z ".LviewSupportersNext")               -- je .LviewSupportersNext
  , ins (.inc (.reg .rax))                             -- incq %rax          ; a supporter
  , .label ".LviewSupportersNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .r8) (.imm (.int64 32)))           -- addq $32, %r8      ; the next vote
  , jumpTo ".LviewSupportersVote"                      -- jmp .LviewSupportersVote
  , .label ".LviewSupportersDone"
  , ins .ret ]                                         -- ret

/-- **The opponents of a block in a view table** (`.LviewOpponents`): for the filled block table at
`rsi`, with a view table after it that has its flags, and the index of a block in `rdx`, `rax` gets
the number of the equivocators (`.LviewTally`) and of the validators that are not equivocators and
have a vote in the support whose head conflicts with the block: neither is an ancestor of the other.
It writes `rcx`, `rdx` and `r8` to `r11`, and no memory but the return address of its call.

One loop goes over the votes (`.LviewOpponentsVote`; `rcx` is the index, `r8` points to the vote,
`r9` is its flags and then the index of the block of its head, `rdx` the bit of that block; `r10` is
the index of the block of the call and `r11` its bit). -/
def viewOpponents : Program :=
  [ .label ".LviewOpponents"
  , ins (.mov (.reg .r10) (.reg .rdx))                 -- movq %rdx, %r10    ; the block
  , callTo ".LviewTally"                               -- call .LviewTally
  , ins (.mov (.reg .rax) (.reg .rdx))                 -- movq %rdx, %rax    ; the equivocators
  , ins (.mov (.reg .r11) (.imm (.int64 1)))           -- movq $1, %r11
  , ins (.shlx .r11 (.reg .r11) .r10)                  -- shlxq %r10, %r11, %r11
                                                       --   the bit of the block
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the vote 0
  , ins (.lea .r8 (at_ .rsi 176))                      -- leaq 176(%rsi), %r8
  , .label ".LviewOpponentsVote"
  , ins (.cmp (.reg .rcx) (.mem viewCount))            -- cmpq 168(%rsi), %rcx ; CF := one is left
  , ins (.jcc .nc ".LviewOpponentsDone")               -- jae .LviewOpponentsDone
  , ins (.mov (.reg .r9) (.mem (at_ .r8 24)))          -- movq 24(%r8), %r9  ; its flags
  , ins (.and (.reg .r9) (.imm (.int64 3)))            -- andq $3, %r9
  , ins (.cmp (.reg .r9) (.imm (.int64 1)))            -- cmpq $1, %r9
                                                       --   ZF := in the support, one vote
  , ins (.jcc .nz ".LviewOpponentsNext")               -- jne .LviewOpponentsNext
  , ins (.mov (.reg .r9) (.mem (at_ .r8 16)))          -- movq 16(%r8), %r9  ; the block of its head
  , ins (.mov (.reg .rdx) (.imm (.int64 1)))           -- movq $1, %rdx
  , ins (.shlx .rdx (.reg .rdx) .r9)                   -- shlxq %r9, %rdx, %rdx ; its bit
  , ins (.test (.reg .rdx) (.mem (entry_ .rsi .r10)))  -- testq (%rsi,%r10,8), %rdx
                                                       --   ZF := it is no ancestor of the block
  , ins (.jcc .nz ".LviewOpponentsNext")               -- jne .LviewOpponentsNext
  , ins (.test (.reg .r11) (.mem (entry_ .rsi .r9)))   -- testq (%rsi,%r9,8), %r11
                                                       --   ZF := the block is no ancestor of it
  , ins (.jcc .nz ".LviewOpponentsNext")               -- jne .LviewOpponentsNext
  , ins (.inc (.reg .rax))                             -- incq %rax          ; an opponent
  , .label ".LviewOpponentsNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .r8) (.imm (.int64 32)))           -- addq $32, %r8      ; the next vote
  , jumpTo ".LviewOpponentsVote"                       -- jmp .LviewOpponentsVote
  , .label ".LviewOpponentsDone"
  , ins .ret ]                                         -- ret

/-- The subroutines the calls of the AC share that take no parameter, one after the other:
`blockIndex`, `blockTable`, `deepest`, `viableAncestor`, `advanceSlotSubroutine`, `lockSet`,
`anchor`, `lockLoad`, `lockStore`, `unvetoed`, `lockAdd`, `updateLatest`, `viewAdd`, `poolCounted`,
`admitVote`, `blockReceipt`, `viewSeal`, `viewTally`, `viewSupporters` and `viewOpponents`. A
procedure of a call puts them after its own instructions. -/
def acSubroutines : Program :=
  blockIndex ++ blockTable ++ deepest ++ viableAncestor ++ advanceSlotSubroutine ++ lockSet ++
    anchor ++ lockLoad ++ lockStore ++ unvetoed ++ lockAdd ++ updateLatest ++ viewAdd ++
    poolCounted ++ admitVote ++ blockReceipt ++ viewSeal ++ viewTally ++ viewSupporters ++
    viewOpponents

/-- **Whether the node has joined** (`.Ljoined`), for the parameter `Δ` of the AC: for a concrete
state in `rdi` and the slot `s` of a call in `rdx`, a slot the checks of `slotCheck` let pass, `rax`
gets 1 when the concrete state has no `restart_time` or its `restart_time` is at most `4Δ·(s − 1)`,
the start of the slot `s − 1`, and 0 otherwise, as in the slot 0 with a `restart_time`. It writes
`rcx`, `r8` and `r9`, and nothing to memory; it keeps `rdx`.

`s` is kept in `r8` while `rdx` holds `s − 1` for the product (`mulx`). `4Δ·(s − 1)` fits in a
quadword, as `4Δ·s` does. -/
def joined (Δ : Nat) : Program :=
  [ .label ".Ljoined"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.cmp (.mem (at_ .rdi 6310896)) (.imm (.int64 0))) -- cmpq $0, 6310896(%rdi)
                                                       --   ZF := no restart_time
  , ins (.jcc .z ".LjoinedDone")                       -- je .LjoinedDone
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.test (.reg .rdx) (.reg .rdx))                -- testq %rdx, %rdx   ; ZF := the slot 0
  , ins (.jcc .z ".LjoinedDone")                       -- je .LjoinedDone
  , ins (.mov (.reg .r8) (.reg .rdx))                  -- movq %rdx, %r8     ; s
  , ins (.dec (.reg .rdx))                             -- decq %rdx          ; s − 1
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rcx
  , ins (.mulx .r9 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r9
                                                       --   rcx := Δ·(s − 1)
  , ins (.mov (.reg .rdx) (.reg .r8))                  -- movq %r8, %rdx     ; s
  , ins (.add (.reg .rcx) (.reg .rcx))                 -- addq %rcx, %rcx
  , ins (.add (.reg .rcx) (.reg .rcx))                 -- addq %rcx, %rcx    ; 4Δ·(s − 1)
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 6310904)))   -- cmpq 6310904(%rdi), %rcx
                                                       --   CF := (4Δ·(s − 1) < restart_time)
  , ins (.jcc .c ".LjoinedDone")                       -- jb .LjoinedDone
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , .label ".LjoinedDone"
  , ins .ret ]                                         -- ret

/-- **The block `ac_to_fg` considers** (`.LfgSource`), for the parameter `Δ` of the AC, the genesis
root `g` and the depth `deep` of deep sources, if they are on: for a concrete state in `rdi`, the
filled block table at `rsi`, with the lock table of the call, and the slot `s` of a call in `rdx`, a
slot the checks of `slotCheck` let pass, `rax` gets the index of the block, or `blockCapacity` when
there is none. It writes `rcx`, `rdx` and `r8` to `r11`, and no memory but the stack: eight bytes
below the return address, where it keeps `rbx` (`s` goes there), and below them what `.Lanchor`
uses.

There is no block when the viable tree is empty. Else the block is the deepest of the blocks the
live fast locks of the slot `s − 2` or later are on (`.LlockSet`, `.Ldeepest`).

With deep sources at the depth `D`, when that gives no block: the blocks at or below the anchor
(`.Lanchor`) in the tree of the frame go to `r10`, and `4Δ·(s − D)`, the start of the slot `s − D`,
to `rdx`; `rbx` becomes 1 when `s` is below `D` and that start is before every time, and 0
otherwise. One loop goes over the blocks from the oldest on (`.LfgSourceBlock`; `rcx` is the index,
`r8` points to the block, `r11` to the kind of the time it was received) and ends at the first block
whose bit is above `r10`. A block of `r10` other than genesis goes to the set in `r9`
(`.LfgSourceTake`) when it was received at −∞, or at a time that is at most `4Δ·(s − D)`. The block
is the deepest of that set (`.LfgSourceDeep`). -/
def fgSource (Δ g : Nat) (deep : Option Nat) : Program :=
  [ .label ".LfgSource"
  , ins (.mov (.reg .rax) (.imm (.int64 16)))          -- movq $16, %rax     ; no block
  , ins (.cmp (.mem (at_ .rsi 152)) (.imm (.int64 0))) -- cmpq $0, 152(%rsi)
                                                       --   ZF := the viable tree is empty
  , ins (.jcc .z ".LfgSourceDone")                     -- je .LfgSourceDone
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx      ; the fast locks
  , callTo ".LlockSet"                                 -- call .LlockSet
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , callTo ".Ldeepest" ] ++                            -- call .Ldeepest
  (match deep with
   | none => []
   | some D =>
    [ ins (.cmp (.reg .rax) (.imm (.int64 16)))        -- cmpq $16, %rax     ; ZF := no such lock
    , ins (.jcc .nz ".LfgSourceOut")                   -- jne .LfgSourceOut
    , ins (.mov (.reg .rdx) (.reg .rbx))               -- movq %rbx, %rdx    ; s
    , callTo ".Lanchor"                                -- call .Lanchor
    , ins (.mov (.reg .r10) (.mem (entry_ .rsi .rax))) -- movq (%rsi,%rax,8), %r10
                                                       --   the anchor and its ancestors
    , ins (.and (.reg .r10) (.mem (at_ .rsi 136)))     -- andq 136(%rsi), %r10
                                                       --   in the tree of the frame
    , ins (.mov (.reg .rdx) (.reg .rbx))               -- movq %rbx, %rdx    ; s
    , ins (.xor (.reg .rbx) (.reg .rbx))               -- xorq %rbx, %rbx
    , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat D)))) -- movq $D, %rax
    , ins (.sub (.reg .rdx) (.reg .rax))               -- subq %rax, %rdx    ; CF := (s < D)
    , ins (.jcc .nc ".LfgSourceBound")                 -- jae .LfgSourceBound
    , ins (.mov (.reg .rbx) (.imm (.int64 1)))         -- movq $1, %rbx      ; before every time
    , ins (.xor (.reg .rdx) (.reg .rdx))               -- xorq %rdx, %rdx
    , .label ".LfgSourceBound"
    , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ)))) -- movq $Δ, %rax
    , ins (.mulx .rcx .rdx (.reg .rax))                -- mulxq %rax, %rdx, %rcx
                                                       --   rdx := Δ·(s − D)
    , ins (.add (.reg .rdx) (.reg .rdx))               -- addq %rdx, %rdx
    , ins (.add (.reg .rdx) (.reg .rdx))               -- addq %rdx, %rdx    ; 4Δ·(s − D)
    , ins (.xor (.reg .r9) (.reg .r9))                 -- xorq %r9, %r9      ; the empty set
    , ins (.xor (.reg .rcx) (.reg .rcx))               -- xorq %rcx, %rcx    ; the index 0
    , ins (.lea .r8 (at_ .rdi 816))                    -- leaq 816(%rdi), %r8 ; the first block
    , ins (.lea .r11 (at_ .rdi 6295112))               -- leaq 6295112(%rdi), %r11
                                                       --   the kind of its time
    , .label ".LfgSourceBlock"
    , ins (.mov (.reg .rax) (.imm (.int64 1)))         -- movq $1, %rax
    , ins (.shlx .rax (.reg .rax) .rcx)                -- shlxq %rcx, %rax, %rax ; its bit
    , ins (.cmp (.reg .r10) (.reg .rax))               -- cmpq %rax, %r10
                                                       --   CF := no block of the set is left
    , ins (.jcc .c ".LfgSourceDeep")                   -- jb .LfgSourceDeep
    , ins (.test (.reg .r10) (.reg .rax))              -- testq %rax, %r10   ; ZF := not in the set
    , ins (.jcc .z ".LfgSourceNext")                   -- je .LfgSourceNext
    , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat g)))) -- movq $g, %rax
    , ins (.cmp (.mem (at_ .r8 0)) (.reg .rax))        -- cmpq %rax, (%r8)   ; ZF := it is genesis
    , ins (.jcc .z ".LfgSourceNext")                   -- je .LfgSourceNext
    , ins (.cmp (.mem (at_ .r11 0)) (.imm (.int64 0))) -- cmpq $0, (%r11)    ; ZF := received at −∞
    , ins (.jcc .z ".LfgSourceTake")                   -- je .LfgSourceTake
    , ins (.cmp (.mem (at_ .r11 0)) (.imm (.int64 1))) -- cmpq $1, (%r11)    ; ZF := a finite time
    , ins (.jcc .nz ".LfgSourceNext")                  -- jne .LfgSourceNext
    , ins (.test (.reg .rbx) (.reg .rbx))              -- testq %rbx, %rbx
    , ins (.jcc .nz ".LfgSourceNext")                  -- jne .LfgSourceNext
    , ins (.cmp (.reg .rdx) (.mem (at_ .r11 8)))       -- cmpq 8(%r11), %rdx
                                                       --   CF := (4Δ·(s − D) < its time)
    , ins (.jcc .c ".LfgSourceNext")                   -- jb .LfgSourceNext
    , .label ".LfgSourceTake"
    , ins (.mov (.reg .rax) (.imm (.int64 1)))         -- movq $1, %rax
    , ins (.shlx .rax (.reg .rax) .rcx)                -- shlxq %rcx, %rax, %rax
    , ins (.or (.reg .r9) (.reg .rax))                 -- orq %rax, %r9      ; a block to consider
    , .label ".LfgSourceNext"
    , ins (.inc (.reg .rcx))                           -- incq %rcx
    , ins (.add (.reg .r8) (.imm (.int64 393336)))     -- addq $393336, %r8  ; the next block
    , ins (.add (.reg .r11) (.imm (.int64 936)))       -- addq $936, %r11    ; the next time
    , jumpTo ".LfgSourceBlock"                         -- jmp .LfgSourceBlock
    , .label ".LfgSourceDeep"
    , ins (.mov (.reg .rdx) (.reg .r9))                -- movq %r9, %rdx
    , callTo ".Ldeepest"                               -- call .Ldeepest
    , .label ".LfgSourceOut" ]) ++
  [ ins (.pop (.reg .rbx))                             -- popq %rbx
  , .label ".LfgSourceDone"
  , ins .ret ]                                         -- ret

/-- **The view of the pool of the slot before** (`.LpoolView`), for the number `n` of validators:
for a concrete state in `rdi` whose current slot is the slot `s` of a call, the filled block table
at `rsi`, `s` in `rdx`, two times `c₁` in `rcx` and `c₂` in `r8`, and a choice in `r9`, the view
table after the block table gets the view of the votes of the pool of the slot `s − 1`, and no other
vote. A vote is in the view when it was accepted before `c₁`. It is in the support when it was also
accepted before `c₂`, its head is a block of the tree of the frame of a slot before `s`, and that
block was received before `c₂`. The bit 0 of the choice says that `c₁` is +∞, and the bit 1 that
`c₂` is. The view is empty in the slot 0. It writes `rax`, `rcx`, `rdx` and `r8` to `r11`, and no
memory but the view table and the stack: forty bytes below the return address, where it keeps `rbx`
and `r12` to `r15` (`s`, `c₁`, `c₂`, the choice and the index of a vote go there), and below them
the return addresses of `.LviewAdd` and of `.LblockIndex` under it.

One loop goes over the votes of the pool (`.LpoolViewVote`; `r15` is the index, `r9` three times
that, `r10` the `val` and `r11` the `head`). A vote whose `val` is not below `n` stands for none.
The time a vote was accepted is that of the first vote of the pool with its `val` and `head`
(`.LpoolViewFirst`; `rcx` is three times the index). The index of the block of its head comes from
`.LblockIndex`, and `rcx` becomes 117 times that, the first quadword of the metadata of the block.
`r9` is 1 for a vote of the support (`.LpoolViewSupport`), and the vote goes to the table through
`.LviewAdd` (`.LpoolViewAdd`). -/
def poolView (n : Nat) : Program :=
  [ .label ".LpoolView"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.mov (.mem viewCount) (.reg .rax))            -- movq %rax, 168(%rsi) ; no vote yet
  , ins (.test (.reg .rdx) (.reg .rdx))                -- testq %rdx, %rdx   ; ZF := the slot 0
  , ins (.jcc .z ".LpoolViewOut")                      -- je .LpoolViewOut
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; c₁
  , ins (.mov (.reg .r13) (.reg .r8))                  -- movq %r8, %r13     ; c₂
  , ins (.mov (.reg .r14) (.reg .r9))                  -- movq %r9, %r14     ; the choice
  , ins (.xor (.reg .r15) (.reg .r15))                 -- xorq %r15, %r15    ; the vote 0
  , .label ".LpoolViewVote"
  , ins (.cmp (.reg .r15) (.mem (at_ .rdi 6309440)))   -- cmpq 6309440(%rdi), %r15
                                                       --   CF := a vote is left
  , ins (.jcc .nc ".LpoolViewDone")                    -- jae .LpoolViewDone
  , ins (.mov (.reg .r9) (.reg .r15))                  -- movq %r15, %r9
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9
  , ins (.add (.reg .r9) (.reg .r15))                  -- addq %r15, %r9     ; three quadwords each
  , ins (.mov (.reg .r10) (.mem (at2_ .rdi .r9 6309448))) -- movq 6309448(%rdi,%r9,8), %r10 ; val
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .r10) (.reg .rax))                 -- cmpq %rax, %r10    ; CF := (val < n)
  , ins (.jcc .nc ".LpoolViewNext")                    -- jae .LpoolViewNext
  , ins (.mov (.reg .r11) (.mem (at2_ .rdi .r9 6309456))) -- movq 6309456(%rdi,%r9,8), %r11 ; head
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the vote 0
  , .label ".LpoolViewFirst"
  , ins (.cmp (.mem (at2_ .rdi .rcx 6309448)) (.reg .r10)) -- cmpq %r10, 6309448(%rdi,%rcx,8)
                                                       --   ZF := the same val
  , ins (.jcc .nz ".LpoolViewOther")                   -- jne .LpoolViewOther
  , ins (.cmp (.mem (at2_ .rdi .rcx 6309456)) (.reg .r11)) -- cmpq %r11, 6309456(%rdi,%rcx,8)
                                                       --   ZF := the same head
  , ins (.jcc .z ".LpoolViewStamp")                    -- je .LpoolViewStamp
  , .label ".LpoolViewOther"
  , ins (.add (.reg .rcx) (.imm (.int64 3)))           -- addq $3, %rcx      ; the next vote
  , jumpTo ".LpoolViewFirst"                           -- jmp .LpoolViewFirst
  , .label ".LpoolViewStamp"
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 6309464))) -- movq 6309464(%rdi,%rcx,8), %rax
                                                       --   the time it was accepted
  , ins (.test (.reg .r14) (.imm (.int64 1)))          -- testq $1, %r14     ; ZF := c₁ is a time
  , ins (.jcc .nz ".LpoolViewIn")                      -- jne .LpoolViewIn
  , ins (.cmp (.reg .rax) (.reg .r12))                 -- cmpq %r12, %rax    ; CF := before c₁
  , ins (.jcc .nc ".LpoolViewNext")                    -- jae .LpoolViewNext
  , .label ".LpoolViewIn"
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; not in the support
  , ins (.test (.reg .r14) (.imm (.int64 2)))          -- testq $2, %r14     ; ZF := c₂ is a time
  , ins (.jcc .nz ".LpoolViewHead")                    -- jne .LpoolViewHead
  , ins (.cmp (.reg .rax) (.reg .r13))                 -- cmpq %r13, %rax    ; CF := before c₂
  , ins (.jcc .nc ".LpoolViewAdd")                     -- jae .LpoolViewAdd
  , .label ".LpoolViewHead"
  , ins (.mov (.reg .rdx) (.reg .r11))                 -- movq %r11, %rdx
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .rax)                  -- shlxq %rax, %rcx, %rcx
                                                       --   the bit of its head
  , ins (.test (.reg .rcx) (.mem (at_ .rsi 136)))      -- testq 136(%rsi), %rcx
                                                       --   ZF := not in the tree of the frame
  , ins (.jcc .z ".LpoolViewAdd")                      -- je .LpoolViewAdd
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := its metadata
  , ins (.cmp (.mem (at2_ .rdi .rcx 6294192)) (.reg .rbx)) -- cmpq %rbx, 6294192(%rdi,%rcx,8)
                                                       --   CF := (its slot < s)
  , ins (.jcc .nc ".LpoolViewAdd")                     -- jae .LpoolViewAdd
  , ins (.cmp (.mem (at2_ .rdi .rcx 6295112)) (.imm (.int64 0))) -- cmpq $0, 6295112(%rdi,%rcx,8)
                                                       --   ZF := received at −∞
  , ins (.jcc .z ".LpoolViewSupport")                  -- je .LpoolViewSupport
  , ins (.cmp (.mem (at2_ .rdi .rcx 6295112)) (.imm (.int64 1))) -- cmpq $1, 6295112(%rdi,%rcx,8)
                                                       --   ZF := a finite time
  , ins (.jcc .nz ".LpoolViewAdd")                     -- jne .LpoolViewAdd
  , ins (.test (.reg .r14) (.imm (.int64 2)))          -- testq $2, %r14     ; ZF := c₂ is a time
  , ins (.jcc .nz ".LpoolViewSupport")                 -- jne .LpoolViewSupport
  , ins (.cmp (.mem (at2_ .rdi .rcx 6295120)) (.reg .r13)) -- cmpq %r13, 6295120(%rdi,%rcx,8)
                                                       --   CF := received before c₂
  , ins (.jcc .nc ".LpoolViewAdd")                     -- jae .LpoolViewAdd
  , .label ".LpoolViewSupport"
  , ins (.mov (.reg .r9) (.imm (.int64 1)))            -- movq $1, %r9
  , .label ".LpoolViewAdd"
  , ins (.mov (.reg .rdx) (.reg .r10))                 -- movq %r10, %rdx
  , ins (.mov (.reg .rcx) (.reg .r11))                 -- movq %r11, %rcx
  , ins (.mov (.reg .r8) (.reg .r9))                   -- movq %r9, %r8
  , callTo ".LviewAdd"                                 -- call .LviewAdd
  , .label ".LpoolViewNext"
  , ins (.inc (.reg .r15))                             -- incq %r15
  , jumpTo ".LpoolViewVote"                            -- jmp .LpoolViewVote
  , .label ".LpoolViewDone"
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , .label ".LpoolViewOut"
  , ins .ret ]                                         -- ret

/-- **The declared head votes of the blocks of a slot** (`.LviewDeclared`), for the number `n` of
validators: for a concrete state in `rdi` whose current slot is the slot `s` of a call, the filled
block table at `rsi` and `s` in `rdx`, the view table after the block table gets, besides the votes
it has, the declared head votes that should be counted (`.LpoolCounted`) of the blocks of the slot
`s` of the tree of the frame. Such a vote is in the support when its block has the support flag set
for it and its head is a block of the tree of the frame of a slot before `s`. Nothing is added in
the slot 0. With `.LpoolView` at the vote freeze before it, the table holds the merged view. It
writes `rax`, `rcx`, `rdx` and `r8` to `r11`, and no memory but the view table and the stack, as
`.LpoolView` does.

A declared head vote of a block of the slot `s` is read as a vote of the slot `s − 1`, which the
representation invariant says it is. One loop goes over the blocks (`.LviewDeclaredBlock`; `r12` is
the index, `r13` 117 times that, the first quadword of its metadata; `rbx` is `s`), and for a block
of the slot `s` of the tree of the frame one over its declared head votes (`.LviewDeclaredVote`;
`r14` is the index, `r15` is `r13` and four times that; `r10` is the `val` and `r11` the `head`). A
vote whose `val` is not below `n` stands for none. `r9` is 1 for a vote of the support, and the vote
goes to the table through `.LviewAdd` (`.LviewDeclaredAdd`). -/
def viewDeclared (n : Nat) : Program :=
  [ .label ".LviewDeclared"
  , ins (.test (.reg .rdx) (.reg .rdx))                -- testq %rdx, %rdx   ; ZF := the slot 0
  , ins (.jcc .z ".LviewDeclaredOut")                  -- je .LviewDeclaredOut
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.xor (.reg .r12) (.reg .r12))                 -- xorq %r12, %r12    ; the block 0
  , ins (.xor (.reg .r13) (.reg .r13))                 -- xorq %r13, %r13
  , .label ".LviewDeclaredBlock"
  , ins (.cmp (.reg .r12) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %r12
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LviewDeclaredDone")                -- jae .LviewDeclaredDone
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .r12)                  -- shlxq %r12, %rax, %rax ; its bit
  , ins (.test (.reg .rax) (.mem (at_ .rsi 136)))      -- testq 136(%rsi), %rax
                                                       --   ZF := not in the tree of the frame
  , ins (.jcc .z ".LviewDeclaredNextBlock")            -- je .LviewDeclaredNextBlock
  , ins (.cmp (.mem (at2_ .rdi .r13 6294192)) (.reg .rbx)) -- cmpq %rbx, 6294192(%rdi,%r13,8)
                                                       --   ZF := of the slot s
  , ins (.jcc .nz ".LviewDeclaredNextBlock")           -- jne .LviewDeclaredNextBlock
  , ins (.xor (.reg .r14) (.reg .r14))                 -- xorq %r14, %r14    ; the vote 0
  , ins (.mov (.reg .r15) (.reg .r13))                 -- movq %r13, %r15
  , .label ".LviewDeclaredVote"
  , ins (.cmp (.reg .r14) (.mem (at2_ .rdi .r13 6294592))) -- cmpq 6294592(%rdi,%r13,8), %r14
                                                       --   CF := a vote is left
  , ins (.jcc .nc ".LviewDeclaredNextBlock")           -- jae .LviewDeclaredNextBlock
  , ins (.mov (.reg .rdx) (.mem (at2_ .rdi .r15 6294600))) -- movq 6294600(%rdi,%r15,8), %rdx ; val
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .rdx) (.reg .rax))                 -- cmpq %rax, %rdx    ; CF := (val < n)
  , ins (.jcc .nc ".LviewDeclaredNext")                -- jae .LviewDeclaredNext
  , ins (.mov (.reg .rcx) (.mem (at2_ .rdi .r15 6294616))) -- movq 6294616(%rdi,%r15,8), %rcx ; head
  , ins (.lea .r11 (at_ .rdi 6309440))                 -- leaq 6309440(%rdi), %r11
                                                       --   the pool of the slot s − 1
  , callTo ".LpoolCounted"                             -- call .LpoolCounted
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := not counted
  , ins (.jcc .z ".LviewDeclaredNext")                 -- je .LviewDeclaredNext
  , ins (.mov (.reg .r10) (.reg .rdx))                 -- movq %rdx, %r10    ; val
  , ins (.mov (.reg .r11) (.reg .rcx))                 -- movq %rcx, %r11    ; head
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; not in the support
  , ins (.cmp (.mem (at2_ .rdi .r15 6294624)) (.imm (.int64 0))) -- cmpq $0, 6294624(%rdi,%r15,8)
                                                       --   ZF := the block does not flag it as
                                                       --   support
  , ins (.jcc .z ".LviewDeclaredAdd")                  -- je .LviewDeclaredAdd
  , ins (.mov (.reg .rdx) (.reg .r11))                 -- movq %r11, %rdx
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .rax)                  -- shlxq %rax, %rcx, %rcx
                                                       --   the bit of its head
  , ins (.test (.reg .rcx) (.mem (at_ .rsi 136)))      -- testq 136(%rsi), %rcx
                                                       --   ZF := not in the tree of the frame
  , ins (.jcc .z ".LviewDeclaredAdd")                  -- je .LviewDeclaredAdd
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := its metadata
  , ins (.cmp (.mem (at2_ .rdi .rcx 6294192)) (.reg .rbx)) -- cmpq %rbx, 6294192(%rdi,%rcx,8)
                                                       --   CF := (its slot < s)
  , ins (.jcc .nc ".LviewDeclaredAdd")                 -- jae .LviewDeclaredAdd
  , ins (.mov (.reg .r9) (.imm (.int64 1)))            -- movq $1, %r9
  , .label ".LviewDeclaredAdd"
  , ins (.mov (.reg .rdx) (.reg .r10))                 -- movq %r10, %rdx
  , ins (.mov (.reg .rcx) (.reg .r11))                 -- movq %r11, %rcx
  , ins (.mov (.reg .r8) (.reg .r9))                   -- movq %r9, %r8
  , callTo ".LviewAdd"                                 -- call .LviewAdd
  , .label ".LviewDeclaredNext"
  , ins (.inc (.reg .r14))                             -- incq %r14
  , ins (.add (.reg .r15) (.imm (.int64 4)))           -- addq $4, %r15      ; four quadwords each
  , jumpTo ".LviewDeclaredVote"                        -- jmp .LviewDeclaredVote
  , .label ".LviewDeclaredNextBlock"
  , ins (.inc (.reg .r12))                             -- incq %r12
  , ins (.add (.reg .r13) (.imm (.int64 117)))         -- addq $117, %r13
  , jumpTo ".LviewDeclaredBlock"                       -- jmp .LviewDeclaredBlock
  , .label ".LviewDeclaredDone"
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , .label ".LviewDeclaredOut"
  , ins .ret ]                                         -- ret

/-- **The unlocking** (`.Lunlock`), for the parameter `committeeSize` of the AC, `committee`: for a
concrete state in `rdi`, the filled block table at `rsi`, with a view table after it that has its
flags and the lock table of the call, the slot `s` of a call in `rdx` and a choice in `rcx`, the
locks of the lock table become the live locks at the slot `s`, in the order they had: a lock that
has expired (`expiry < s`), whose block is not in the tree of the frame or has no viable ancestor is
dropped, and each other lock is moved to the viable ancestor of its block. When `rcx` is not 0, each
of these of a slot before `s − 1` is then moved against the view of the table: to the deepest of the
ancestors of its block in the tree of the frame that has fewer than half of `committee` as opponents
(`.LviewOpponents`), or to the block with the root `F` when there is none. The `slot`, `fast` and
`expiry` of a lock stay. It writes `rax`, `rcx`, `rdx` and `r8` to `r11`, and no memory but the lock
table and the stack: forty-eight bytes below the return address, where it keeps `rbx`, `rbp` and
`r12` to `r15`, and below them the return addresses of `.LviewOpponents` and of `.LviewTally` under
it.

`rbx` is `s`, and `r12` the slot below which a lock is moved: `s − 1`, or 0 when no lock is. One
loop goes over the locks (`.LunlockLock`; `r13` is the index of the lock to read, `r14` that of
the lock to write, which is not above it; `r11` and `r10` are four times these). The index of the
block of a lock comes from `.LblockIndex` and that of its viable ancestor from `.LviableAncestor`,
and goes to `rbp`. For a lock to move, the ancestors of that block in the tree of the frame go to
`r15`, and a loop goes over the indices from the newest down (`.LunlockAncestor`; `rbp` is the
index): the ancestors of a block are on one chain, so the newest with few opponents is the
deepest. The root of the block at `rbp` (`.LunlockKeep`; `rcx` is the first quadword of the
block) or the root of `F` (`.LunlockF`) goes to `rax`, and the lock is written
(`.LunlockStore`). -/
def unlock (committee : Nat) : Program :=
  [ .label ".Lunlock"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.xor (.reg .r12) (.reg .r12))                 -- xorq %r12, %r12    ; before every slot
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx   ; ZF := none is moved
  , ins (.jcc .z ".LunlockStart")                      -- je .LunlockStart
  , ins (.test (.reg .rbx) (.reg .rbx))                -- testq %rbx, %rbx   ; ZF := the slot 0
  , ins (.jcc .z ".LunlockStart")                      -- je .LunlockStart
  , ins (.mov (.reg .r12) (.reg .rbx))                 -- movq %rbx, %r12
  , ins (.dec (.reg .r12))                             -- decq %r12          ; s − 1
  , .label ".LunlockStart"
  , ins (.xor (.reg .r13) (.reg .r13))                 -- xorq %r13, %r13    ; the lock 0 to read
  , ins (.xor (.reg .r14) (.reg .r14))                 -- xorq %r14, %r14    ; the lock 0 to write
  , .label ".LunlockLock"
  , ins (.cmp (.reg .r13) (.mem (at_ .rsi 8880)))      -- cmpq 8880(%rsi), %r13
                                                       --   CF := a lock is left
  , ins (.jcc .nc ".LunlockDone")                      -- jae .LunlockDone
  , ins (.mov (.reg .r11) (.reg .r13))                 -- movq %r13, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11    ; four quadwords each
  , ins (.cmp (.mem (at2_ .rsi .r11 8912)) (.reg .rbx)) -- cmpq %rbx, 8912(%rsi,%r11,8)
                                                       --   CF := (expiry < s)
  , ins (.jcc .c ".LunlockNext")                       -- jb .LunlockNext
  , ins (.mov (.reg .rdx) (.mem (at2_ .rsi .r11 8888))) -- movq 8888(%rsi,%r11,8), %rdx
                                                       --   the root of its block
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .rax)                  -- shlxq %rax, %rcx, %rcx ; its bit
  , ins (.test (.reg .rcx) (.mem (at_ .rsi 136)))      -- testq 136(%rsi), %rcx
                                                       --   ZF := not in the tree of the frame
  , ins (.jcc .z ".LunlockNext")                       -- je .LunlockNext
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , callTo ".LviableAncestor"                          -- call .LviableAncestor
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := there is none
  , ins (.jcc .z ".LunlockNext")                       -- je .LunlockNext
  , ins (.mov (.reg .rbp) (.reg .rax))                 -- movq %rax, %rbp    ; the block it is on
  , ins (.mov (.reg .r11) (.reg .r13))                 -- movq %r13, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11
  , ins (.cmp (.mem (at2_ .rsi .r11 8896)) (.reg .r12)) -- cmpq %r12, 8896(%rsi,%r11,8)
                                                       --   CF := its slot is before s − 1
  , ins (.jcc .nc ".LunlockKeep")                      -- jae .LunlockKeep
  , ins (.mov (.reg .r15) (.mem (entry_ .rsi .rbp)))   -- movq (%rsi,%rbp,8), %r15
                                                       --   the ancestors of the block
  , ins (.and (.reg .r15) (.mem (at_ .rsi 136)))       -- andq 136(%rsi), %r15
                                                       --   in the tree of the frame
  , ins (.mov (.reg .rbp) (.imm (.int64 16)))          -- movq $16, %rbp     ; above the newest
  , .label ".LunlockAncestor"
  , ins (.test (.reg .rbp) (.reg .rbp))                -- testq %rbp, %rbp   ; ZF := none is left
  , ins (.jcc .z ".LunlockF")                          -- je .LunlockF
  , ins (.dec (.reg .rbp))                             -- decq %rbp
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .rbp)                  -- shlxq %rbp, %rax, %rax ; its bit
  , ins (.test (.reg .r15) (.reg .rax))                -- testq %rax, %r15   ; ZF := not one of them
  , ins (.jcc .z ".LunlockAncestor")                   -- je .LunlockAncestor
  , ins (.mov (.reg .rdx) (.reg .rbp))                 -- movq %rbp, %rdx
  , callTo ".LviewOpponents"                           -- call .LviewOpponents
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax    ; twice its opponents
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat committee)))) -- movq $committee, %rcx
  , ins (.cmp (.reg .rax) (.reg .rcx))                 -- cmpq %rcx, %rax
                                                       --   CF := fewer than half
  , ins (.jcc .nc ".LunlockAncestor")                  -- jae .LunlockAncestor
  , .label ".LunlockKeep"
  , ins (.mov (.reg .rdx) (.reg .rbp))                 -- movq %rbp, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the block
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rax ; its root
  , jumpTo ".LunlockStore"                             -- jmp .LunlockStore
  , .label ".LunlockF"
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 784)))       -- movq 784(%rdi), %rax ; the root of F
  , .label ".LunlockStore"
  , ins (.mov (.reg .r11) (.reg .r13))                 -- movq %r13, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11
  , ins (.add (.reg .r11) (.reg .r11))                 -- addq %r11, %r11    ; the lock to read
  , ins (.mov (.reg .r10) (.reg .r14))                 -- movq %r14, %r10
  , ins (.add (.reg .r10) (.reg .r10))                 -- addq %r10, %r10
  , ins (.add (.reg .r10) (.reg .r10))                 -- addq %r10, %r10    ; the lock to write
  , ins (.mov (.mem (at2_ .rsi .r10 8888)) (.reg .rax)) -- movq %rax, 8888(%rsi,%r10,8)
                                                       --   its block
  , ins (.mov (.reg .rcx) (.mem (at2_ .rsi .r11 8896))) -- movq 8896(%rsi,%r11,8), %rcx
  , ins (.mov (.mem (at2_ .rsi .r10 8896)) (.reg .rcx)) -- movq %rcx, 8896(%rsi,%r10,8)
                                                       --   its slot
  , ins (.mov (.reg .rcx) (.mem (at2_ .rsi .r11 8904))) -- movq 8904(%rsi,%r11,8), %rcx
  , ins (.mov (.mem (at2_ .rsi .r10 8904)) (.reg .rcx)) -- movq %rcx, 8904(%rsi,%r10,8)
                                                       --   whether it is fast
  , ins (.mov (.reg .rcx) (.mem (at2_ .rsi .r11 8912))) -- movq 8912(%rsi,%r11,8), %rcx
  , ins (.mov (.mem (at2_ .rsi .r10 8912)) (.reg .rcx)) -- movq %rcx, 8912(%rsi,%r10,8)
                                                       --   its expiry
  , ins (.inc (.reg .r14))                             -- incq %r14          ; one lock more
  , .label ".LunlockNext"
  , ins (.inc (.reg .r13))                             -- incq %r13
  , jumpTo ".LunlockLock"                              -- jmp .LunlockLock
  , .label ".LunlockDone"
  , ins (.mov (.mem (at_ .rsi 8880)) (.reg .r14))      -- movq %r14, 8880(%rsi)
                                                       --   the number of locks
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret ]                                         -- ret

/-- **The walk to a head** (`.Lhead`): for a concrete state in `rdi`, the filled block table at
`rsi`, with a view table after it that has its flags, the index of a block in `rdx`, a set of blocks
in `rcx` and the slot `s` of a call in `r8`, `rax` gets the index of the block the walk from the
block of `rdx` through the blocks of the set ends at; for `blockCapacity` in `rdx` that is
`blockCapacity`. A step goes from a block to the best of its children that are in the set and
eligible, and the walk ends at a block with none; it takes at most as many steps as the tree of the
frame has blocks. The head score of a block is the number of the equivocators of the view
(`.LviewTally`) plus that of its supporters (`.LviewSupporters`). A child is eligible when the block
it is a child of is not a viable head, or it is a block of the tree of the frame of the slot `s`, or
twice its head score is above the number of the voters of the view. The best is the one with the
greatest head score, the smaller root for two of the same score. It writes `rcx`, `rdx` and `r8` to
`r11`, and no memory but the stack: eighty-eight bytes below the return address, where it keeps
`rbx`, `rbp` and `r12` to `r15` and five quadwords of its own, and below them the return address of
`.LviewTally` or of `.LviewSupporters`.

`rbx` is the block the walk is at, `r12` the set and `r13` the slot `s`. The five quadwords at
`rsp` are the voters, the equivocators, the steps that are left, the root of the best child so
far, and the root of the block the walk is at. One loop is the steps (`.LheadStep`), and in it
one goes over the blocks from the oldest on (`.LheadChild`; `r14` is the index, `rcx` the first
quadword of the block, `r11` its head score; `r15` is the best child so far, or `blockCapacity`,
and `rbp` its head score). A child is a block with a parent whose root is that of the block the
walk is at. An eligible one (`.LheadEligible`) becomes the best (`.LheadTake`) when it is the
first, has the greater score, or has the same score and the smaller root. -/
def head : Program :=
  [ .label ".Lhead"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.sub (.reg .rsp) (.imm (.int64 40)))          -- subq $40, %rsp
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; the block to start at
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; the set
  , ins (.mov (.reg .r13) (.reg .r8))                  -- movq %r8, %r13     ; s
  , ins (.cmp (.reg .rbx) (.imm (.int64 16)))          -- cmpq $16, %rbx     ; ZF := no block
  , ins (.jcc .z ".LheadDone")                         -- je .LheadDone
  , callTo ".LviewTally"                               -- call .LviewTally
  , ins (.mov (.mem (at_ .rsp 0)) (.reg .rax))         -- movq %rax, (%rsp)  ; the voters
  , ins (.mov (.mem (at_ .rsp 8)) (.reg .rdx))         -- movq %rdx, 8(%rsp) ; the equivocators
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 136)))       -- movq 136(%rsi), %rax
  , ins (.popcnt .rax (.reg .rax))                     -- popcntq %rax, %rax
  , ins (.mov (.mem (at_ .rsp 16)) (.reg .rax))        -- movq %rax, 16(%rsp)
                                                       --   a step for each block of the tree
  , .label ".LheadStep"
  , ins (.mov (.reg .rax) (.mem (at_ .rsp 16)))        -- movq 16(%rsp), %rax
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := no step is left
  , ins (.jcc .z ".LheadDone")                         -- je .LheadDone
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.mov (.mem (at_ .rsp 16)) (.reg .rax))        -- movq %rax, 16(%rsp) ; one step less
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the block
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rax
  , ins (.mov (.mem (at_ .rsp 32)) (.reg .rax))        -- movq %rax, 32(%rsp) ; its root
  , ins (.xor (.reg .r14) (.reg .r14))                 -- xorq %r14, %r14    ; the block 0
  , ins (.mov (.reg .r15) (.imm (.int64 16)))          -- movq $16, %r15     ; no child yet
  , .label ".LheadChild"
  , ins (.cmp (.reg .r14) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %r14
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LheadChosen")                      -- jae .LheadChosen
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .r14)                  -- shlxq %r14, %rax, %rax ; its bit
  , ins (.test (.reg .r12) (.reg .rax))                -- testq %rax, %r12   ; ZF := not in the set
  , ins (.jcc .z ".LheadNext")                         -- je .LheadNext
  , ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the block
  , ins (.cmp (.mem (at2_ .rdi .rcx 824)) (.imm (.int64 0))) -- cmpq $0, 824(%rdi,%rcx,8)
                                                       --   ZF := no parent
  , ins (.jcc .z ".LheadNext")                         -- je .LheadNext
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 832))) -- movq 832(%rdi,%rcx,8), %rax ; its parent
  , ins (.cmp (.reg .rax) (.mem (at_ .rsp 32)))        -- cmpq 32(%rsp), %rax ; ZF := a child
  , ins (.jcc .nz ".LheadNext")                        -- jne .LheadNext
  , callTo ".LviewSupporters"                          -- call .LviewSupporters
  , ins (.add (.reg .rax) (.mem (at_ .rsp 8)))         -- addq 8(%rsp), %rax
  , ins (.mov (.reg .r11) (.reg .rax))                 -- movq %rax, %r11    ; its head score
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .rbx)                  -- shlxq %rbx, %rax, %rax
  , ins (.test (.reg .rax) (.mem (at_ .rsi 144)))      -- testq 144(%rsi), %rax
                                                       --   ZF := its parent is no viable head
  , ins (.jcc .z ".LheadEligible")                     -- je .LheadEligible
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .r14)                  -- shlxq %r14, %rax, %rax
  , ins (.test (.reg .rax) (.mem (at_ .rsi 136)))      -- testq 136(%rsi), %rax
                                                       --   ZF := not in the tree of the frame
  , ins (.jcc .z ".LheadMajority")                     -- je .LheadMajority
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := its metadata
  , ins (.cmp (.mem (at2_ .rdi .rcx 6294192)) (.reg .r13)) -- cmpq %r13, 6294192(%rdi,%rcx,8)
                                                       --   ZF := of the slot s
  , ins (.jcc .z ".LheadEligible")                     -- je .LheadEligible
  , .label ".LheadMajority"
  , ins (.mov (.reg .rax) (.reg .r11))                 -- movq %r11, %rax
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax    ; twice its head score
  , ins (.cmp (.mem (at_ .rsp 0)) (.reg .rax))         -- cmpq %rax, (%rsp)
                                                       --   CF := above the voters
  , ins (.jcc .nc ".LheadNext")                        -- jae .LheadNext
  , .label ".LheadEligible"
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rax ; its root
  , ins (.cmp (.reg .r15) (.imm (.int64 16)))          -- cmpq $16, %r15     ; ZF := the first one
  , ins (.jcc .z ".LheadTake")                         -- je .LheadTake
  , ins (.cmp (.reg .r11) (.reg .rbp))                 -- cmpq %rbp, %r11    ; the two scores
  , ins (.jcc .c ".LheadNext")                         -- jb .LheadNext      ; the smaller score
  , ins (.jcc .nz ".LheadTake")                        -- jne .LheadTake     ; the greater score
  , ins (.cmp (.reg .rax) (.mem (at_ .rsp 24)))        -- cmpq 24(%rsp), %rax
                                                       --   CF := its root is the smaller one
  , ins (.jcc .nc ".LheadNext")                        -- jae .LheadNext
  , .label ".LheadTake"
  , ins (.mov (.reg .r15) (.reg .r14))                 -- movq %r14, %r15    ; this child
  , ins (.mov (.reg .rbp) (.reg .r11))                 -- movq %r11, %rbp    ; its head score
  , ins (.mov (.mem (at_ .rsp 24)) (.reg .rax))        -- movq %rax, 24(%rsp) ; its root
  , .label ".LheadNext"
  , ins (.inc (.reg .r14))                             -- incq %r14
  , jumpTo ".LheadChild"                               -- jmp .LheadChild
  , .label ".LheadChosen"
  , ins (.cmp (.reg .r15) (.imm (.int64 16)))          -- cmpq $16, %r15     ; ZF := no child
  , ins (.jcc .z ".LheadDone")                         -- je .LheadDone
  , ins (.mov (.reg .rbx) (.reg .r15))                 -- movq %r15, %rbx    ; the walk goes there
  , jumpTo ".LheadStep"                                -- jmp .LheadStep
  , .label ".LheadDone"
  , ins (.mov (.reg .rax) (.reg .rbx))                 -- movq %rbx, %rax
  , ins (.add (.reg .rsp) (.imm (.int64 40)))          -- addq $40, %rsp
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret ]                                         -- ret

/-- **The viable tree of the vote domain** (`.LvoteDomain`), for the parameter `Δ` of the AC: for a
concrete state in `rdi`, the filled block table at `rsi` and the slot `s` of a call in `rdx`, a slot
the checks of `slotCheck` let pass, `rax` gets the set of the blocks a walk to the head of a vote
goes through. The voter block tree is the blocks of the tree of the frame that were received before
the vote freeze `4Δ·s − Δ`, and those that are ancestors of a block of the tree of the frame of the
slot `s`. The vote domain is the voter block tree when it has a viable head, and the tree of the
frame when it has none. The set is the blocks of the vote domain that are ancestors of a viable head
of the vote domain. It writes `rcx`, `rdx`, `r8`, `r9` and `r11`, and nothing to memory.

`r8` is `s` and `r9` the vote freeze, or 0 in the slot 0, where the vote freeze is before every time
a block was received at. One loop goes over the blocks (`.LvoteDomainBlock`; `rcx` is the index,
`rdx` 117 times that, the first quadword of its metadata, `rax` its bit; `r11` is the voter block
tree). A block of the slot `s` adds itself and its ancestors, and one received at −∞, or at a time
before the vote freeze, adds itself (`.LvoteDomainStamp`, `.LvoteDomainTake`). The blocks outside
the tree of the frame are not left out here: the set is cut down to that tree at the end
(`.LvoteDomainHeads`), and no block of it has a descendant outside it. Then `r11` is the vote domain
and `r9` its viable heads, and a loop goes over the indices from 0 on (`.LvoteDomainHead`; `rcx` is
the index, `rdx` its bit), adds the ancestors of each viable head, and ends at the first index whose
bit is above `r9`. -/
def voteDomain (Δ : Nat) : Program :=
  [ .label ".LvoteDomain"
  , ins (.mov (.reg .r8) (.reg .rdx))                  -- movq %rdx, %r8     ; s
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; before every time
  , ins (.test (.reg .rdx) (.reg .rdx))                -- testq %rdx, %rdx   ; ZF := the slot 0
  , ins (.jcc .z ".LvoteDomainStart")                  -- je .LvoteDomainStart
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .r9 (.reg .rax))                   -- mulxq %rax, %r9, %rcx ; r9 := Δ·s
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9      ; 4Δ·s
  , ins (.sub (.reg .r9) (.reg .rax))                  -- subq %rax, %r9     ; the vote freeze
  , .label ".LvoteDomainStart"
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11    ; the empty set
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the block 0
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , .label ".LvoteDomainBlock"
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %rcx
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LvoteDomainHeads")                 -- jae .LvoteDomainHeads
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .rax (.reg .rax) .rcx)                  -- shlxq %rcx, %rax, %rax ; its bit
  , ins (.cmp (.mem (at2_ .rdi .rdx 6294192)) (.reg .r8)) -- cmpq %r8, 6294192(%rdi,%rdx,8)
                                                       --   ZF := of the slot s
  , ins (.jcc .nz ".LvoteDomainStamp")                 -- jne .LvoteDomainStamp
  , ins (.or (.reg .r11) (.mem (entry_ .rsi .rcx)))    -- orq (%rsi,%rcx,8), %r11
                                                       --   the block and its ancestors
  , .label ".LvoteDomainStamp"
  , ins (.cmp (.mem (at2_ .rdi .rdx 6295112)) (.imm (.int64 0))) -- cmpq $0, 6295112(%rdi,%rdx,8)
                                                       --   ZF := received at −∞
  , ins (.jcc .z ".LvoteDomainTake")                   -- je .LvoteDomainTake
  , ins (.cmp (.mem (at2_ .rdi .rdx 6295112)) (.imm (.int64 1))) -- cmpq $1, 6295112(%rdi,%rdx,8)
                                                       --   ZF := a finite time
  , ins (.jcc .nz ".LvoteDomainNext")                  -- jne .LvoteDomainNext
  , ins (.cmp (.mem (at2_ .rdi .rdx 6295120)) (.reg .r9)) -- cmpq %r9, 6295120(%rdi,%rdx,8)
                                                       --   CF := received before the vote freeze
  , ins (.jcc .nc ".LvoteDomainNext")                  -- jae .LvoteDomainNext
  , .label ".LvoteDomainTake"
  , ins (.or (.reg .r11) (.reg .rax))                  -- orq %rax, %r11     ; the block
  , .label ".LvoteDomainNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .rdx) (.imm (.int64 117)))         -- addq $117, %rdx
  , jumpTo ".LvoteDomainBlock"                         -- jmp .LvoteDomainBlock
  , .label ".LvoteDomainHeads"
  , ins (.and (.reg .r11) (.mem (at_ .rsi 136)))       -- andq 136(%rsi), %r11
                                                       --   the voter block tree
  , ins (.test (.reg .r11) (.mem (at_ .rsi 144)))      -- testq 144(%rsi), %r11
                                                       --   ZF := it has no viable head
  , ins (.jcc .nz ".LvoteDomainViable")                -- jne .LvoteDomainViable
  , ins (.mov (.reg .r11) (.mem (at_ .rsi 136)))       -- movq 136(%rsi), %r11
                                                       --   the tree of the frame
  , .label ".LvoteDomainViable"
  , ins (.mov (.reg .r9) (.reg .r11))                  -- movq %r11, %r9
  , ins (.and (.reg .r9) (.mem (at_ .rsi 144)))        -- andq 144(%rsi), %r9 ; its viable heads
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; the empty set
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the index 0
  , .label ".LvoteDomainHead"
  , ins (.mov (.reg .rdx) (.imm (.int64 1)))           -- movq $1, %rdx
  , ins (.shlx .rdx (.reg .rdx) .rcx)                  -- shlxq %rcx, %rdx, %rdx ; its bit
  , ins (.cmp (.reg .r9) (.reg .rdx))                  -- cmpq %rdx, %r9
                                                       --   CF := no viable head is left
  , ins (.jcc .c ".LvoteDomainDone")                   -- jb .LvoteDomainDone
  , ins (.test (.reg .r9) (.reg .rdx))                 -- testq %rdx, %r9    ; ZF := no viable head
  , ins (.jcc .z ".LvoteDomainHeadNext")               -- je .LvoteDomainHeadNext
  , ins (.or (.reg .rax) (.mem (entry_ .rsi .rcx)))    -- orq (%rsi,%rcx,8), %rax
                                                       --   the viable head and its ancestors
  , .label ".LvoteDomainHeadNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , jumpTo ".LvoteDomainHead"                          -- jmp .LvoteDomainHead
  , .label ".LvoteDomainDone"
  , ins (.and (.reg .rax) (.reg .r11))                 -- andq %r11, %rax    ; in the vote domain
  , ins .ret ]                                         -- ret

/-- **A new fast lock** (`.LfastLock`), for the parameters `k` and `c` of the AC, where `c` fits in
a quadword: for a concrete state in `rdi`, the filled block table at `rsi`, with the lock table of
the call, which has the live locks alone (`.Lunlock`), the index of a block of the tree of the frame
in `rdx` and a slot `u` in `rcx`, `s` or `s − 1` for the slot `s` of the call, the lock table gets a
fast lock of the slot `u` on the viable ancestor of the block, after the others (`.LlockAdd`). Its
expiry is `c` slots after the latest expiry of the fast locks of a slot before `u`, or after `u`
when there is none, and at most `u + k`. It writes `rax`, `rcx`, `rdx` and `r8` to `r11`, and no
memory but the lock table and the stack `.LlockAdd` uses.

The latest expiry starts at `u`, which no live lock expires before (`.LfastLockExpiry`; `rcx` is
four times the index of the lock, `r9` four times their number, `r8` the latest expiry and `r10` is
`u`). Then `r9` becomes the expiry of the new lock: a sum that does not fit in a quadword is above
`u + k`. -/
def fastLock (k c : Nat) : Program :=
  [ .label ".LfastLock"
  , ins (.mov (.reg .r10) (.reg .rcx))                 -- movq %rcx, %r10    ; u
  , ins (.mov (.reg .r8) (.reg .rcx))                  -- movq %rcx, %r8     ; none expires before u
  , ins (.mov (.reg .r9) (.mem (at_ .rsi 8880)))       -- movq 8880(%rsi), %r9
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9
  , ins (.add (.reg .r9) (.reg .r9))                   -- addq %r9, %r9      ; four quadwords each
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the lock 0
  , .label ".LfastLockExpiry"
  , ins (.cmp (.reg .rcx) (.reg .r9))                  -- cmpq %r9, %rcx     ; CF := a lock is left
  , ins (.jcc .nc ".LfastLockBound")                   -- jae .LfastLockBound
  , ins (.cmp (.mem (at2_ .rsi .rcx 8904)) (.imm (.int64 0))) -- cmpq $0, 8904(%rsi,%rcx,8)
                                                       --   ZF := not fast
  , ins (.jcc .z ".LfastLockNext")                     -- je .LfastLockNext
  , ins (.cmp (.mem (at2_ .rsi .rcx 8896)) (.reg .r10)) -- cmpq %r10, 8896(%rsi,%rcx,8)
                                                       --   CF := of a slot before u
  , ins (.jcc .nc ".LfastLockNext")                    -- jae .LfastLockNext
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8912))) -- movq 8912(%rsi,%rcx,8), %rax ; its expiry
  , ins (.cmp (.reg .r8) (.reg .rax))                  -- cmpq %rax, %r8     ; CF := a later one
  , ins (.jcc .nc ".LfastLockNext")                    -- jae .LfastLockNext
  , ins (.mov (.reg .r8) (.reg .rax))                  -- movq %rax, %r8
  , .label ".LfastLockNext"
  , ins (.add (.reg .rcx) (.imm (.int64 4)))           -- addq $4, %rcx      ; the next lock
  , jumpTo ".LfastLockExpiry"                          -- jmp .LfastLockExpiry
  , .label ".LfastLockBound"
  , ins (.lea .r9 (at_ .r10 (.ofNat k)))               -- leaq k(%r10), %r9  ; u + k
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat c))))  -- movq $c, %rax
  , ins (.add (.reg .r8) (.reg .rax))                  -- addq %rax, %r8     ; c slots after
  , ins (.jcc .c ".LfastLockAdd")                      -- jb .LfastLockAdd   ; above u + k
  , ins (.cmp (.reg .r8) (.reg .r9))                   -- cmpq %r9, %r8      ; CF := below u + k
  , ins (.jcc .nc ".LfastLockAdd")                     -- jae .LfastLockAdd
  , ins (.mov (.reg .r9) (.reg .r8))                   -- movq %r8, %r9
  , .label ".LfastLockAdd"
  , ins (.mov (.reg .rcx) (.reg .r10))                 -- movq %r10, %rcx
  , ins (.mov (.reg .r8) (.imm (.int64 1)))            -- movq $1, %r8       ; fast
  , jumpTo ".LlockAdd" ]                               -- jmp .LlockAdd      ; returns to the caller

/-- **The optimistic confirmation** (`.Loptimistic`), for the parameter `Δ` of the AC, the number
`n` of validators and the parameter `committeeSize`, `committee`, which fits in a quadword, with the
switch `on`: for a concrete state in `rdi` whose current slot is the slot `s` of a call, with at
most `voteCapacity` votes in the pool of that slot, the filled block table at `rsi`, with the lock
table of the call, `s` in `rdx`, a slot the checks of `slotCheck` let pass, and the time `t` of the
call in `rcx`. Nothing is written but registers and the stack when the switch is off, the node has
not joined (`.Ljoined`), the slot is 0, `t` is not before `4Δ·s + 2Δ`, or no block is selected. A
block is selected when it is in the tree of the frame, at least three quarters of `committee` are
validators with a vote in the pool of the slot `s` whose head has it as an ancestor, and the highest
live lock does not veto it (`.Lunvetoed`); of the selected blocks the deepest counts (`.Ldeepest`).
Then the locks of the lock table become the live locks at the slot `s` (`.Lunlock`), with a new fast
lock of the slot `s` on the block after them (`.LfastLock`), and `latest_confirmed` of the concrete
state moves to the block (`.LupdateLatest`). The lock table needs room for the new lock. It writes
`rax`, `rcx`, `rdx` and `r8` to `r11`, and no memory but the lock table, `latest_confirmed` and the
stack: one hundred and seventy-six bytes below the return address, where it keeps `rbx`, `rbp` and
`r12` to `r15` and sixteen quadwords of its own, and below them what `.Lunlock` uses.

The tree of the frame is the blocks `F` is an ancestor of, so a block that has a block of that tree
as an ancestor is in it. That is why the head of a vote needs no test of its own.

`rbx` is `s`, which `.Ljoined` leaves in `rdx` for the product. The sixteen quadwords at `rsp` get,
for each vote of the pool, the index of the block of its head, and `blockCapacity`, whose entry of
the block table is the empty set, when the concrete state has no such block or the `val` of the vote
is not below `n` (`.LoptimisticVote`; `r14` is the index of the vote and `r15` three times that).
`r13` is the set of the blocks no lock vetoes. One loop goes over the blocks (`.LoptimisticBlock`;
`r14` is the index, `r10` its bit, `r15` the set of the selected blocks), and for a block one over
the votes (`.LoptimisticCount`; `rcx` is the index, `r8` three times that, `r9` the `val`, `r11` the
number of voters): a vote whose head has the block as an ancestor counts when no vote before it of
the same validator does (`.LoptimisticEarlier`; `rdx` is the index, `rax` three times that, `r12`
the block of its head). The threshold on the voters is `⌈3·committee / 4⌉`. After the selection
`r14` is the block. -/
def optimistic (Δ n committee : Nat) (on : Bool) : Program :=
  [ .label ".Loptimistic" ] ++
  (if on then
  [ ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.sub (.reg .rsp) (.imm (.int64 128)))         -- subq $128, %rsp
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; t
  , callTo ".Ljoined"                                  -- call .Ljoined
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := not joined
  , ins (.jcc .z ".LoptimisticOut")                    -- je .LoptimisticOut
  , ins (.test (.reg .rbx) (.reg .rbx))                -- testq %rbx, %rbx   ; ZF := the slot 0
  , ins (.jcc .z ".LoptimisticOut")                    -- je .LoptimisticOut
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .rdx (.reg .rax))                  -- mulxq %rax, %rdx, %rcx ; rdx := Δ·s
  , ins (.add (.reg .rdx) (.reg .rdx))                 -- addq %rdx, %rdx
  , ins (.add (.reg .rdx) (.reg .rax))                 -- addq %rax, %rdx
  , ins (.add (.reg .rdx) (.reg .rdx))                 -- addq %rdx, %rdx    ; 4Δ·s + 2Δ
  , ins (.cmp (.reg .r12) (.reg .rdx))                 -- cmpq %rdx, %r12    ; CF := t is before it
  , ins (.jcc .nc ".LoptimisticOut")                   -- jae .LoptimisticOut
  , ins (.xor (.reg .r14) (.reg .r14))                 -- xorq %r14, %r14    ; the vote 0
  , ins (.xor (.reg .r15) (.reg .r15))                 -- xorq %r15, %r15
  , .label ".LoptimisticVote"
  , ins (.cmp (.reg .r14) (.mem (at_ .rdi 6309832)))   -- cmpq 6309832(%rdi), %r14
                                                       --   CF := a vote is left
  , ins (.jcc .nc ".LoptimisticLock")                  -- jae .LoptimisticLock
  , ins (.mov (.reg .rax) (.imm (.int64 16)))          -- movq $16, %rax     ; no block
  , ins (.mov (.reg .rcx) (.mem (at2_ .rdi .r15 6309840))) -- movq 6309840(%rdi,%r15,8), %rcx ; val
  , ins (.mov (.reg .rdx) (.imm (.int64 (.ofNat n))))  -- movq $n, %rdx
  , ins (.cmp (.reg .rcx) (.reg .rdx))                 -- cmpq %rdx, %rcx    ; CF := (val < n)
  , ins (.jcc .nc ".LoptimisticHead")                  -- jae .LoptimisticHead
  , ins (.mov (.reg .rdx) (.mem (at2_ .rdi .r15 6309848))) -- movq 6309848(%rdi,%r15,8), %rdx ; head
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , .label ".LoptimisticHead"
  , ins (.mov (.mem (entry_ .rsp .r14)) (.reg .rax))   -- movq %rax, (%rsp,%r14,8)
                                                       --   the block of its head
  , ins (.inc (.reg .r14))                             -- incq %r14
  , ins (.add (.reg .r15) (.imm (.int64 3)))           -- addq $3, %r15      ; three quadwords each
  , jumpTo ".LoptimisticVote"                          -- jmp .LoptimisticVote
  , .label ".LoptimisticLock"
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx    ; s
  , callTo ".Lunvetoed"                                -- call .Lunvetoed
  , ins (.mov (.reg .r13) (.reg .rax))                 -- movq %rax, %r13    ; the blocks to test
  , ins (.xor (.reg .r14) (.reg .r14))                 -- xorq %r14, %r14    ; the block 0
  , ins (.xor (.reg .r15) (.reg .r15))                 -- xorq %r15, %r15    ; the empty set
  , .label ".LoptimisticBlock"
  , ins (.cmp (.reg .r14) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %r14
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LoptimisticChosen")                -- jae .LoptimisticChosen
  , ins (.mov (.reg .r10) (.imm (.int64 1)))           -- movq $1, %r10
  , ins (.shlx .r10 (.reg .r10) .r14)                  -- shlxq %r14, %r10, %r10 ; its bit
  , ins (.test (.reg .r13) (.reg .r10))                -- testq %r10, %r13   ; ZF := not one of them
  , ins (.jcc .z ".LoptimisticNext")                   -- je .LoptimisticNext
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11    ; no voter yet
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the vote 0
  , ins (.xor (.reg .r8) (.reg .r8))                   -- xorq %r8, %r8
  , .label ".LoptimisticCount"
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 6309832)))   -- cmpq 6309832(%rdi), %rcx
                                                       --   CF := a vote is left
  , ins (.jcc .nc ".LoptimisticTest")                  -- jae .LoptimisticTest
  , ins (.mov (.reg .rax) (.mem (entry_ .rsp .rcx)))   -- movq (%rsp,%rcx,8), %rax
                                                       --   the block of its head
  , ins (.test (.reg .r10) (.mem (entry_ .rsi .rax)))  -- testq (%rsi,%rax,8), %r10
                                                       --   ZF := the block is no ancestor of it
  , ins (.jcc .z ".LoptimisticCountNext")              -- je .LoptimisticCountNext
  , ins (.mov (.reg .r9) (.mem (at2_ .rdi .r8 6309840))) -- movq 6309840(%rdi,%r8,8), %r9 ; val
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx    ; the vote 0
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , .label ".LoptimisticEarlier"
  , ins (.cmp (.reg .rdx) (.reg .rcx))                 -- cmpq %rcx, %rdx    ; CF := one before it
  , ins (.jcc .nc ".LoptimisticVoter")                 -- jae .LoptimisticVoter
  , ins (.cmp (.mem (at2_ .rdi .rax 6309840)) (.reg .r9)) -- cmpq %r9, 6309840(%rdi,%rax,8)
                                                       --   ZF := its validator
  , ins (.jcc .nz ".LoptimisticEarlierNext")           -- jne .LoptimisticEarlierNext
  , ins (.mov (.reg .r12) (.mem (entry_ .rsp .rdx)))   -- movq (%rsp,%rdx,8), %r12
  , ins (.test (.reg .r10) (.mem (entry_ .rsi .r12)))  -- testq (%rsi,%r12,8), %r10
                                                       --   ZF := that vote does not count
  , ins (.jcc .nz ".LoptimisticCountNext")             -- jne .LoptimisticCountNext
  , .label ".LoptimisticEarlierNext"
  , ins (.inc (.reg .rdx))                             -- incq %rdx
  , ins (.add (.reg .rax) (.imm (.int64 3)))           -- addq $3, %rax
  , jumpTo ".LoptimisticEarlier"                       -- jmp .LoptimisticEarlier
  , .label ".LoptimisticVoter"
  , ins (.inc (.reg .r11))                             -- incq %r11          ; a voter
  , .label ".LoptimisticCountNext"
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.add (.reg .r8) (.imm (.int64 3)))            -- addq $3, %r8
  , jumpTo ".LoptimisticCount"                         -- jmp .LoptimisticCount
  , .label ".LoptimisticTest"
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat ((3 * committee + 3) / 4)))))
                                                       -- movq $⌈3·committee / 4⌉, %rax
  , ins (.cmp (.reg .r11) (.reg .rax))                 -- cmpq %rax, %r11    ; CF := too few voters
  , ins (.jcc .c ".LoptimisticNext")                   -- jb .LoptimisticNext
  , ins (.or (.reg .r15) (.reg .r10))                  -- orq %r10, %r15     ; a selected block
  , .label ".LoptimisticNext"
  , ins (.inc (.reg .r14))                             -- incq %r14
  , jumpTo ".LoptimisticBlock"                         -- jmp .LoptimisticBlock
  , .label ".LoptimisticChosen"
  , ins (.mov (.reg .rdx) (.reg .r15))                 -- movq %r15, %rdx
  , callTo ".Ldeepest"                                 -- call .Ldeepest
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := none selected
  , ins (.jcc .z ".LoptimisticOut")                    -- je .LoptimisticOut
  , ins (.mov (.reg .r14) (.reg .rax))                 -- movq %rax, %r14    ; the block
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx    ; s
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; no lock is moved
  , callTo ".Lunlock"                                  -- call .Lunlock      ; the live locks
  , ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbx))                 -- movq %rbx, %rcx
  , callTo ".LfastLock"                                -- call .LfastLock    ; a fast lock on it
  , ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx
  , callTo ".LupdateLatest"                            -- call .LupdateLatest
  , .label ".LoptimisticOut"
  , ins (.add (.reg .rsp) (.imm (.int64 128)))         -- addq $128, %rsp
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx)) ]                           -- popq %rbx
  else []) ++
  [ ins .ret ]                                         -- ret

/-- **The voting transition** (`.LtryVote`), for the parameter `Δ` of the AC: for a concrete state
in `rdi` whose current slot is the slot `s` of a call, the filled block table at `rsi`, with the
lock table of the call, `s` in `rdx`, a slot the checks of `slotCheck` let pass, the time `t` of the
call in `rcx`, the validator `self` in `r8`, below the number of validators, and its vote permission
of the slot in `r9`, where every quadword but 0 is a permission. `rax` gets 2 when the node votes,
with the root of the head it votes for in `rdx`; 1 when it emits no vote; and 0 when its vote does
not fit in the pool of the slot `s`, and the call is to be rejected: the concrete state and the lock
table are then as the transition left them.

Nothing is written but registers, the view table and the stack when the node has not joined
(`.Ljoined`), has voted in the slot `s`, or `t` is after `4Δ·s + Δ`. Else the view table gets the
merged view (`.LpoolView` at the vote freeze `4Δ·s − Δ`, `.LviewDeclared`, `.LviewSeal`), the locks
of the lock table are unlocked against it in a slot after 0 (`.Lunlock`), and the walk from the
anchor (`.Lanchor`) through the viable tree of the vote domain (`.LvoteDomain`) ends at a head
(`.Lhead`). Before `4Δ·s + Δ` the locks go back to what they were, and nothing more happens, in the
slot 0 and when the head is not of the slot `s`. Else `voted_slot` becomes `s`, and with the
permission the vote for the head enters the pool of the slot `s` (`.LadmitVote`) and the optimistic
confirmation runs (`.Loptimistic`). It writes `rcx` and `r8` to `r11`, and no memory but these parts
of the concrete state, the tables and the stack: six hundred and thirty-two bytes below the return
address, where it keeps `rbx`, `rbp` and `r12` to `r15` and a copy of the lock table, and below them
what `.Loptimistic` uses.

`rbx` is `s`, `r12` is `t`, `r13` is `self`, `r14` the permission and `rbp` the time `4Δ·s + Δ`;
`r15` is the index of the anchor, then that of the head, and then the root of the head. The copy of
the lock table is at `rsp` (`.LtryVoteCopy`, `.LtryVoteRestore`; `rcx` is the quadword). -/
def tryVote (Δ : Nat) : Program :=
  [ .label ".LtryVote"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.sub (.reg .rsp) (.imm (.int64 584)))         -- subq $584, %rsp
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .r12) (.reg .rcx))                 -- movq %rcx, %r12    ; t
  , ins (.mov (.reg .r13) (.reg .r8))                  -- movq %r8, %r13     ; self
  , ins (.mov (.reg .r14) (.reg .r9))                  -- movq %r9, %r14     ; the permission
  , callTo ".Ljoined"                                  -- call .Ljoined
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := not joined
  , ins (.jcc .z ".LtryVoteNone")                      -- je .LtryVoteNone
  , ins (.cmp (.mem (at_ .rdi 6310880)) (.imm (.int64 0))) -- cmpq $0, 6310880(%rdi)
                                                       --   ZF := no voted_slot
  , ins (.jcc .z ".LtryVoteTime")                      -- je .LtryVoteTime
  , ins (.cmp (.mem (at_ .rdi 6310888)) (.reg .rbx))   -- cmpq %rbx, 6310888(%rdi)
                                                       --   ZF := it has voted in the slot
  , ins (.jcc .z ".LtryVoteNone")                      -- je .LtryVoteNone
  , .label ".LtryVoteTime"
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .rbp (.reg .rax))                  -- mulxq %rax, %rbp, %rcx ; rbp := Δ·s
  , ins (.add (.reg .rbp) (.reg .rbp))                 -- addq %rbp, %rbp
  , ins (.add (.reg .rbp) (.reg .rbp))                 -- addq %rbp, %rbp    ; 4Δ·s
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , ins (.sub (.reg .rcx) (.reg .rax))                 -- subq %rax, %rcx    ; the vote freeze
  , ins (.add (.reg .rbp) (.reg .rax))                 -- addq %rax, %rbp    ; 4Δ·s + Δ
  , ins (.cmp (.reg .rbp) (.reg .r12))                 -- cmpq %r12, %rbp    ; CF := t is after it
  , ins (.jcc .c ".LtryVoteNone")                      -- jb .LtryVoteNone
  , ins (.mov (.reg .r8) (.reg .rcx))                  -- movq %rcx, %r8     ; both times
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9      ; and neither is +∞
  , callTo ".LpoolView"                                -- call .LpoolView
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".LviewDeclared"                            -- call .LviewDeclared
  , callTo ".LviewSeal"                                -- call .LviewSeal    ; the merged view
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the quadword 0
  , .label ".LtryVoteCopy"
  , ins (.mov (.reg .rax) (.mem (at2_ .rsi .rcx 8880))) -- movq 8880(%rsi,%rcx,8), %rax
  , ins (.mov (.mem (entry_ .rsp .rcx)) (.reg .rax))   -- movq %rax, (%rsp,%rcx,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 73)))          -- cmpq $73, %rcx     ; CF := one is left
  , ins (.jcc .c ".LtryVoteCopy")                      -- jb .LtryVoteCopy
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.test (.reg .rbx) (.reg .rbx))                -- testq %rbx, %rbx   ; ZF := the slot 0
  , ins (.jcc .z ".LtryVoteWalk")                      -- je .LtryVoteWalk
  , callTo ".Lunlock"                                  -- call .Lunlock      ; rcx is 73: moved too
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , .label ".LtryVoteWalk"
  , callTo ".Lanchor"                                  -- call .Lanchor
  , ins (.mov (.reg .r15) (.reg .rax))                 -- movq %rax, %r15    ; the anchor
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".LvoteDomain"                              -- call .LvoteDomain
  , ins (.mov (.reg .rdx) (.reg .r15))                 -- movq %r15, %rdx
  , ins (.mov (.reg .rcx) (.reg .rax))                 -- movq %rax, %rcx
  , ins (.mov (.reg .r8) (.reg .rbx))                  -- movq %rbx, %r8
  , callTo ".Lhead"                                    -- call .Lhead
  , ins (.mov (.reg .r15) (.reg .rax))                 -- movq %rax, %r15    ; the head
  , ins (.cmp (.reg .r12) (.reg .rbp))                 -- cmpq %rbp, %r12    ; CF := t is before it
  , ins (.jcc .nc ".LtryVoteCast")                     -- jae .LtryVoteCast
  , ins (.test (.reg .rbx) (.reg .rbx))                -- testq %rbx, %rbx   ; ZF := the slot 0
  , ins (.jcc .z ".LtryVoteBack")                      -- je .LtryVoteBack
  , ins (.mov (.reg .rdx) (.reg .r15))                 -- movq %r15, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 117)))         -- movq $117, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := its metadata
  , ins (.cmp (.mem (at2_ .rdi .rcx 6294192)) (.reg .rbx)) -- cmpq %rbx, 6294192(%rdi,%rcx,8)
                                                       --   ZF := of the slot s
  , ins (.jcc .z ".LtryVoteCast")                      -- je .LtryVoteCast
  , .label ".LtryVoteBack"
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; the quadword 0
  , .label ".LtryVoteRestore"
  , ins (.mov (.reg .rax) (.mem (entry_ .rsp .rcx)))   -- movq (%rsp,%rcx,8), %rax
  , ins (.mov (.mem (at2_ .rsi .rcx 8880)) (.reg .rax)) -- movq %rax, 8880(%rsi,%rcx,8)
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.imm (.int64 73)))          -- cmpq $73, %rcx     ; CF := one is left
  , ins (.jcc .c ".LtryVoteRestore")                   -- jb .LtryVoteRestore
  , jumpTo ".LtryVoteNone"                             -- jmp .LtryVoteNone
  , .label ".LtryVoteCast"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .rdi 6310880)) (.reg .rax))   -- movq %rax, 6310880(%rdi)
  , ins (.mov (.mem (at_ .rdi 6310888)) (.reg .rbx))   -- movq %rbx, 6310888(%rdi) ; voted_slot := s
  , ins (.test (.reg .r14) (.reg .r14))                -- testq %r14, %r14   ; ZF := no permission
  , ins (.jcc .z ".LtryVoteNone")                      -- je .LtryVoteNone
  , ins (.mov (.reg .rdx) (.reg .r15))                 -- movq %r15, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the head
  , ins (.mov (.reg .r15) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %r15 ; its root
  , ins (.mov (.reg .rdx) (.reg .r13))                 -- movq %r13, %rdx
  , ins (.mov (.reg .rcx) (.reg .r15))                 -- movq %r15, %rcx
  , ins (.mov (.reg .r8) (.reg .r12))                  -- movq %r12, %r8
  , ins (.mov (.reg .r9) (.reg .rbx))                  -- movq %rbx, %r9
  , callTo ".LadmitVote"                               -- call .LadmitVote
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := no room
  , ins (.jcc .z ".LtryVoteOut")                       -- je .LtryVoteOut
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.reg .r12))                 -- movq %r12, %rcx
  , callTo ".Loptimistic"                              -- call .Loptimistic
  , ins (.mov (.reg .rax) (.imm (.int64 2)))           -- movq $2, %rax      ; a vote
  , ins (.mov (.reg .rdx) (.reg .r15))                 -- movq %r15, %rdx    ; for this root
  , jumpTo ".LtryVoteOut"                              -- jmp .LtryVoteOut
  , .label ".LtryVoteNone"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax      ; no vote
  , .label ".LtryVoteOut"
  , ins (.add (.reg .rsp) (.imm (.int64 584)))         -- addq $584, %rsp
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret ]                                         -- ret

/-- **The confirmation update** (`.Lconfirmation`) of the slot `s − 1`, for the parameters `Δ` and
`k` of the AC, with `k` at least 2 and at most `lockWindowLimit`, the genesis root `g` and the
parameter `committeeSize`, `committee`, which fits in a quadword: for a concrete state in `rdi`
whose current slot is the slot `s` of a call, after 0, the filled block table at `rsi`, with the
lock table of the call, and `s` in `rdx`, a slot the checks of `slotCheck` let pass. The view table
gets the view of the update: all the votes of the pool of the slot `s − 1`, with those resolved
before `4Δ·(s − 1) + 2Δ` as support (`.LpoolView`, `.LviewSeal`). The confirmation score of a block
is the number of its supporters in it (`.LviewSupporters`). The result is the deepest block of the
tree of the frame whose score is a strict majority of the voters of the view (`.LviewTally`);
`saved` of the slot `s − 1` becomes its root, or none when there is none, and then nothing more
happens.

Else `latest_confirmed` moves to the result (`.LupdateLatest`) when the highest live lock does not
veto it (`.Lunvetoed`), and the locks of the lock table become the live locks at the slot `s`
(`.Lunlock`), with up to two new ones of the slot `s − 1` after them, on blocks of the chain of the
result in the tree of the frame, other than genesis, that the highest live lock does not veto: a
fast lock on the deepest one with half of `committee` or more as its score (`.LfastLock`), and a
lock that is not fast, which expires `k` slots after the slot `s − 1`, on the deepest one that is
an ancestor of `saved` of each of the slots `s − k` to `s − 2` (`.LlockAdd`), each when there is
one. The lock table needs room for them. It writes `rax`, `rcx`, `rdx` and `r8` to `r11`, and no
memory but the last place of `saved`, `latest_confirmed`, the tables and the stack: forty-eight
bytes below the return address, where it keeps `rbx`, `rbp` and `r12` to `r15`, and below them what
`.Lunlock` uses.

`rbx` is `s`, and `s − 1` once the live locks are there; `rbp` is the number of voters. One loop
goes over the blocks (`.LconfirmationBlock`; `r13` is the index) and gives the set of those with a
majority in `r14` and of those with half of `committee` in `r15`. Then `r13` is the result, and
`r12` the set of the blocks no lock vetoes, cut down to the chain of the result without genesis
(`.LconfirmationChain`). One loop goes over the places of `saved` from that of the slot `s − k` on
(`.LconfirmationSaved`; `rbp` is twice the place) and cuts that set down, in `r14`, to the
ancestors of each. A block of the tree of the frame is an ancestor of blocks of that tree alone, so
the blocks of `saved` need no test of their own. The result is in that tree too: the supporters of
a block outside it are supporters of `F`, and `.Ldeepest` counts the ancestors in the tree. Every
new lock is live: `k` and `c` are at least 2. -/
def confirmation (Δ k g committee : Nat) : Program :=
  [ .label ".Lconfirmation"
  , ins (.push (.reg .rbx))                            -- pushq %rbx
  , ins (.push (.reg .rbp))                            -- pushq %rbp
  , ins (.push (.reg .r12))                            -- pushq %r12
  , ins (.push (.reg .r13))                            -- pushq %r13
  , ins (.push (.reg .r14))                            -- pushq %r14
  , ins (.push (.reg .r15))                            -- pushq %r15
  , ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rax
  , ins (.mulx .rcx .r8 (.reg .rax))                   -- mulxq %rax, %r8, %rcx ; r8 := Δ·s
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8
  , ins (.sub (.reg .r8) (.reg .rax))                  -- subq %rax, %r8
  , ins (.add (.reg .r8) (.reg .r8))                   -- addq %r8, %r8      ; 4Δ·(s − 1) + 2Δ
  , ins (.mov (.reg .r9) (.imm (.int64 1)))            -- movq $1, %r9       ; every vote counts
  , callTo ".LpoolView"                                -- call .LpoolView
  , callTo ".LviewSeal"                                -- call .LviewSeal
  , callTo ".LviewTally"                               -- call .LviewTally
  , ins (.mov (.reg .rbp) (.reg .rax))                 -- movq %rax, %rbp    ; the voters
  , ins (.xor (.reg .r13) (.reg .r13))                 -- xorq %r13, %r13    ; the block 0
  , ins (.xor (.reg .r14) (.reg .r14))                 -- xorq %r14, %r14    ; the empty set
  , ins (.xor (.reg .r15) (.reg .r15))                 -- xorq %r15, %r15    ; the empty set
  , .label ".LconfirmationBlock"
  , ins (.cmp (.reg .r13) (.mem (at_ .rdi 776)))       -- cmpq 776(%rdi), %r13
                                                       --   CF := a block is left
  , ins (.jcc .nc ".LconfirmationResult")              -- jae .LconfirmationResult
  , ins (.mov (.reg .rdx) (.reg .r13))                 -- movq %r13, %rdx
  , callTo ".LviewSupporters"                          -- call .LviewSupporters
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax    ; twice its score
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .r13)                  -- shlxq %r13, %rcx, %rcx ; its bit
  , ins (.cmp (.reg .rbp) (.reg .rax))                 -- cmpq %rax, %rbp    ; CF := a majority
  , ins (.jcc .nc ".LconfirmationHalf")                -- jae .LconfirmationHalf
  , ins (.or (.reg .r14) (.reg .rcx))                  -- orq %rcx, %r14
  , .label ".LconfirmationHalf"
  , ins (.mov (.reg .rdx) (.imm (.int64 (.ofNat committee)))) -- movq $committee, %rdx
  , ins (.cmp (.reg .rax) (.reg .rdx))                 -- cmpq %rdx, %rax    ; CF := below half
  , ins (.jcc .c ".LconfirmationNext")                 -- jb .LconfirmationNext
  , ins (.or (.reg .r15) (.reg .rcx))                  -- orq %rcx, %r15
  , .label ".LconfirmationNext"
  , ins (.inc (.reg .r13))                             -- incq %r13
  , jumpTo ".LconfirmationBlock"                       -- jmp .LconfirmationBlock
  , .label ".LconfirmationResult"
  , ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx
  , callTo ".Ldeepest"                                 -- call .Ldeepest
  , ins (.mov (.reg .r13) (.reg .rax))                 -- movq %rax, %r13    ; the result
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.mov (.mem (at_ .rdi 6310336)) (.reg .rax))   -- movq %rax, 6310336(%rdi) ; none is saved
  , ins (.cmp (.reg .r13) (.imm (.int64 16)))          -- cmpq $16, %r13     ; ZF := no result
  , ins (.jcc .z ".LconfirmationOut")                  -- je .LconfirmationOut
  , ins (.mov (.reg .rdx) (.reg .r13))                 -- movq %r13, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
                                                       --   rcx := the first quadword of the block
  , ins (.mov (.reg .rax) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rax
  , ins (.mov (.mem (at_ .rdi 6310344)) (.reg .rax))   -- movq %rax, 6310344(%rdi) ; its root
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .rdi 6310336)) (.reg .rax))   -- movq %rax, 6310336(%rdi) ; is saved
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".Lunvetoed"                                -- call .Lunvetoed
  , ins (.mov (.reg .r12) (.reg .rax))                 -- movq %rax, %r12
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .r13)                  -- shlxq %r13, %rcx, %rcx
  , ins (.test (.reg .r12) (.reg .rcx))                -- testq %rcx, %r12   ; ZF := it is vetoed
  , ins (.jcc .z ".LconfirmationChain")                -- je .LconfirmationChain
  , ins (.mov (.reg .rdx) (.reg .r13))                 -- movq %r13, %rdx
  , callTo ".LupdateLatest"                            -- call .LupdateLatest
  , .label ".LconfirmationChain"
  , ins (.and (.reg .r12) (.mem (entry_ .rsi .r13)))   -- andq (%rsi,%r13,8), %r12 ; its chain
  , ins (.mov (.reg .rdx) (.imm (.int64 (.ofNat g))))  -- movq $g, %rdx
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , ins (.mov (.reg .rcx) (.imm (.int64 1)))           -- movq $1, %rcx
  , ins (.shlx .rcx (.reg .rcx) .rax)                  -- shlxq %rax, %rcx, %rcx ; its bit
  , ins (.or (.reg .r12) (.reg .rcx))                  -- orq %rcx, %r12
  , ins (.xor (.reg .r12) (.reg .rcx))                 -- xorq %rcx, %r12    ; without genesis
  , ins (.and (.reg .r15) (.reg .r12))                 -- andq %r12, %r15    ; for a fast lock
  , ins (.mov (.reg .r14) (.reg .r12))                 -- movq %r12, %r14
  , ins (.mov (.reg .rbp) (.imm (.int64 (.ofNat (2 * (8 - k)))))) -- movq $2·(8 − k), %rbp
                                                       --   the place of the slot s − k
  , .label ".LconfirmationSaved"
  , ins (.cmp (.reg .rbp) (.imm (.int64 14)))          -- cmpq $14, %rbp     ; CF := before s − 1
  , ins (.jcc .nc ".LconfirmationLocks")               -- jae .LconfirmationLocks
  , ins (.mov (.reg .rax) (.imm (.int64 16)))          -- movq $16, %rax     ; no block
  , ins (.cmp (.mem (at2_ .rdi .rbp 6310224)) (.imm (.int64 0))) -- cmpq $0, 6310224(%rdi,%rbp,8)
                                                       --   ZF := none is saved
  , ins (.jcc .z ".LconfirmationCut")                  -- je .LconfirmationCut
  , ins (.mov (.reg .rdx) (.mem (at2_ .rdi .rbp 6310232))) -- movq 6310232(%rdi,%rbp,8), %rdx
  , callTo ".LblockIndex"                              -- call .LblockIndex
  , .label ".LconfirmationCut"
  , ins (.and (.reg .r14) (.mem (entry_ .rsi .rax)))   -- andq (%rsi,%rax,8), %r14 ; its ancestors
  , ins (.add (.reg .rbp) (.imm (.int64 2)))           -- addq $2, %rbp      ; the next place
  , jumpTo ".LconfirmationSaved"                       -- jmp .LconfirmationSaved
  , .label ".LconfirmationLocks"
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx    ; no lock is moved
  , callTo ".Lunlock"                                  -- call .Lunlock      ; the live locks
  , ins (.dec (.reg .rbx))                             -- decq %rbx          ; s − 1
  , ins (.mov (.reg .rdx) (.reg .r15))                 -- movq %r15, %rdx
  , callTo ".Ldeepest"                                 -- call .Ldeepest
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := no block
  , ins (.jcc .z ".LconfirmationSlow")                 -- je .LconfirmationSlow
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbx))                 -- movq %rbx, %rcx
  , callTo ".LfastLock"                                -- call .LfastLock
  , .label ".LconfirmationSlow"
  , ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx
  , callTo ".Ldeepest"                                 -- call .Ldeepest
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := no block
  , ins (.jcc .z ".LconfirmationOut")                  -- je .LconfirmationOut
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbx))                 -- movq %rbx, %rcx
  , ins (.xor (.reg .r8) (.reg .r8))                   -- xorq %r8, %r8      ; not fast
  , ins (.lea .r9 (at_ .rbx (.ofNat k)))               -- leaq k(%rbx), %r9  ; k slots after
  , callTo ".LlockAdd"                                 -- call .LlockAdd
  , .label ".LconfirmationOut"
  , ins (.pop (.reg .r15))                             -- popq %r15
  , ins (.pop (.reg .r14))                             -- popq %r14
  , ins (.pop (.reg .r13))                             -- popq %r13
  , ins (.pop (.reg .r12))                             -- popq %r12
  , ins (.pop (.reg .rbp))                             -- popq %rbp
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret ]                                         -- ret

/-! The byte offsets of these subroutines, tied to the constants of the layout: `m` in a concrete
state, the number of quadwords of a block table, the index that stands for no block, and in a block
table the tree of the frame, the viable heads, the viable tree and the ancestor candidates; then, in
the part of `𝒜`, the two pools and their size, `saved`, the number of locks and the four quadwords
of the first lock, and `restart_time`; and the time the first block was received, with the size of
the metadata of a block; then the view table and the size of one of its votes, the three quadwords
of the first vote of the pool of the slot `m − 1` with the size of a vote, and, in the metadata of
the first block, its slot, the number of its declared head votes, the `val`, the `head` and the
support flag of the first one with the size of one, and the time it was received; then the root of
`F`, and the first block with the size of one; and whether the first block has a parent, and the
root of its parent; then the lock table and the four quadwords of its first lock, with its capacity,
the pool of the slot `m` with the `val` and the `head` of its first vote, and `latest_confirmed`;
then `voted_slot`, the last place of `saved`, and the number of quadwords of a lock table. -/

example : 8 * acAt = 6309432 := rfl
example : tableQwords = 21 ∧ blockCapacity = 16 := ⟨rfl, rfl⟩
example : 8 * tableFrameAt = 136 ∧ 8 * tableHeadsAt = 144 ∧ 8 * tableViableAt = 152 ∧
    8 * tableCandidatesAt = 160 := ⟨rfl, rfl, rfl, rfl⟩
example : 8 * poolAt 0 = 6309440 ∧ 8 * poolAt 1 = 6309832 ∧ poolQwords = 49 := ⟨rfl, rfl, rfl⟩
example : 8 * savedAt = 6310224 ∧ 8 * (savedAt + 1) = 6310232 ∧ lockWindowLimit = 8 :=
  ⟨rfl, rfl, rfl⟩
example : 8 * locksAt = 6310352 ∧ 8 * (locksAt + 1) = 6310360 ∧ 8 * (locksAt + 2) = 6310368 ∧
    8 * (locksAt + 3) = 6310376 ∧ 8 * (locksAt + 4) = 6310384 ∧ lockQwords = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
example : 8 * restartTimeAt = 6310896 ∧ 8 * (restartTimeAt + 1) = 6310904 := ⟨rfl, rfl⟩
example : 8 * (metaAt 0 + metaStampAt) = 6295112 ∧ 8 * metaQwords = 936 := ⟨rfl, rfl⟩
example : 8 * viewAt = 168 ∧ 8 * (viewAt + 1) = 176 ∧ 8 * viewItemQwords = 32 := ⟨rfl, rfl, rfl⟩
example : 8 * (poolAt 0 + 1) = 6309448 ∧ 8 * (poolAt 0 + 2) = 6309456 ∧
    8 * (poolAt 0 + 3) = 6309464 ∧ voteQwords = 3 ∧ 8 * voteQwords = 24 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
example : 8 * metaAt 0 = 6294192 ∧ 8 * (metaAt 0 + metaDeclAt) = 6294592 ∧
    8 * (metaAt 0 + metaDeclAt + 1) = 6294600 ∧ 8 * (metaAt 0 + metaDeclAt + 3) = 6294616 ∧
    8 * (metaAt 0 + metaDeclAt + 4) = 6294624 ∧ declQwords = 4 ∧ metaQwords = 117 ∧
    8 * (metaAt 0 + metaStampAt + 1) = 6295120 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example : 8 * (attQwords + 1) = 784 ∧ 8 * (attQwords + 5) = 816 ∧ blockQwords = 49167 ∧
    8 * blockQwords = 393336 := ⟨rfl, rfl, rfl, rfl⟩
example : 8 * (attQwords + 5 + 1) = 824 ∧ 8 * (attQwords + 5 + 2) = 832 := ⟨rfl, rfl⟩
example : 8 * lockTableAt = 8880 ∧ 8 * (lockTableAt + 1) = 8888 ∧ 8 * (lockTableAt + 2) = 8896 ∧
    8 * (lockTableAt + 3) = 8904 ∧ 8 * (lockTableAt + 4) = 8912 ∧ lockCapacity = 16 ∧
    lockTableCapacity = 18 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
example : 8 * (poolAt 1 + 1) = 6309840 ∧ 8 * (poolAt 1 + 2) = 6309848 ∧ voteCapacity = 16 ∧
    8 * latestConfirmedAt = 6310872 := ⟨rfl, rfl, rfl, rfl⟩
example : 8 * votedSlotAt = 6310880 ∧ 8 * (votedSlotAt + 1) = 6310888 ∧
    8 * (savedAt + 2 * (lockWindowLimit - 1)) = 6310336 ∧
    8 * (savedAt + 2 * (lockWindowLimit - 1) + 1) = 6310344 ∧ lockTableQwords = 73 ∧
    8 * lockTableQwords = 584 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end GoldilocksAsm
