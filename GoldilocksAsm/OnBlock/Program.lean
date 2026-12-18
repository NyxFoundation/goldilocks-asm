module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Program

/-! # The block handler: the assembly

The procedure that adds one block to a concrete state, as a value of kraken's `Program` type. The
proofs (`OnBlock/Correctness/`, `OnBlock/Correctness.lean`) and the `.s` output (the executable
`emit`) use this very definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the block handler for `n` validators and the timeout delay `δt`: x86-64
assembly inside Lean. It adds one block to a concrete state, and returns 1 in `rax` (accepted) or 0
(rejected). In order: the checks of the argument, the scan of the blocks of the concrete state, the
walk up the tree, the assertions of the state transition, the count of the attestations, the item of
the new block, the votes of the attestations in its chain state, the height events of that chain
state, the update of `hmax`, `J`, `hj` and `F` of the concrete state, the attestations of the block
added to those of the concrete state, and the number of blocks.

The calling convention is System V AMD64 with two integer arguments: the pointer to the concrete
state in `rdi` and the pointer to the block argument in `rsi`.

The checks, in order: the number of attestations the block carries is at most `blockAttCapacity`;
its `proposer` is below `n`; it has a parent; the concrete state has room for one more block; and
the `val` of each attestation it carries is below `n` (`rdx` points to the item, `rcx` counts the
items left). A block that fails one of them goes to `.LblockReject`. One that passes them all
reaches `.LblockChecked`.

The scan goes over the blocks of the concrete state once (`rdx` points to the block, `rcx` counts
the blocks left), with the `root` of the argument in `r9` and its `parent` in `r10`. A block of the
concrete state with the `root` of the argument rejects it. A block with the root `parent` is
remembered: the pointer to it in `r8`, and in `r11` the count of the blocks left at that point,
which is not 0; `r11` stays 0 when there is none, and that rejects the argument. One that passes
reaches `.LblockFound`, with the pointer past the last block in `rdx`.

The walk decides whether `F` is the parent or one of its ancestors. It goes over the blocks once
more, from the newest to the oldest (`rdx` points past the block, `rcx` counts the blocks left),
with the root of `F` in `r9` and the root it looks for in `r10`, at first the `parent` of the
argument. At the block with that root it is done if the root is that of `F`; the argument is
rejected if the block has no parent; and otherwise it looks for the parent of the block, which is
an older one. When no block is left the argument is rejected. One that passes reaches
`.LblockAncestor`.

The assertions are those of the state transition from the chain state of the parent, which `r8`
points to. The `slot` of the argument must be after the slot of that chain state. Then each
attestation the argument carries is checked (`rdx` points to the item, `rcx` counts the items
left): its `h` is not 0; a finality pair is below `h`; and it is a vote for the pending pair of
the chain state at a height below that of the chain state, or else it names the entry of the chain
state (`h` and `Th`). An argument that fails one of them is rejected. One that passes reaches
`.LblockAsserted`.

The count decides whether the concrete state has room for the attestations the argument carries.
`r10` starts as the number of attestations of the concrete state and goes up by one for each new
attestation of the argument (`rdx` points to the item, `rcx` counts the items left). An attestation
is new when neither an item of the concrete state (`r9` points to it, `r11` counts the items left)
nor an earlier item of the argument (`r9` points to it, up to `rdx`) is the same. Two items are the
same when `val`, `h` and `T` are equal, the two low bits of the flags are equal, and, when there is
a finality pair, the pairs are equal: the comparison is written twice, once for each of the two
loops. When `r10` is greater than `attCapacity` at the end the argument is rejected. One that passes
reaches `.LblockRoom`: from there on the block is accepted, and the procedure writes.

The first thing written is the item of the new block, in the quadwords after the last block of the
concrete state. `rdx` goes to that item (`rcx` counts the blocks to step over; there is at least
one, the parent). Its `root` and `parent` are those of the argument, read into `r9` and `r10`
before. Its chain state starts as a copy of the chain state of the parent, one quadword at a time
(`r9` points into the parent, `r10` into the new block, `rcx` counts the quadwords left). That
reaches `.LblockCopied`, with the pointer to the new item in `rdx`.

Then the state transition starts on the new chain state. Its latest block becomes the `root` of
the argument and its slot the `slot` of the argument. Each attestation the argument carries then
votes (`r8` points to the item, `rcx` counts the items left). The bit of its validator is bit
`val % 64` of quadword `val / 64` of a set: `r10` points that many quadwords past the new item, and
`r11` holds the bit. An attestation with a finality pair that is the pending pair of the chain
state sets its bit in `fin` at the pending height. One that names the entry of the chain state (`h`
and `Th`) sets its bit in `prog`, and, unless it is a timeout, in `target`. That reaches
`.LblockVoted`.

Then the height events start. One loop over the quadwords of a set counts the bits of the three
sets of the new chain state with `popcnt`: the cardinality of `target` goes to `r9`, that of `prog`
to `r10` and that of `fin` at the pending height to `rax` (`.LblockTallied`). The finality step
follows: when the chain state has a pending pair and `fin` has a quorum (`(2 * n + 2) / 3`), the
pair becomes `F` and `hF` of the chain state. The pair is then pruned unless its height is above
`hF`. That reaches `.LblockPruned`.

The justification step follows. When `target` has a quorum and, at a height whose previous height
is justified (`hj` is not 0 and `hj + 1` is `h`), `hF` is `hj`, the entry of the chain state (`h`
and `Th`) becomes its `hj` and `J` and its one pending pair (`.LblockJustify`), and the chain state
goes to the next height (`.LblockAdvance`): `h` is one more, the entry is the latest block and its
slot, and one loop sets the quadwords of the three sets to zero (`.LblockWipe`; `rcx` holds their
number).

Otherwise the timeout step follows (`.LblockTimeout`). When `prog` has a quorum and the entry is at
least `δt` slots old (`ThSlot + δt` is at most `s`; a sum that does not fit in a quadword is above
every slot), the chain state goes to the next height in the same way, with the number of
quadwords of `target` and `prog` in `rcx`: the set `fin` stays. All three ways reach
`.LblockEvents`.

Then the finality caches of the concrete state are updated from the new chain state. `hmax` is
raised to its `h` (`.LblockRaised`). Its justification (`J` and `hj`) becomes `J` and `hj` of the
concrete state when it is greater in the lexicographic order (first `hj`, then `J`) and `F` is the
block with the root `J` or one of its ancestors. That is decided by a walk like the one before
(`.LblockUp`), now over the new block too (`r8` points past the block, `rcx` counts the blocks left,
the root of `F` is in `r9` and the root looked for in `r10`). All ways reach `.LblockTaken`.

Last of the caches, the finalization `F` of the new chain state becomes `F` of the concrete state
when it is another block than `F` and has `F` among its ancestors (`.LblockDown`), is the block with
the root `J` or one of its ancestors (`.LblockMid`), and has a viable descendant. For that, one loop
goes over the blocks, the new one first (`.LblockViable`; `r11` points to the block and `rax` counts
the blocks left). A block is viable when it is that finalization or one of its descendants
(`.LblockVia`) and its height `h` is at least `hmax`, or is one below `hmax` and either `hj` is more
than one below `hmax` or the block is the block with the root `J` or one of its descendants
(`.LblockTip`). The four walks are the walk before, with the ancestor in `r9`. The first viable
block ends the loop at `.LblockMove`, where `F` is written. All ways reach `.LblockMoved`.

Then the attestations the argument carries are added to those of the concrete state, one item at a
time (`.LblockAdd`; `rdx` points to the item, `rcx` counts the items left). The items of the
concrete state are scanned for the same attestation (`.LblockHas`; `r9` points to the item, `r11`
counts the items left), with the comparison of the count. When none is the same, `r9` points past
the last item, and the item is appended there in the form in which items are stored
(`.LblockAppend`; only the two low bits of the flags are kept, and an absent finality pair is stored
as two zeros), and the number of attestations goes up by one. The items appended earlier are items
of the concrete state by then, so one scan stands for both scans of the count. That reaches
`.LblockAdded`.

Last, the number of blocks goes up by one, which makes the item written for the new block a block of
the concrete state, and the procedure returns 1. -/
def onBlockProg (n δt : Nat) : Program :=
  [ .label "onBlock"
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 40)))        -- movq 40(%rsi), %rcx
                                                       --   the number of attestations
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat blockAttCapacity))))  -- movq $8, %rax
  , ins (.cmp (.reg .rax) (.reg .rcx))                 -- cmpq %rcx, %rax    ; CF := (8 < number)
  , ins (.jcc .c ".LblockReject")                      -- jb .LblockReject
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.mem (at_ .rsi 32)) (.reg .rax))        -- cmpq %rax, 32(%rsi) ; CF := (proposer < n)
  , ins (.jcc .nc ".LblockReject")                     -- jae .LblockReject
  , ins (.cmp (.mem (at_ .rsi 8)) (.imm (.int64 0)))   -- cmpq $0, 8(%rsi)   ; ZF := no parent
  , ins (.jcc .z ".LblockReject")                      -- je .LblockReject
  , ins (.mov (.reg .rdx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rdx
                                                       --   the number of blocks
  , ins (.cmp (.reg .rdx) (.imm (.int64 (.ofNat blockCapacity))))  -- cmpq $16, %rdx
                                                                   --   CF := (number < 16)
  , ins (.jcc .nc ".LblockReject")                     -- jae .LblockReject  ; full: rejected
  , ins (.lea .rdx (at_ .rsi 48))                      -- leaq 48(%rsi), %rdx ; the first item
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .z ".LblockChecked")                     -- je .LblockChecked
  , .label ".LblockVal"
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .rax))         -- cmpq %rax, (%rdx)  ; CF := (val < n)
  , ins (.jcc .nc ".LblockReject")                     -- jae .LblockReject
  , ins (.add (.reg .rdx) (.imm (.int64 48)))          -- addq $48, %rdx     ; the next item
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockVal")                        -- jne .LblockVal
  , .label ".LblockChecked"
  , ins (.mov (.reg .r9) (.mem (at_ .rsi 0)))          -- movq (%rsi), %r9   ; the root
  , ins (.mov (.reg .r10) (.mem (at_ .rsi 16)))        -- movq 16(%rsi), %r10 ; the parent
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11    ; no parent found yet
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.lea .rdx (at_ .rdi 816))                     -- leaq 816(%rdi), %rdx ; the first block
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .z ".LblockScanned")                     -- je .LblockScanned
  , .label ".LblockScan"
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r9))          -- cmpq %r9, (%rdx)
                                                       --   ZF := the root is there
  , ins (.jcc .z ".LblockReject")                      -- je .LblockReject
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r10))         -- cmpq %r10, (%rdx)
                                                       --   ZF := this is the parent
  , ins (.cmovcc .z .r8 (.reg .rdx))                   -- cmove %rdx, %r8
                                                       --   the pointer to the parent
  , ins (.cmovcc .z .r11 (.reg .rcx))                  -- cmove %rcx, %r11
                                                       --   not 0: a parent is found
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockScan")                       -- jne .LblockScan
  , .label ".LblockScanned"
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11
  , ins (.jcc .z ".LblockReject")                      -- je .LblockReject
                                                       --   no block with the root `parent`
  , .label ".LblockFound"
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.reg .r10) (.mem (at_ .rsi 16)))        -- movq 16(%rsi), %r10 ; the root to look for
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , .label ".LblockAnc"
  , ins (.sub (.reg .rdx) (.imm (.int64 393336)))      -- subq $393336, %rdx ; the block before
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r10))         -- cmpq %r10, (%rdx)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LblockAncNext")                    -- jne .LblockAncNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10     ; ZF := it is F
  , ins (.jcc .z ".LblockAncestor")                    -- je .LblockAncestor
  , ins (.cmp (.mem (at_ .rdx 8)) (.imm (.int64 0)))   -- cmpq $0, 8(%rdx)   ; ZF := no parent
  , ins (.jcc .z ".LblockReject")                      -- je .LblockReject
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %r10
                                                       --   go on from its parent
  , .label ".LblockAncNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockAnc")                        -- jne .LblockAnc
    -- jmp .LblockReject
  , ins (.jmp (.rel (.sub (.label ".LblockReject") .after_current_instruction)))
  , .label ".LblockAncestor"
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 24)))        -- movq 24(%rsi), %rax ; the slot
  , ins (.cmp (.mem (at_ .r8 32)) (.reg .rax))         -- cmpq %rax, 32(%r8)
                                                       --   CF := (s of the parent < slot)
  , ins (.jcc .nc ".LblockReject")                     -- jae .LblockReject
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 40)))        -- movq 40(%rsi), %rcx
                                                       --   the number of attestations
  , ins (.lea .rdx (at_ .rsi 48))                      -- leaq 48(%rsi), %rdx ; the first item
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .z ".LblockAsserted")                    -- je .LblockAsserted
  , .label ".LblockAtt"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LblockReject")                      -- je .LblockReject   ; h = 0
  , ins (.mov (.reg .r9) (.mem (at_ .rdx 24)))         -- movq 24(%rdx), %r9 ; the flags
  , ins (.test (.reg .r9) (.imm (.int64 2)))           -- testq $2, %r9
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LblockAttOwn")                      -- je .LblockAttOwn
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %r10
                                                       --   the height of the pair
  , ins (.cmp (.reg .r10) (.reg .rax))                 -- cmpq %rax, %r10    ; CF := (it is below h)
  , ins (.jcc .nc ".LblockReject")                     -- jae .LblockReject
  , ins (.cmp (.reg .rax) (.mem (at_ .r8 40)))         -- cmpq 40(%r8), %rax
                                                       --   CF := (h < h of the parent)
  , ins (.jcc .nc ".LblockAttOwn")                     -- jae .LblockAttOwn
  , ins (.cmp (.mem (at_ .r8 96)) (.imm (.int64 0)))   -- cmpq $0, 96(%r8)   ; ZF := no pending pair
  , ins (.jcc .z ".LblockAttOwn")                      -- je .LblockAttOwn
  , ins (.cmp (.mem (at_ .r8 104)) (.reg .r10))        -- cmpq %r10, 104(%r8)
                                                       --   ZF := the heights agree
  , ins (.jcc .nz ".LblockAttOwn")                     -- jne .LblockAttOwn
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %r10 ; the root of the pair
  , ins (.cmp (.mem (at_ .r8 112)) (.reg .r10))        -- cmpq %r10, 112(%r8)
                                                       --   ZF := the roots agree
  , ins (.jcc .z ".LblockAttNext")                     -- je .LblockAttNext
                                                       --   a vote for the pending pair
  , .label ".LblockAttOwn"
  , ins (.cmp (.mem (at_ .r8 40)) (.reg .rax))         -- cmpq %rax, 40(%r8)
                                                       --   ZF := h is that of the parent
  , ins (.jcc .nz ".LblockReject")                     -- jne .LblockReject
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.cmp (.mem (at_ .r8 48)) (.reg .rax))         -- cmpq %rax, 48(%r8)
                                                       --   ZF := T is Th of the parent
  , ins (.jcc .nz ".LblockReject")                     -- jne .LblockReject
  , .label ".LblockAttNext"
  , ins (.add (.reg .rdx) (.imm (.int64 48)))          -- addq $48, %rdx     ; the next item
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockAtt")                        -- jne .LblockAtt
  , .label ".LblockAsserted"
  , ins (.mov (.reg .r10) (.mem (at_ .rdi 0)))         -- movq (%rdi), %r10
                                                       --   the attestations of the concrete state
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 40)))        -- movq 40(%rsi), %rcx
                                                       --   the number of attestations
  , ins (.lea .rdx (at_ .rsi 48))                      -- leaq 48(%rsi), %rdx ; the first item
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .z ".LblockCounted")                     -- je .LblockCounted
  , .label ".LblockCount"
  , ins (.mov (.reg .r11) (.mem (at_ .rdi 0)))         -- movq (%rdi), %r11
                                                       --   the items of the concrete state left
  , ins (.lea .r9 (at_ .rdi 8))                        -- leaq 8(%rdi), %r9
                                                       --   the first item of the concrete state
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11
  , ins (.jcc .z ".LblockEarlier")                     -- je .LblockEarlier
  , .label ".LblockHeld"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rax  ; val
  , ins (.cmp (.mem (at_ .r9 0)) (.reg .rax))          -- cmpq %rax, (%r9)
  , ins (.jcc .nz ".LblockHeldNext")                   -- jne .LblockHeldNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.cmp (.mem (at_ .r9 8)) (.reg .rax))          -- cmpq %rax, 8(%r9)
  , ins (.jcc .nz ".LblockHeldNext")                   -- jne .LblockHeldNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.cmp (.mem (at_ .r9 16)) (.reg .rax))         -- cmpq %rax, 16(%r9)
  , ins (.jcc .nz ".LblockHeldNext")                   -- jne .LblockHeldNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax ; the flags
  , ins (.xor (.reg .rax) (.mem (at_ .r9 24)))         -- xorq 24(%r9), %rax
                                                       --   the bits in which the flags differ
  , ins (.test (.reg .rax) (.imm (.int64 3)))          -- testq $3, %rax
                                                       --   ZF := the two low bits agree
  , ins (.jcc .nz ".LblockHeldNext")                   -- jne .LblockHeldNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LblockSeen")                        -- je .LblockSeen
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %rax
                                                       --   the height of the pair
  , ins (.cmp (.mem (at_ .r9 32)) (.reg .rax))         -- cmpq %rax, 32(%r9)
  , ins (.jcc .nz ".LblockHeldNext")                   -- jne .LblockHeldNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax ; the root of the pair
  , ins (.cmp (.mem (at_ .r9 40)) (.reg .rax))         -- cmpq %rax, 40(%r9)
  , ins (.jcc .z ".LblockSeen")                        -- je .LblockSeen
  , .label ".LblockHeldNext"
  , ins (.add (.reg .r9) (.imm (.int64 48)))           -- addq $48, %r9
                                                       --   the next item of the concrete state
  , ins (.dec (.reg .r11))                             -- decq %r11
  , ins (.jcc .nz ".LblockHeld")                       -- jne .LblockHeld
  , .label ".LblockEarlier"
  , ins (.lea .r9 (at_ .rsi 48))                       -- leaq 48(%rsi), %r9
                                                       --   the first item of the argument
  , ins (.cmp (.reg .r9) (.reg .rdx))                  -- cmpq %rdx, %r9
                                                       --   ZF := no earlier item is left
  , ins (.jcc .z ".LblockNew")                         -- je .LblockNew
  , .label ".LblockOwn"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rax  ; val
  , ins (.cmp (.mem (at_ .r9 0)) (.reg .rax))          -- cmpq %rax, (%r9)
  , ins (.jcc .nz ".LblockOwnNext")                    -- jne .LblockOwnNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.cmp (.mem (at_ .r9 8)) (.reg .rax))          -- cmpq %rax, 8(%r9)
  , ins (.jcc .nz ".LblockOwnNext")                    -- jne .LblockOwnNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.cmp (.mem (at_ .r9 16)) (.reg .rax))         -- cmpq %rax, 16(%r9)
  , ins (.jcc .nz ".LblockOwnNext")                    -- jne .LblockOwnNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax ; the flags
  , ins (.xor (.reg .rax) (.mem (at_ .r9 24)))         -- xorq 24(%r9), %rax
                                                       --   the bits in which the flags differ
  , ins (.test (.reg .rax) (.imm (.int64 3)))          -- testq $3, %rax
                                                       --   ZF := the two low bits agree
  , ins (.jcc .nz ".LblockOwnNext")                    -- jne .LblockOwnNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LblockSeen")                        -- je .LblockSeen
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %rax
                                                       --   the height of the pair
  , ins (.cmp (.mem (at_ .r9 32)) (.reg .rax))         -- cmpq %rax, 32(%r9)
  , ins (.jcc .nz ".LblockOwnNext")                    -- jne .LblockOwnNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax ; the root of the pair
  , ins (.cmp (.mem (at_ .r9 40)) (.reg .rax))         -- cmpq %rax, 40(%r9)
  , ins (.jcc .z ".LblockSeen")                        -- je .LblockSeen
  , .label ".LblockOwnNext"
  , ins (.add (.reg .r9) (.imm (.int64 48)))           -- addq $48, %r9
                                                       --   the next item of the argument
  , ins (.cmp (.reg .r9) (.reg .rdx))                  -- cmpq %rdx, %r9
  , ins (.jcc .nz ".LblockOwn")                        -- jne .LblockOwn
  , .label ".LblockNew"
  , ins (.inc (.reg .r10))                             -- incq %r10          ; one more attestation
  , .label ".LblockSeen"
  , ins (.add (.reg .rdx) (.imm (.int64 48)))          -- addq $48, %rdx     ; the next item
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockCount")                      -- jne .LblockCount
  , .label ".LblockCounted"
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat attCapacity))))-- movq $16, %rax
  , ins (.cmp (.reg .rax) (.reg .r10))                 -- cmpq %r10, %rax    ; CF := (16 < number)
  , ins (.jcc .c ".LblockReject")                      -- jb .LblockReject
  , .label ".LblockRoom"
  , ins (.mov (.reg .r9) (.mem (at_ .rsi 0)))          -- movq (%rsi), %r9   ; the root
  , ins (.mov (.reg .r10) (.mem (at_ .rsi 16)))        -- movq 16(%rsi), %r10 ; the parent
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.lea .rdx (at_ .rdi 816))                     -- leaq 816(%rdi), %rdx ; the first block
  , .label ".LblockSlot"
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockSlot")                       -- jne .LblockSlot
  , ins (.mov (.mem (at_ .rdx 0)) (.reg .r9))          -- movq %r9, (%rdx)
                                                       --   the root of the new block
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .rdx 8)) (.reg .rax))         -- movq %rax, 8(%rdx) ; it has a parent
  , ins (.mov (.mem (at_ .rdx 16)) (.reg .r10))        -- movq %r10, 16(%rdx) ; the parent
  , ins (.lea .r9 (at_ .r8 24))                        -- leaq 24(%r8), %r9
                                                       --   the chain state of the parent
  , ins (.lea .r10 (at_ .rdx 24))                      -- leaq 24(%rdx), %r10
                                                       --   the chain state of the new block
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat chainQwords))))  -- movq $49164, %rcx
  , .label ".LblockCopy"
  , ins (.mov (.reg .rax) (.mem (at_ .r9 0)))          -- movq (%r9), %rax
  , ins (.mov (.mem (at_ .r10 0)) (.reg .rax))         -- movq %rax, (%r10)
                                                       --   one quadword of the chain state
  , ins (.add (.reg .r9) (.imm (.int64 8)))            -- addq $8, %r9
  , ins (.add (.reg .r10) (.imm (.int64 8)))           -- addq $8, %r10
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockCopy")                       -- jne .LblockCopy
  , .label ".LblockCopied"
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 0)))         -- movq (%rsi), %rax  ; the root
  , ins (.mov (.mem (at_ .rdx 24)) (.reg .rax))        -- movq %rax, 24(%rdx)
                                                       --   L of the new chain state
  , ins (.mov (.reg .rax) (.mem (at_ .rsi 24)))        -- movq 24(%rsi), %rax ; the slot
  , ins (.mov (.mem (at_ .rdx 32)) (.reg .rax))        -- movq %rax, 32(%rdx)
                                                       --   s of the new chain state
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 40)))        -- movq 40(%rsi), %rcx
                                                       --   the number of attestations
  , ins (.lea .r8 (at_ .rsi 48))                       -- leaq 48(%rsi), %r8 ; the first item
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .z ".LblockVoted")                       -- je .LblockVoted
  , .label ".LblockVote"
  , ins (.mov (.reg .r9) (.mem (at_ .r8 0)))           -- movq (%r8), %r9    ; val
  , ins (.mov (.reg .rax) (.imm (.int64 6)))           -- movq $6, %rax
  , ins (.shrx .r10 (.reg .r9) .rax)                   -- shrxq %rax, %r9, %r10
                                                       --   val / 64: the quadword of its bit
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.shlx .r11 (.reg .rax) .r9)                   -- shlxq %r9, %rax, %r11 ; the bit val % 64
  , ins (.lea .r10 ⟨some (.reg .rdx), some ⟨.r10, .W64⟩, .int64 0⟩)  -- leaq (%rdx,%r10,8), %r10
  , ins (.mov (.reg .rax) (.mem (at_ .r8 24)))         -- movq 24(%r8), %rax ; the flags
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LblockVoteOwn")                     -- je .LblockVoteOwn
  , ins (.cmp (.mem (at_ .rdx 96)) (.imm (.int64 0)))  -- cmpq $0, 96(%rdx)  ; ZF := no pending pair
  , ins (.jcc .z ".LblockVoteOwn")                     -- je .LblockVoteOwn
  , ins (.mov (.reg .rax) (.mem (at_ .r8 32)))         -- movq 32(%r8), %rax
                                                       --   the height of the pair
  , ins (.cmp (.mem (at_ .rdx 104)) (.reg .rax))       -- cmpq %rax, 104(%rdx)
                                                       --   ZF := the heights agree
  , ins (.jcc .nz ".LblockVoteOwn")                    -- jne .LblockVoteOwn
  , ins (.mov (.reg .rax) (.mem (at_ .r8 40)))         -- movq 40(%r8), %rax ; the root of the pair
  , ins (.cmp (.mem (at_ .rdx 112)) (.reg .rax))       -- cmpq %rax, 112(%rdx)
                                                       --   ZF := the roots agree
  , ins (.jcc .nz ".LblockVoteOwn")                    -- jne .LblockVoteOwn
  , ins (.or (.mem (at_ .r10 262264)) (.regOrMem (.reg .r11)))  -- orq %r11, 262264(%r10)
                                                                --   fin at the pending height
  , .label ".LblockVoteOwn"
  , ins (.mov (.reg .rax) (.mem (at_ .r8 8)))          -- movq 8(%r8), %rax  ; h
  , ins (.cmp (.mem (at_ .rdx 40)) (.reg .rax))        -- cmpq %rax, 40(%rdx)
                                                       --   ZF := h is that of the chain state
  , ins (.jcc .nz ".LblockVoteNext")                   -- jne .LblockVoteNext
  , ins (.mov (.reg .rax) (.mem (at_ .r8 16)))         -- movq 16(%r8), %rax ; T
  , ins (.cmp (.mem (at_ .rdx 48)) (.reg .rax))        -- cmpq %rax, 48(%rdx)
                                                       --   ZF := T is Th of the chain state
  , ins (.jcc .nz ".LblockVoteNext")                   -- jne .LblockVoteNext
  , ins (.or (.mem (at_ .r10 131192)) (.regOrMem (.reg .r11)))  -- orq %r11, 131192(%r10) ; prog
  , ins (.mov (.reg .rax) (.mem (at_ .r8 24)))         -- movq 24(%r8), %rax ; the flags
  , ins (.test (.reg .rax) (.imm (.int64 1)))          -- testq $1, %rax     ; ZF := not a timeout
  , ins (.jcc .nz ".LblockVoteNext")                   -- jne .LblockVoteNext
  , ins (.or (.mem (at_ .r10 120)) (.regOrMem (.reg .r11)))     -- orq %r11, 120(%r10) ; target
  , .label ".LblockVoteNext"
  , ins (.add (.reg .r8) (.imm (.int64 48)))           -- addq $48, %r8      ; the next item
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockVote")                       -- jne .LblockVote
  , .label ".LblockVoted"
  , ins (.lea .r8 (at_ .rdx 120))                      -- leaq 120(%rdx), %r8 ; the set target
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat setQwords))))  -- movq $16384, %rcx
                                                               --   the quadwords of a set
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
                                                       --   the cardinality of fin
  , ins (.xor (.reg .r9) (.reg .r9))                   -- xorq %r9, %r9
                                                       --   the cardinality of target
  , ins (.xor (.reg .r10) (.reg .r10))                 -- xorq %r10, %r10
                                                       --   the cardinality of prog
  , .label ".LblockTally"
  , ins (.popcnt .r11 (.mem (at_ .r8 0)))              -- popcntq (%r8), %r11
  , ins (.add (.reg .r9) (.reg .r11))                  -- addq %r11, %r9
  , ins (.popcnt .r11 (.mem (at_ .r8 131072)))         -- popcntq 131072(%r8), %r11
  , ins (.add (.reg .r10) (.reg .r11))                 -- addq %r11, %r10
  , ins (.popcnt .r11 (.mem (at_ .r8 262144)))         -- popcntq 262144(%r8), %r11
  , ins (.add (.reg .rax) (.reg .r11))                 -- addq %r11, %rax
  , ins (.add (.reg .r8) (.imm (.int64 8)))            -- addq $8, %r8       ; the next quadword
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockTally")                      -- jne .LblockTally
  , .label ".LblockTallied"
  , ins (.cmp (.mem (at_ .rdx 96)) (.imm (.int64 0)))  -- cmpq $0, 96(%rdx)  ; ZF := no pending pair
  , ins (.jcc .z ".LblockPruned")                      -- je .LblockPruned
  , ins (.mov (.reg .r11) (.imm (.int64 (.ofNat ((2 * n + 2) / 3)))))  -- movq $q, %r11 ; the quorum
  , ins (.cmp (.reg .rax) (.reg .r11))                 -- cmpq %r11, %rax
                                                       --   CF := (cardinality of fin < q)
  , ins (.jcc .c ".LblockPrune")                       -- jb .LblockPrune
  , ins (.mov (.reg .r11) (.mem (at_ .rdx 112)))       -- movq 112(%rdx), %r11
                                                       --   the root of the pending pair
  , ins (.mov (.mem (at_ .rdx 80)) (.reg .r11))        -- movq %r11, 80(%rdx) ; F of the chain state
  , ins (.mov (.reg .r11) (.mem (at_ .rdx 104)))       -- movq 104(%rdx), %r11
                                                       --   the height of the pending pair
  , ins (.mov (.mem (at_ .rdx 88)) (.reg .r11))        -- movq %r11, 88(%rdx)
                                                       --   hF of the chain state
  , .label ".LblockPrune"
  , ins (.mov (.reg .r11) (.mem (at_ .rdx 88)))        -- movq 88(%rdx), %r11 ; hF
  , ins (.cmp (.reg .r11) (.mem (at_ .rdx 104)))       -- cmpq 104(%rdx), %r11
                                                       --   CF := (hF < height of the pair)
  , ins (.jcc .c ".LblockPruned")                      -- jb .LblockPruned
  , ins (.mov (.mem (at_ .rdx 96)) (.imm (.int64 0)))  -- movq $0, 96(%rdx)  ; the pair is pruned
  , .label ".LblockPruned"
  , ins (.mov (.reg .r11) (.imm (.int64 (.ofNat ((2 * n + 2) / 3)))))  -- movq $q, %r11 ; the quorum
  , ins (.cmp (.reg .r9) (.reg .r11))                  -- cmpq %r11, %r9
                                                       --   CF := (cardinality of target < q)
  , ins (.jcc .c ".LblockTimeout")                     -- jb .LblockTimeout
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 72)))        -- movq 72(%rdx), %rax ; hj
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LblockJustify")                     -- je .LblockJustify  ; hj = 0
  , ins (.mov (.reg .r11) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %r11 ; h
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11
  , ins (.jcc .z ".LblockJustify")                     -- je .LblockJustify  ; h = 0
  , ins (.sub (.reg .r11) (.imm (.int64 1)))           -- subq $1, %r11      ; h - 1
  , ins (.cmp (.reg .rax) (.reg .r11))                 -- cmpq %r11, %rax    ; ZF := (hj + 1 = h)
  , ins (.jcc .nz ".LblockJustify")                    -- jne .LblockJustify
  , ins (.cmp (.mem (at_ .rdx 88)) (.reg .rax))        -- cmpq %rax, 88(%rdx) ; ZF := (hF = hj)
  , ins (.jcc .nz ".LblockTimeout")                    -- jne .LblockTimeout
  , .label ".LblockJustify"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 48)))        -- movq 48(%rdx), %rax ; Th
  , ins (.mov (.mem (at_ .rdx 64)) (.reg .rax))        -- movq %rax, 64(%rdx) ; J of the chain state
  , ins (.mov (.mem (at_ .rdx 112)) (.reg .rax))       -- movq %rax, 112(%rdx)
                                                       --   the root of the pending pair
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax ; h
  , ins (.mov (.mem (at_ .rdx 72)) (.reg .rax))        -- movq %rax, 72(%rdx)
                                                       --   hj of the chain state
  , ins (.mov (.mem (at_ .rdx 104)) (.reg .rax))       -- movq %rax, 104(%rdx)
                                                       --   the height of the pending pair
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.mov (.mem (at_ .rdx 96)) (.reg .rax))        -- movq %rax, 96(%rdx) ; one pending pair
    -- movq $49152, %rcx ; the quadwords of the three sets
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat (3 * setQwords)))))
    -- jmp .LblockAdvance
  , ins (.jmp (.rel (.sub (.label ".LblockAdvance") .after_current_instruction)))
  , .label ".LblockTimeout"
  , ins (.mov (.reg .r11) (.imm (.int64 (.ofNat ((2 * n + 2) / 3)))))  -- movq $q, %r11 ; the quorum
  , ins (.cmp (.reg .r10) (.reg .r11))                 -- cmpq %r11, %r10
                                                       --   CF := (cardinality of prog < q)
  , ins (.jcc .c ".LblockEvents")                      -- jb .LblockEvents
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 56)))        -- movq 56(%rdx), %rax ; ThSlot
  , ins (.mov (.reg .r11) (.imm (.int64 (.ofNat δt)))) -- movq $δt, %r11
  , ins (.add (.reg .rax) (.reg .r11))                 -- addq %r11, %rax
                                                       --   ThSlot + δt; CF := it wraps
  , ins (.jcc .c ".LblockEvents")                      -- jb .LblockEvents   ; beyond every slot
  , ins (.cmp (.mem (at_ .rdx 32)) (.reg .rax))        -- cmpq %rax, 32(%rdx)
                                                       --   CF := (s < ThSlot + δt)
  , ins (.jcc .c ".LblockEvents")                      -- jb .LblockEvents
    -- movq $32768, %rcx ; the quadwords of target and prog
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat (2 * setQwords)))))
  , .label ".LblockAdvance"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax ; h
  , ins (.add (.reg .rax) (.imm (.int64 1)))           -- addq $1, %rax
  , ins (.mov (.mem (at_ .rdx 40)) (.reg .rax))        -- movq %rax, 40(%rdx) ; the next height
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax ; L
  , ins (.mov (.mem (at_ .rdx 48)) (.reg .rax))        -- movq %rax, 48(%rdx)
                                                       --   Th of the chain state
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %rax ; s
  , ins (.mov (.mem (at_ .rdx 56)) (.reg .rax))        -- movq %rax, 56(%rdx)
                                                       --   ThSlot of the chain state
  , ins (.lea .r8 (at_ .rdx 120))                      -- leaq 120(%rdx), %r8 ; the set target
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , .label ".LblockWipe"
  , ins (.mov (.mem (at_ .r8 0)) (.reg .rax))          -- movq %rax, (%r8)
                                                       --   one quadword of the sets is emptied
  , ins (.add (.reg .r8) (.imm (.int64 8)))            -- addq $8, %r8
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockWipe")                       -- jne .LblockWipe
  , .label ".LblockEvents"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax
                                                       --   h of the new chain state
  , ins (.cmp (.mem (at_ .rdi 808)) (.reg .rax))       -- cmpq %rax, 808(%rdi) ; CF := (hmax < h)
  , ins (.jcc .nc ".LblockRaised")                     -- jae .LblockRaised
  , ins (.mov (.mem (at_ .rdi 808)) (.reg .rax))       -- movq %rax, 808(%rdi)
                                                       --   hmax of the concrete state
  , .label ".LblockRaised"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 72)))        -- movq 72(%rdx), %rax
                                                       --   hj of the new chain state
  , ins (.cmp (.mem (at_ .rdi 800)) (.reg .rax))       -- cmpq %rax, 800(%rdi)
                                                       --   CF := (hj of the concrete state < it)
  , ins (.jcc .c ".LblockUp")                          -- jb .LblockUp
  , ins (.jcc .nz ".LblockTaken")                      -- jne .LblockTaken
                                                       --   hj of the concrete state is above
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 64)))        -- movq 64(%rdx), %rax
                                                       --   J of the new chain state
  , ins (.cmp (.mem (at_ .rdi 792)) (.reg .rax))       -- cmpq %rax, 792(%rdi)
                                                       --   CF := (J of the concrete state < it)
  , ins (.jcc .nc ".LblockTaken")                      -- jae .LblockTaken
  , .label ".LblockUp"
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 64)))        -- movq 64(%rdx), %r10 ; the root to look for
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and the new block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8
                                                       --   past the new block
  , .label ".LblockUpAnc"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LblockUpNext")                     -- jne .LblockUpNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10     ; ZF := it is F
  , ins (.jcc .z ".LblockTake")                        -- je .LblockTake
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LblockTaken")                       -- je .LblockTaken
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LblockUpNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockUpAnc")                      -- jne .LblockUpAnc
  , ins (.jmp (.rel (.sub (.label ".LblockTaken") .after_current_instruction)))  -- jmp .LblockTaken
  , .label ".LblockTake"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 64)))        -- movq 64(%rdx), %rax
                                                       --   J of the new chain state
  , ins (.mov (.mem (at_ .rdi 792)) (.reg .rax))       -- movq %rax, 792(%rdi)
                                                       --   J of the concrete state
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 72)))        -- movq 72(%rdx), %rax
                                                       --   hj of the new chain state
  , ins (.mov (.mem (at_ .rdi 800)) (.reg .rax))       -- movq %rax, 800(%rdi)
                                                       --   hj of the concrete state
  , .label ".LblockTaken"
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 80)))        -- movq 80(%rdx), %r10
                                                       --   F of the new chain state
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and the new block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8
                                                       --   past the new block
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10     ; ZF := it is F already
  , ins (.jcc .z ".LblockMoved")                       -- je .LblockMoved
  , .label ".LblockDown"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LblockDownNext")                   -- jne .LblockDownNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LblockBelow")                       -- je .LblockBelow
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LblockMoved")                       -- je .LblockMoved
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LblockDownNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockDown")                       -- jne .LblockDown
  , ins (.jmp (.rel (.sub (.label ".LblockMoved") .after_current_instruction)))  -- jmp .LblockMoved
  , .label ".LblockBelow"
  , ins (.mov (.reg .r9) (.mem (at_ .rdx 80)))         -- movq 80(%rdx), %r9
                                                       --   F of the new chain state
  , ins (.mov (.reg .r10) (.mem (at_ .rdi 792)))       -- movq 792(%rdi), %r10 ; the root of J
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and the new block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8
                                                       --   past the new block
  , .label ".LblockMid"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LblockMidNext")                    -- jne .LblockMidNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LblockBetween")                     -- je .LblockBetween
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LblockMoved")                       -- je .LblockMoved
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LblockMidNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockMid")                        -- jne .LblockMid
  , ins (.jmp (.rel (.sub (.label ".LblockMoved") .after_current_instruction)))  -- jmp .LblockMoved
  , .label ".LblockBetween"
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.inc (.reg .rax))                             -- incq %rax          ; and the new block
  , ins (.lea .r11 (at_ .rdx 393336))                  -- leaq 393336(%rdx), %r11
                                                       --   past the new block
  , .label ".LblockViable"
  , ins (.sub (.reg .r11) (.imm (.int64 393336)))      -- subq $393336, %r11 ; the block before
  , ins (.mov (.reg .r9) (.mem (at_ .rdx 80)))         -- movq 80(%rdx), %r9
                                                       --   F of the new chain state
  , ins (.mov (.reg .r10) (.mem (at_ .r11 0)))         -- movq (%r11), %r10  ; the root of the block
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and the new block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8
                                                       --   past the new block
  , .label ".LblockVia"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LblockViaNext")                    -- jne .LblockViaNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LblockHeight")                      -- je .LblockHeight
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LblockNotViable")                   -- je .LblockNotViable
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LblockViaNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockVia")                        -- jne .LblockVia
    -- jmp .LblockNotViable
  , ins (.jmp (.rel (.sub (.label ".LblockNotViable") .after_current_instruction)))
  , .label ".LblockHeight"
  , ins (.mov (.reg .rcx) (.mem (at_ .r11 40)))        -- movq 40(%r11), %rcx ; h of the block
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 808)))       -- cmpq 808(%rdi), %rcx ; CF := (h < hmax)
  , ins (.jcc .nc ".LblockMove")                       -- jae .LblockMove    ; at hmax: viable
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 808)))       -- cmpq 808(%rdi), %rcx
                                                       --   ZF := (h + 1 = hmax)
  , ins (.jcc .nz ".LblockNotViable")                  -- jne .LblockNotViable
  , ins (.mov (.reg .rcx) (.mem (at_ .r11 40)))        -- movq 40(%r11), %rcx ; h of the block
  , ins (.cmp (.mem (at_ .rdi 800)) (.reg .rcx))       -- cmpq %rcx, 800(%rdi)
                                                       --   CF := (hj + 1 < hmax)
  , ins (.jcc .c ".LblockMove")                        -- jb .LblockMove
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 792)))        -- movq 792(%rdi), %r9 ; the root of J
  , ins (.mov (.reg .r10) (.mem (at_ .r11 0)))         -- movq (%r11), %r10  ; the root of the block
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and the new block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8
                                                       --   past the new block
  , .label ".LblockTip"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LblockTipNext")                    -- jne .LblockTipNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LblockMove")                        -- je .LblockMove
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LblockNotViable")                   -- je .LblockNotViable
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LblockTipNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockTip")                        -- jne .LblockTip
  , .label ".LblockNotViable"
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LblockViable")                     -- jne .LblockViable
  , ins (.jmp (.rel (.sub (.label ".LblockMoved") .after_current_instruction)))  -- jmp .LblockMoved
  , .label ".LblockMove"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 80)))        -- movq 80(%rdx), %rax
                                                       --   F of the new chain state
  , ins (.mov (.mem (at_ .rdi 784)) (.reg .rax))       -- movq %rax, 784(%rdi) ; the root of F
  , .label ".LblockMoved"
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 40)))        -- movq 40(%rsi), %rcx
                                                       --   the number of attestations
  , ins (.lea .rdx (at_ .rsi 48))                      -- leaq 48(%rsi), %rdx ; the first item
  , ins (.test (.reg .rcx) (.reg .rcx))                -- testq %rcx, %rcx
  , ins (.jcc .z ".LblockAdded")                       -- je .LblockAdded
  , .label ".LblockAdd"
  , ins (.mov (.reg .r11) (.mem (at_ .rdi 0)))         -- movq (%rdi), %r11
                                                       --   the items of the concrete state left
  , ins (.lea .r9 (at_ .rdi 8))                        -- leaq 8(%rdi), %r9
                                                       --   the first item of the concrete state
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11
  , ins (.jcc .z ".LblockAppend")                      -- je .LblockAppend
  , .label ".LblockHas"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rax  ; val
  , ins (.cmp (.mem (at_ .r9 0)) (.reg .rax))          -- cmpq %rax, (%r9)
  , ins (.jcc .nz ".LblockHasNext")                    -- jne .LblockHasNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.cmp (.mem (at_ .r9 8)) (.reg .rax))          -- cmpq %rax, 8(%r9)
  , ins (.jcc .nz ".LblockHasNext")                    -- jne .LblockHasNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.cmp (.mem (at_ .r9 16)) (.reg .rax))         -- cmpq %rax, 16(%r9)
  , ins (.jcc .nz ".LblockHasNext")                    -- jne .LblockHasNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax ; the flags
  , ins (.xor (.reg .rax) (.mem (at_ .r9 24)))         -- xorq 24(%r9), %rax
                                                       --   the bits in which the flags differ
  , ins (.test (.reg .rax) (.imm (.int64 3)))          -- testq $3, %rax
                                                       --   ZF := the two low bits agree
  , ins (.jcc .nz ".LblockHasNext")                    -- jne .LblockHasNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax
                                                       --   ZF := no finality pair
  , ins (.jcc .z ".LblockAddNext")                     -- je .LblockAddNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %rax
                                                       --   the height of the pair
  , ins (.cmp (.mem (at_ .r9 32)) (.reg .rax))         -- cmpq %rax, 32(%r9)
  , ins (.jcc .nz ".LblockHasNext")                    -- jne .LblockHasNext
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax ; the root of the pair
  , ins (.cmp (.mem (at_ .r9 40)) (.reg .rax))         -- cmpq %rax, 40(%r9)
  , ins (.jcc .z ".LblockAddNext")                     -- je .LblockAddNext
                                                       --   the concrete state has it
  , .label ".LblockHasNext"
  , ins (.add (.reg .r9) (.imm (.int64 48)))           -- addq $48, %r9
                                                       --   the next item of the concrete state
  , ins (.dec (.reg .r11))                             -- decq %r11
  , ins (.jcc .nz ".LblockHas")                        -- jne .LblockHas
  , .label ".LblockAppend"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rax  ; val
  , ins (.mov (.mem (at_ .r9 0)) (.reg .rax))          -- movq %rax, (%r9)   ; append the item
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rax ; h
  , ins (.mov (.mem (at_ .r9 8)) (.reg .rax))          -- movq %rax, 8(%r9)
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rax ; T
  , ins (.mov (.mem (at_ .r9 16)) (.reg .rax))         -- movq %rax, 16(%r9)
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 24)))        -- movq 24(%rdx), %rax ; the flags
  , ins (.and (.reg .rax) (.imm (.int64 3)))           -- andq $3, %rax      ; keep the low two bits
  , ins (.mov (.mem (at_ .r9 24)) (.reg .rax))         -- movq %rax, 24(%r9)
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 32)))        -- movq 32(%rdx), %r10
                                                       --   the height of the pair
  , ins (.mov (.reg .r8) (.mem (at_ .rdx 40)))         -- movq 40(%rdx), %r8 ; the root of the pair
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax
                                                       --   ZF := no finality pair
  , ins (.cmovcc .z .r10 (.reg .r11))                  -- cmove %r11, %r10
                                                       --   an absent pair is two zeros
  , ins (.cmovcc .z .r8 (.reg .r11))                   -- cmove %r11, %r8
  , ins (.mov (.mem (at_ .r9 32)) (.reg .r10))         -- movq %r10, 32(%r9)
  , ins (.mov (.mem (at_ .r9 40)) (.reg .r8))          -- movq %r8, 40(%r9)
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 0)))         -- movq (%rdi), %rax  ; the number of items
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.mov (.mem (at_ .rdi 0)) (.reg .rax))         -- movq %rax, (%rdi)  ; one more item
  , .label ".LblockAddNext"
  , ins (.add (.reg .rdx) (.imm (.int64 48)))          -- addq $48, %rdx     ; the next item
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LblockAdd")                        -- jne .LblockAdd
  , .label ".LblockAdded"
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.mov (.mem (at_ .rdi 776)) (.reg .rax))       -- movq %rax, 776(%rdi) ; one more block
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax      ; accepted
  , ins .ret                                           -- ret
  , .label ".LblockReject"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax    ; rejected
  , ins .ret ]                                         -- ret

end GoldilocksAsm
