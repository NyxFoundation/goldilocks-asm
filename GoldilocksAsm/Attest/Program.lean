module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Program

/-! # The attestation duty of the FG: the assembly

The procedure that creates the attestation of a validator from a concrete state and records it in
the part of `Λ`, as a value of kraken's `Program` type. The `.s` output (the executable `emit`) uses
this very definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- A new item of the record, after the others: the height in `r9`, no `target`, no `lock` and no
timeout. `rdi` points to the concrete state, and `rax` and `r11` are written. The record must have
room for one more height. -/
def newHeight : List Directive :=
  [ ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rax
                                                       --   the number of heights
    -- leaq (%r11,%rax,8), %r11 ; eight times the number (r11 is 0)
  , ins (.lea .r11 ⟨some (.reg .r11), some ⟨.rax, .W64⟩, .int64 0⟩)
    -- leaq 6309176(%rdi,%r11,8), %r11 ; the new item
  , ins (.lea .r11 ⟨some (.reg .rdi), some ⟨.r11, .W64⟩, .int64 6309176⟩)
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.mov (.mem (at_ .rdi 6309168)) (.reg .rax))   -- movq %rax, 6309168(%rdi) ; one more height
  , ins (.mov (.mem (at_ .r11 0)) (.reg .r9))          -- movq %r9, (%r11)   ; the height
  , ins (.mov (.mem (at_ .r11 8)) (.imm (.int64 0)))   -- movq $0, 8(%r11)   ; no target
  , ins (.mov (.mem (at_ .r11 16)) (.imm (.int64 0)))  -- movq $0, 16(%r11)
  , ins (.mov (.mem (at_ .r11 24)) (.imm (.int64 0)))  -- movq $0, 24(%r11)  ; no lock
  , ins (.mov (.mem (at_ .r11 32)) (.imm (.int64 0)))  -- movq $0, 32(%r11)
  , ins (.mov (.mem (at_ .r11 40)) (.imm (.int64 0))) ] -- movq $0, 40(%r11) ; no timeout

/-- The implementation of the attestation duty of the FG (`fg_attest`) for `n` validators: x86-64
assembly inside Lean. It returns in `rax`

* 0 when it rejects the call: `v` is not below `n`, the concrete state has no block with the root
  `src`, it has no block whose root is `Th` of the chain state of that block, or the record has no
  room for what the attestation adds (a height, or a root of a timeout);
* 1 when there is no attestation to sign (`Store.attest` returns none);
* 2 when it wrote the attestation to the attestation output and recorded it in the part of `Λ`.

It writes the concrete state and the attestation output only when it returns 2.

The calling convention is System V AMD64 with four integer arguments: the pointer to the concrete
state in `rdi`, the validator `v` in `rsi`, the root `src` of the source in `rdx`, and the pointer
to the attestation output in `rcx`: six quadwords, in memory that does not overlap the concrete
state, with the layout of an item of the concrete state.

First `v` is compared with `n`. One loop finds the block with the root `src` (`.LattestSource`;
`r8` points to the block, `rax` counts the blocks left), and a second one the block whose root is
`Th` of its chain state, the entry (`.LattestEntry`). From there on `r8` points to the entry: its
chain state has the height `h` and the root `Th` the attestation names.

The height pair. `r11` says how it goes into the record: 1 as a new item, 0 as the `target` of the
height `h` the record already has, 2 as a timeout there. A loop finds the first item with the height
`h` (`.LattestHeight`; `rdx` points to the item, `rax` counts the items left). With no item the
attestation is a target vote. With one, there is no attestation when the item has a `lock` other
than `Th`, has the `target` `Th`, or has `Th` among the roots of its timeouts (`.LattestTimeout`).
Otherwise it is a target vote when the item has no `target`, and a timeout when it has one. A
timeout needs room for one more root in every item with the height (`.LattestTimeoutRoom`).

The finality pair (`.LattestFin`). The candidate goes to `r9` and `r10`: `hj` and `J` of the
entry when `hj` is not 0 and one below `h`, else the pending pair of the entry, if it has one
(`.LattestPending`). A loop finds the first item of the record with the height of the candidate
(`.LattestLock`). The record permits the candidate when there is no item, or the item has no
`target` other than its root, no root of a timeout, and no `lock` other than its root. A candidate
that is not permitted, or no candidate, is no finality pair (`.LattestNoFin`). `rdx` is then 1 when
the pair needs a new item, that is when there is no item and its height is not `h`, and else 0.

Then the room for new heights is checked (`.LattestRoom`, and `.LattestNoFin` when there is no
finality pair). From here on the call returns 2. The
flags and the finality pair go to the attestation output, and both ways meet at `.LattestWrite`,
which writes `v`, `h` and `Th` there, and bit 0 of the flags for a timeout.

The record of the height pair: a new item with nothing but the height, when one is needed
(`newHeight`), and then, in every item with the height `h` (`.LattestVote`), `Th` as the `target`
when the item has none, and else as one more root of a timeout. The record of the finality pair,
when bit 1 of the flags is set, goes the same way: a new item, when one is needed, and then the root
of the pair as the `lock` in every item with its height (`.LattestLockSet`).

The loops that write go over all the items, and do not stop at the first one with the height: the
representation invariant does not say that the heights of the items differ. -/
def attestProg (n : Nat) : Program :=
  [ .label "attest"
  , ins (.mov (.reg .rax) (.imm (.int64 (.ofNat n))))  -- movq $n, %rax
  , ins (.cmp (.reg .rsi) (.reg .rax))                 -- cmpq %rax, %rsi    ; CF := (v < n)
  , ins (.jcc .nc ".LattestReject")                    -- jae .LattestReject
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LattestReject")                     -- je .LattestReject
  , ins (.lea .r8 (at_ .rdi 816))                      -- leaq 816(%rdi), %r8 ; the first block
  , .label ".LattestSource"
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .rdx))          -- cmpq %rdx, (%r8)   ; ZF := the source
  , ins (.jcc .z ".LattestSourceFound")                -- je .LattestSourceFound
  , ins (.add (.reg .r8) (.imm (.int64 393336)))       -- addq $393336, %r8  ; the next block
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LattestSource")                    -- jne .LattestSource
    -- jmp .LattestReject
  , ins (.jmp (.rel (.sub (.label ".LattestReject") .after_current_instruction)))
  , .label ".LattestSourceFound"
  , ins (.mov (.reg .rdx) (.mem (at_ .r8 48)))         -- movq 48(%r8), %rdx ; Th of the source
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.lea .r8 (at_ .rdi 816))                      -- leaq 816(%rdi), %r8 ; the first block
  , .label ".LattestEntry"
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .rdx))          -- cmpq %rdx, (%r8)   ; ZF := the entry
  , ins (.jcc .z ".LattestEntryFound")                 -- je .LattestEntryFound
  , ins (.add (.reg .r8) (.imm (.int64 393336)))       -- addq $393336, %r8  ; the next block
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LattestEntry")                     -- jne .LattestEntry
    -- jmp .LattestReject
  , ins (.jmp (.rel (.sub (.label ".LattestReject") .after_current_instruction)))
  , .label ".LattestEntryFound"
  , ins (.mov (.reg .r9) (.mem (at_ .r8 40)))          -- movq 40(%r8), %r9 ; h of the entry
  , ins (.mov (.reg .r11) (.imm (.int64 1)))           -- movq $1, %r11   ; a new item for h
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rax
                                                       --   the number of heights
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LattestFin")                        -- je .LattestFin
  , ins (.lea .rdx (at_ .rdi 6309176))                 -- leaq 6309176(%rdi), %rdx
                                                       --   the first item of the record
  , .label ".LattestHeight"
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r9))          -- cmpq %r9, (%rdx) ; ZF := the height
  , ins (.jcc .z ".LattestHeightFound")                -- je .LattestHeightFound
  , ins (.add (.reg .rdx) (.imm (.int64 64)))          -- addq $64, %rdx  ; the next item
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LattestHeight")                    -- jne .LattestHeight
    -- jmp .LattestFin
  , ins (.jmp (.rel (.sub (.label ".LattestFin") .after_current_instruction)))
  , .label ".LattestHeightFound"
  , ins (.mov (.reg .r10) (.mem (at_ .r8 48)))         -- movq 48(%r8), %r10 ; Th of the entry
  , ins (.cmp (.mem (at_ .rdx 24)) (.imm (.int64 0)))  -- cmpq $0, 24(%rdx) ; ZF := no lock
  , ins (.jcc .z ".LattestTarget")                     -- je .LattestTarget
  , ins (.cmp (.mem (at_ .rdx 32)) (.reg .r10))        -- cmpq %r10, 32(%rdx) ; ZF := the lock is Th
  , ins (.jcc .nz ".LattestAbstain")                   -- jne .LattestAbstain
  , .label ".LattestTarget"
  , ins (.xor (.reg .r11) (.reg .r11))                 -- xorq %r11, %r11 ; a target vote
  , ins (.cmp (.mem (at_ .rdx 8)) (.imm (.int64 0)))   -- cmpq $0, 8(%rdx) ; ZF := no target
  , ins (.jcc .z ".LattestTimeouts")                   -- je .LattestTimeouts
  , ins (.cmp (.mem (at_ .rdx 16)) (.reg .r10))        -- cmpq %r10, 16(%rdx)
                                                       --   ZF := the target is Th
  , ins (.jcc .z ".LattestAbstain")                    -- je .LattestAbstain
  , ins (.mov (.reg .r11) (.imm (.int64 2)))           -- movq $2, %r11   ; a timeout
  , .label ".LattestTimeouts"
  , ins (.mov (.reg .rax) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rax
                                                       --   the number of roots of timeouts
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LattestTimeoutRoom")                -- je .LattestTimeoutRoom
  , ins (.add (.reg .rdx) (.imm (.int64 48)))          -- addq $48, %rdx  ; the first root
  , .label ".LattestTimeout"
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r10))         -- cmpq %r10, (%rdx) ; ZF := it is Th
  , ins (.jcc .z ".LattestAbstain")                    -- je .LattestAbstain
  , ins (.add (.reg .rdx) (.imm (.int64 8)))           -- addq $8, %rdx   ; the next root
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LattestTimeout")                   -- jne .LattestTimeout
  , .label ".LattestTimeoutRoom"
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11 ; ZF := a target vote
  , ins (.jcc .z ".LattestFin")                        -- je .LattestFin
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rax
                                                       --   the number of heights
  , ins (.lea .rdx (at_ .rdi 6309176))                 -- leaq 6309176(%rdi), %rdx
                                                       --   the first item of the record
  , .label ".LattestTimeoutItem"
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r9))          -- cmpq %r9, (%rdx) ; ZF := the height
  , ins (.jcc .nz ".LattestTimeoutNext")               -- jne .LattestTimeoutNext
  , ins (.cmp (.mem (at_ .rdx 40)) (.imm (.int64 2)))  -- cmpq $2, 40(%rdx)
                                                       --   CF := room for one more root
  , ins (.jcc .nc ".LattestReject")                    -- jae .LattestReject
  , .label ".LattestTimeoutNext"
  , ins (.add (.reg .rdx) (.imm (.int64 64)))          -- addq $64, %rdx  ; the next item
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LattestTimeoutItem")               -- jne .LattestTimeoutItem
  , .label ".LattestFin"
  , ins (.mov (.reg .r9) (.mem (at_ .r8 72)))          -- movq 72(%r8), %r9 ; hj of the entry
  , ins (.test (.reg .r9) (.reg .r9))                  -- testq %r9, %r9
  , ins (.jcc .z ".LattestPending")                    -- je .LattestPending
  , ins (.mov (.reg .rax) (.mem (at_ .r8 40)))         -- movq 40(%r8), %rax ; h of the entry
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LattestPending")                    -- je .LattestPending
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.cmp (.reg .rax) (.reg .r9))                  -- cmpq %r9, %rax  ; ZF := (hj + 1 = h)
  , ins (.jcc .nz ".LattestPending")                   -- jne .LattestPending
  , ins (.mov (.reg .r10) (.mem (at_ .r8 64)))         -- movq 64(%r8), %r10 ; J of the entry
    -- jmp .LattestPermit
  , ins (.jmp (.rel (.sub (.label ".LattestPermit") .after_current_instruction)))
  , .label ".LattestPending"
  , ins (.cmp (.mem (at_ .r8 96)) (.imm (.int64 0)))   -- cmpq $0, 96(%r8) ; ZF := no pending pair
  , ins (.jcc .z ".LattestNoFin")                      -- je .LattestNoFin
  , ins (.mov (.reg .r9) (.mem (at_ .r8 104)))         -- movq 104(%r8), %r9 ; its height
  , ins (.mov (.reg .r10) (.mem (at_ .r8 112)))        -- movq 112(%r8), %r10 ; its root
  , .label ".LattestPermit"
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rax
                                                       --   the number of heights
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LattestLockNone")                   -- je .LattestLockNone
  , ins (.lea .rdx (at_ .rdi 6309176))                 -- leaq 6309176(%rdi), %rdx
                                                       --   the first item of the record
  , .label ".LattestLock"
  , ins (.cmp (.mem (at_ .rdx 0)) (.reg .r9))          -- cmpq %r9, (%rdx) ; ZF := the height
  , ins (.jcc .z ".LattestLockFound")                  -- je .LattestLockFound
  , ins (.add (.reg .rdx) (.imm (.int64 64)))          -- addq $64, %rdx  ; the next item
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LattestLock")                      -- jne .LattestLock
  , .label ".LattestLockNone"
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx ; no new item
  , ins (.cmp (.mem (at_ .r8 40)) (.reg .r9))          -- cmpq %r9, 40(%r8)
                                                       --   ZF := the two heights are equal
  , ins (.jcc .z ".LattestRoom")                       -- je .LattestRoom
  , ins (.mov (.reg .rdx) (.imm (.int64 1)))           -- movq $1, %rdx   ; a new item for the pair
    -- jmp .LattestRoom
  , ins (.jmp (.rel (.sub (.label ".LattestRoom") .after_current_instruction)))
  , .label ".LattestLockFound"
  , ins (.cmp (.mem (at_ .rdx 8)) (.imm (.int64 0)))   -- cmpq $0, 8(%rdx) ; ZF := no target
  , ins (.jcc .z ".LattestPermitTimeout")              -- je .LattestPermitTimeout
  , ins (.cmp (.mem (at_ .rdx 16)) (.reg .r10))        -- cmpq %r10, 16(%rdx)
                                                       --   ZF := the target is the root
  , ins (.jcc .nz ".LattestNoFin")                     -- jne .LattestNoFin
  , .label ".LattestPermitTimeout"
  , ins (.cmp (.mem (at_ .rdx 40)) (.imm (.int64 0)))  -- cmpq $0, 40(%rdx) ; ZF := no timeout
  , ins (.jcc .nz ".LattestNoFin")                     -- jne .LattestNoFin
  , ins (.cmp (.mem (at_ .rdx 24)) (.imm (.int64 0)))  -- cmpq $0, 24(%rdx) ; ZF := no lock
  , ins (.jcc .z ".LattestPermitted")                  -- je .LattestPermitted
  , ins (.cmp (.mem (at_ .rdx 32)) (.reg .r10))        -- cmpq %r10, 32(%rdx)
                                                       --   ZF := the lock is the root
  , ins (.jcc .nz ".LattestNoFin")                     -- jne .LattestNoFin
  , .label ".LattestPermitted"
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx ; no new item
  , .label ".LattestRoom"
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rax
                                                       --   the number of heights
  , ins (.add (.reg .rax) (.reg .rdx))                 -- addq %rdx, %rax
                                                       --   with the new item for the pair
  , ins (.cmp (.reg .r11) (.imm (.int64 1)))           -- cmpq $1, %r11   ; ZF := a new item for h
  , ins (.jcc .nz ".LattestRoomChecked")               -- jne .LattestRoomChecked
  , ins (.inc (.reg .rax))                             -- incq %rax
  , .label ".LattestRoomChecked"
  , ins (.cmp (.reg .rax) (.imm (.int64 5)))           -- cmpq $5, %rax   ; CF := they fit
  , ins (.jcc .nc ".LattestReject")                    -- jae .LattestReject
  , ins (.mov (.mem (at_ .rcx 24)) (.imm (.int64 2)))  -- movq $2, 24(%rcx)
                                                       --   the flags quadword: a finality pair
  , ins (.mov (.mem (at_ .rcx 32)) (.reg .r9))         -- movq %r9, 32(%rcx)
  , ins (.mov (.mem (at_ .rcx 40)) (.reg .r10))        -- movq %r10, 40(%rcx)
    -- jmp .LattestWrite
  , ins (.jmp (.rel (.sub (.label ".LattestWrite") .after_current_instruction)))
  , .label ".LattestNoFin"
  , ins (.cmp (.reg .r11) (.imm (.int64 1)))           -- cmpq $1, %r11   ; ZF := a new item for h
  , ins (.jcc .nz ".LattestNoFinOut")                  -- jne .LattestNoFinOut
  , ins (.cmp (.mem (at_ .rdi 6309168)) (.imm (.int64 4))) -- cmpq $4, 6309168(%rdi)
                                                       --   CF := room for a new item
  , ins (.jcc .nc ".LattestReject")                    -- jae .LattestReject
  , .label ".LattestNoFinOut"
  , ins (.mov (.mem (at_ .rcx 24)) (.imm (.int64 0)))  -- movq $0, 24(%rcx)
                                                       --   the flags quadword: no finality pair
  , ins (.mov (.mem (at_ .rcx 32)) (.imm (.int64 0)))  -- movq $0, 32(%rcx)
  , ins (.mov (.mem (at_ .rcx 40)) (.imm (.int64 0)))  -- movq $0, 40(%rcx)
  , .label ".LattestWrite"
  , ins (.mov (.mem (at_ .rcx 0)) (.reg .rsi))         -- movq %rsi, (%rcx) ; val
  , ins (.mov (.reg .r9) (.mem (at_ .r8 40)))          -- movq 40(%r8), %r9 ; h of the entry
  , ins (.mov (.mem (at_ .rcx 8)) (.reg .r9))          -- movq %r9, 8(%rcx)
  , ins (.mov (.reg .r10) (.mem (at_ .r8 48)))         -- movq 48(%r8), %r10 ; Th of the entry
  , ins (.mov (.mem (at_ .rcx 16)) (.reg .r10))        -- movq %r10, 16(%rcx)
  , ins (.test (.reg .r11) (.reg .r11))                -- testq %r11, %r11
  , ins (.jcc .z ".LattestVotes")                      -- je .LattestVotes
  , ins (.cmp (.reg .r11) (.imm (.int64 2)))           -- cmpq $2, %r11   ; ZF := a timeout
  , ins (.jcc .nz ".LattestNewHeight")                 -- jne .LattestNewHeight
  , ins (.mov (.reg .rax) (.mem (at_ .rcx 24)))        -- movq 24(%rcx), %rax ; the flags quadword
  , ins (.or (.reg .rax) (.imm (.int64 1)))            -- orq $1, %rax    ; a timeout
  , ins (.mov (.mem (at_ .rcx 24)) (.reg .rax))        -- movq %rax, 24(%rcx)
    -- jmp .LattestVotes
  , ins (.jmp (.rel (.sub (.label ".LattestVotes") .after_current_instruction)))
  , .label ".LattestNewHeight" ] ++ newHeight ++
  [ .label ".LattestVotes"
  , ins (.mov (.reg .rsi) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rsi
                                                       --   the number of heights
  , ins (.lea .r11 (at_ .rdi 6309176))                 -- leaq 6309176(%rdi), %r11
                                                       --   the first item of the record
  , .label ".LattestVote"
  , ins (.cmp (.mem (at_ .r11 0)) (.reg .r9))          -- cmpq %r9, (%r11) ; ZF := the height
  , ins (.jcc .nz ".LattestVoteNext")                  -- jne .LattestVoteNext
  , ins (.cmp (.mem (at_ .r11 8)) (.imm (.int64 0)))   -- cmpq $0, 8(%r11) ; ZF := no target
  , ins (.jcc .nz ".LattestVoteTimeout")               -- jne .LattestVoteTimeout
  , ins (.mov (.mem (at_ .r11 8)) (.imm (.int64 1)))   -- movq $1, 8(%r11) ; a target:
  , ins (.mov (.mem (at_ .r11 16)) (.reg .r10))        -- movq %r10, 16(%r11) ; Th
    -- jmp .LattestVoteNext
  , ins (.jmp (.rel (.sub (.label ".LattestVoteNext") .after_current_instruction)))
  , .label ".LattestVoteTimeout"
  , ins (.mov (.reg .rax) (.mem (at_ .r11 40)))        -- movq 40(%r11), %rax
                                                       --   the number of roots of timeouts
    -- movq %r10, 48(%r11,%rax,8) ; Th, one more root
  , ins (.mov (.mem ⟨some (.reg .r11), some ⟨.rax, .W64⟩, .int64 48⟩) (.reg .r10))
  , ins (.inc (.reg .rax))                             -- incq %rax
  , ins (.mov (.mem (at_ .r11 40)) (.reg .rax))        -- movq %rax, 40(%r11)
  , .label ".LattestVoteNext"
  , ins (.add (.reg .r11) (.imm (.int64 64)))          -- addq $64, %r11  ; the next item
  , ins (.dec (.reg .rsi))                             -- decq %rsi
  , ins (.jcc .nz ".LattestVote")                      -- jne .LattestVote
  , ins (.mov (.reg .rax) (.mem (at_ .rcx 24)))        -- movq 24(%rcx), %rax ; the flags quadword
  , ins (.test (.reg .rax) (.imm (.int64 2)))          -- testq $2, %rax  ; ZF := no finality pair
  , ins (.jcc .z ".LattestDone")                       -- je .LattestDone
  , ins (.mov (.reg .r9) (.mem (at_ .rcx 32)))         -- movq 32(%rcx), %r9
                                                       --   the height of the finality pair
  , ins (.test (.reg .rdx) (.reg .rdx))                -- testq %rdx, %rdx ; ZF := no new item
  , ins (.jcc .z ".LattestLocks") ] ++ newHeight ++    -- je .LattestLocks
  [ .label ".LattestLocks"
  , ins (.mov (.reg .r10) (.mem (at_ .rcx 40)))        -- movq 40(%rcx), %r10
                                                       --   the root of the finality pair
  , ins (.mov (.reg .rsi) (.mem (at_ .rdi 6309168)))   -- movq 6309168(%rdi), %rsi
                                                       --   the number of heights
  , ins (.lea .r11 (at_ .rdi 6309176))                 -- leaq 6309176(%rdi), %r11
                                                       --   the first item of the record
  , .label ".LattestLockSet"
  , ins (.cmp (.mem (at_ .r11 0)) (.reg .r9))          -- cmpq %r9, (%r11) ; ZF := the height
  , ins (.jcc .nz ".LattestLockNext")                  -- jne .LattestLockNext
  , ins (.mov (.mem (at_ .r11 24)) (.imm (.int64 1)))  -- movq $1, 24(%r11) ; a lock:
  , ins (.mov (.mem (at_ .r11 32)) (.reg .r10))        -- movq %r10, 32(%r11) ; the root
  , .label ".LattestLockNext"
  , ins (.add (.reg .r11) (.imm (.int64 64)))          -- addq $64, %r11  ; the next item
  , ins (.dec (.reg .rsi))                             -- decq %rsi
  , ins (.jcc .nz ".LattestLockSet")                   -- jne .LattestLockSet
  , .label ".LattestDone"
  , ins (.mov (.reg .rax) (.imm (.int64 2)))           -- movq $2, %rax
  , ins .ret                                           -- ret
  , .label ".LattestAbstain"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins .ret                                           -- ret
  , .label ".LattestReject"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins .ret ]                                         -- ret

/-! The byte offsets of this procedure in a concrete state, tied to the constants of the layout:
`h`, `Th`, `J`, `hj`, the number of pending pairs and the pending pair in a block, the number of
heights of the record, its first item, the size of an item, and the capacities. -/

example : 8 * (3 + 2) = 40 ∧ 8 * (3 + 3) = 48 ∧ 8 * (3 + 5) = 64 ∧ 8 * (3 + 6) = 72 ∧
    8 * (3 + 9) = 96 := ⟨rfl, rfl, rfl, rfl, rfl⟩
example : 8 * recordAt = 6309168 ∧ 8 * recordItemAt 0 = 6309176 ∧ 8 * recordQwords = 64 :=
  ⟨rfl, rfl, rfl⟩
example : recordCapacity = 4 ∧ recordCapacity + 1 = 5 ∧ timeoutCapacity = 2 := ⟨rfl, rfl, rfl⟩

end GoldilocksAsm
