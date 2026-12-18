module


/-! # The layout of a concrete state, of the arguments and of the outputs

The procedures work on memory the caller owns: a concrete state, which they share, for a block a
block argument and an AC payload argument, and for the FG frame and the tick of a node an output.
This file fixes how many quadwords each has and what each quadword holds. Everything else — the
assembly, the reading of the quadwords as values of the abstract specification, the proofs — refers
to these constants. -/

@[expose] public section

namespace GoldilocksAsm

/-! ## The layout of a concrete state

A concrete state is `stateQwords` quadwords. The procedures share it. It has four parts, in this
order: the part of `Σ` (`sigmaQwords` quadwords), the metadata of the blocks, the part of `Λ`, and
the part of `𝒜`.

The part of `Σ`:

| quadwords | contents |
|---|---|
| 0 | the number of attestations |
| 1 … 96 | `attCapacity` items of `itemQwords` quadwords: the attestations |
| 97 | the number of blocks |
| 98, 99 | the roots of `F` and `J` |
| 100, 101 | `hj` and `hmax` |
| 102 … | `blockCapacity` items of `blockQwords` quadwords: the blocks |

One item of a block is its `root`, one quadword that is 1 when it has a parent, the `parent`, and
its chain state in `chainQwords` quadwords: `L`, `s`, `h`, `Th`, `ThSlot`, `J`, `hj`, `F`, `hF`,
the number of pending pairs (0 or 1), the pending pair, and three sets of validators (`target`,
`prog`, and `fin` at the pending height) of `setQwords` quadwords each, one bit for each
validator. -/

/-- The capacity of a concrete state for attestations: the number of attestations it can hold. -/
def attCapacity : Nat := 16

/-- The number of quadwords of one item of a concrete state: `val`, `h`, `T`, the flags (bit 0:
timeout, bit 1: a finality pair is present; not the x86-64 flags), and the two values of the
finality pair. -/
def itemQwords : Nat := 6

/-- The number of quadwords of the attestations of a concrete state: their number, then the
items. -/
def attQwords : Nat := 1 + itemQwords * attCapacity

/-- The upper bound on the number of validators that a set of validators in a concrete state has a
bit for. -/
def validatorLimit : Nat := 2 ^ 20

/-- The number of quadwords of a set of validators: one bit for each validator. -/
def setQwords : Nat := validatorLimit / 64

/-- The number of quadwords of a chain state: twelve quadwords and three sets of validators. -/
def chainQwords : Nat := 12 + 3 * setQwords

/-- The number of quadwords of one block of a concrete state: `root`, whether it has a parent,
`parent`, and the chain state. -/
def blockQwords : Nat := 3 + chainQwords

/-- The capacity of a concrete state for blocks: the number of blocks it can hold. -/
def blockCapacity : Nat := 16

/-- The capacity of one block for attestations: the number of attestations a block can carry. -/
def blockAttCapacity : Nat := 8

/-- The number of quadwords of the part of `Σ` of a concrete state: the attestations, the number of
blocks, the roots of `F` and `J`, `hj`, `hmax`, and the blocks. -/
def sigmaQwords : Nat := attQwords + 5 + blockQwords * blockCapacity

/-! ### The metadata of the blocks

It starts at the quadword `metaAt 0`: `blockCapacity` items of `metaQwords` quadwords, the item at
index `i` for the block at index `i` of the part of `Σ`.

| quadwords of one item | contents |
|---|---|
| 0 | `slot` |
| 1 | the number of attestations the block carried |
| 2 … 49 | `blockAttCapacity` items of `itemQwords` quadwords: those attestations |
| 50 | the number of declared head votes |
| 51 … 114 | `declCapacity` items of `declQwords` quadwords: the declared head votes |
| 115, 116 | the kind of the time the block was received (`blockStamp`), and the time |

One declared head vote is `val`, `slot`, `head`, and one quadword that is not 0 when the vote is
also in the support. The kind of a time is 0 for −∞, 1 for a finite time and 2 for +∞. -/

/-- The capacity of one block for declared head votes. -/
def declCapacity : Nat := 16

/-- The number of quadwords of one declared head vote: `val`, `slot`, `head`, and the support
flag. -/
def declQwords : Nat := 4

/-- In the metadata of one block, the quadword of the number of declared head votes. -/
def metaDeclAt : Nat := 2 + itemQwords * blockAttCapacity

/-- In the metadata of one block, the quadword of the kind of the time the block was received. -/
def metaStampAt : Nat := metaDeclAt + 1 + declQwords * declCapacity

/-- The number of quadwords of the metadata of one block. -/
def metaQwords : Nat := metaStampAt + 2

/-- The index of the first quadword of the metadata of the block at index `i`. -/
def metaAt (i : Nat) : Nat := sigmaQwords + metaQwords * i

/-! ### The part of `Λ`

It starts at the quadword `recordAt`: the number of heights, then `recordCapacity` items of
`recordQwords` quadwords.

| quadwords of one item | contents |
|---|---|
| 0 | the height |
| 1, 2 | one quadword that is not 0 when there is a `target`, and the `target` |
| 3, 4 | one quadword that is not 0 when there is a `lock`, and the `lock` |
| 5 | the number of roots of the timeouts |
| 6, 7 | `timeoutCapacity` quadwords: those roots |
-/

/-- The capacity of a concrete state for heights of the record. -/
def recordCapacity : Nat := 4

/-- The capacity of one height of the record for roots of timeouts. -/
def timeoutCapacity : Nat := 2

/-- The number of quadwords of one height of the record. -/
def recordQwords : Nat := 6 + timeoutCapacity

/-- The quadword of a concrete state at which the part of `Λ` starts: the number of heights. -/
def recordAt : Nat := metaAt blockCapacity

/-- The index of the first quadword of the item at index `i` of the part of `Λ`. -/
def recordItemAt (i : Nat) : Nat := recordAt + 1 + recordQwords * i

/-! ### The part of `𝒜`

It starts at the quadword `acAt`.

| quadwords, from `acAt` | contents |
|---|---|
| 0 | `m`: the current slot |
| 1 … 49 | the pool of votes of the slot `m − 1`: their number, then `voteCapacity` items |
| 50 … 98 | the pool of votes of the slot `m`, in the same layout |
| 99 … 114 | `saved` of the slots `m − lockWindowLimit` … `m − 1`, the oldest first |
| 115 | the number of locks |
| 116 … 179 | `lockCapacity` items of `lockQwords` quadwords: `block`, `slot`, `fast`, `expiry` |
| 180 | `latest_confirmed` |
| 181, 182 | one quadword that is not 0 when there is a `voted_slot`, and the slot |
| 183, 184 | one quadword that is not 0 when there is a `restart_time`, and the time |

One vote of a pool is `voteQwords` quadwords: `val`, `head`, and the time it was accepted, in the
order of acceptance. One slot of `saved` is one quadword that is not 0 when there is one, and the
root. -/

/-- The capacity of the pool of votes of one slot. -/
def voteCapacity : Nat := 16

/-- The number of quadwords of one vote of a pool: `val`, `head`, and the time it was accepted. -/
def voteQwords : Nat := 3

/-- The number of quadwords of the pool of votes of one slot: the number of votes, then the
items. -/
def poolQwords : Nat := 1 + voteQwords * voteCapacity

/-- The upper bound on the lock window `k`: the number of slots a concrete state keeps `saved`
for. -/
def lockWindowLimit : Nat := 8

/-- The upper bound on times: a call whose time `t`, or whose `4Δ·(s + k + 2)` for its slot `s`,
reaches it is rejected. -/
def timeLimit : Nat := 2 ^ 62

/-- The capacity of a concrete state for locks. -/
def lockCapacity : Nat := 16

/-- The number of quadwords of one lock: `block`, `slot`, `fast`, `expiry`. -/
def lockQwords : Nat := 4

/-- The quadword of a concrete state at which the part of `𝒜` starts: `m`. -/
def acAt : Nat := recordItemAt recordCapacity

/-- The quadword of the number of votes of the pool of the slot `m − 1` (`k` = 0) or `m`
(`k` = 1). -/
def poolAt (k : Nat) : Nat := acAt + 1 + poolQwords * k

/-- The quadword at which `saved` starts. -/
def savedAt : Nat := poolAt 2

/-- The quadword of the number of locks. -/
def locksAt : Nat := savedAt + 2 * lockWindowLimit

/-- The quadword of `latest_confirmed`. -/
def latestConfirmedAt : Nat := locksAt + 1 + lockQwords * lockCapacity

/-- The quadword that says whether there is a `voted_slot`. -/
def votedSlotAt : Nat := latestConfirmedAt + 1

/-- The quadword that says whether there is a `restart_time`. -/
def restartTimeAt : Nat := votedSlotAt + 2

/-- The number of quadwords of a concrete state: the part of `Σ`, the metadata of the blocks, the
part of `Λ`, and the part of `𝒜`. -/
def stateQwords : Nat := restartTimeAt + 2

/-! ## The layout of a block argument

A block argument is `argQwords` quadwords, in memory that does not overlap the concrete state.

| quadwords | contents |
|---|---|
| 0 | `root` |
| 1, 2 | one quadword that is not 0 when the block has a parent, and the `parent` |
| 3 | `slot` |
| 4 | `proposer` |
| 5 | the number of attestations the block carries |
| 6 … 53 | `blockAttCapacity` items of `itemQwords` quadwords: the attestations |

The items have the layout of the items of a concrete state. -/

/-- The number of quadwords of a block argument: `root`, whether it has a parent, `parent`, `slot`,
`proposer`, the number of attestations, then the items. -/
def argQwords : Nat := 6 + itemQwords * blockAttCapacity

/-! ## The layout of an AC payload argument

An AC payload argument is `payloadQwords` quadwords, in memory that overlaps neither the concrete
state nor the block argument.

| quadwords | contents |
|---|---|
| 0 | the number of declared head votes |
| 1 … 64 | `declCapacity` items of `declQwords` quadwords: the declared head votes |

The items have the layout of the declared head votes in the metadata of a block. The procedure of
`ac_proposal` writes the payload it returns in the same layout. -/

/-- The number of quadwords of an AC payload argument: the number of declared head votes, then the
items. -/
def payloadQwords : Nat := 1 + declQwords * declCapacity

/-! ## The layout of a frame output

A frame output is `frameQwords` quadwords, in memory that does not overlap the concrete state. The
procedure of the FG frame writes the frame there.

| quadwords | contents |
|---|---|
| 0 | the number of blocks of the tree |
| 1 | the root of `F` |
| 2 | the number of viable heads |
| 3 … 50 | `blockCapacity` items of `frameItemQwords` quadwords: the blocks of the tree |
| 51 … 66 | `blockCapacity` quadwords: the roots of the viable heads |

One item of a block of the tree is the first three quadwords of its item in the concrete state: its
`root`, one quadword that is not 0 when it has a parent, and the `parent`. The blocks of the tree
are the newest first, the viable heads the oldest first. -/

/-- The number of quadwords of one block of the tree in a frame output: `root`, whether it has a
parent, and `parent`. -/
def frameItemQwords : Nat := 3

/-- The quadword of a frame output at which the roots of the viable heads start. -/
def frameHeadsAt : Nat := 3 + frameItemQwords * blockCapacity

/-- The number of quadwords of a frame output: the number of blocks of the tree, the root of `F`,
the number of viable heads, the blocks of the tree, and the roots of the viable heads. -/
def frameQwords : Nat := frameHeadsAt + blockCapacity

/-! ## The layout of a tick output

A tick output is `tickQwords` quadwords, in memory that does not overlap the concrete state. The
procedure of the node handler of a tick writes there what the handler emits and returns.

| quadwords | contents |
|---|---|
| 0, 1 | one quadword that is not 0 when `ac_on_tick` emits a vote, and the `head` of the vote |
| 2, 3 | the same for the vote `ac_on_block` emits when the proposed block is received |
| 4 | one quadword that is not 0 when a block is proposed |
| 5 … 58 | the block, with the layout of a block argument |
| 59 … 123 | its AC payload, with the layout of an AC payload argument |
| 124, 125 | one quadword that is not 0 when `ac_to_fg` returns a block, and the root of the block |
| 126 | one quadword that is not 0 when an attestation is signed |
| 127 … 132 | the attestation, with the layout of an item of a concrete state |

The votes are those of the validator of the call in its slot. -/

/-- The quadword of a tick output at which the proposed block starts. -/
def tickBlockAt : Nat := 5

/-- The quadword of a tick output at which the AC payload of the proposed block starts. -/
def tickPayloadAt : Nat := tickBlockAt + argQwords

/-- The quadword of a tick output that says whether `ac_to_fg` returns a block. -/
def tickSourceAt : Nat := tickPayloadAt + payloadQwords

/-- The quadword of a tick output at which the attestation starts. -/
def tickAttAt : Nat := tickSourceAt + 3

/-- The number of quadwords of a tick output. -/
def tickQwords : Nat := tickAttAt + itemQwords

/-! ## The layout of a block table

A block table is `tableQwords` quadwords of memory that does not overlap the concrete state. The
subroutines the calls of the AC share fill it from a concrete state and then read the tree of the
frame in it. A set of blocks is one quadword: the bit `i` is set when the block at index `i` of the
concrete state is in the set.

| quadwords | contents |
|---|---|
| 0 … 15 | for the block at each index, the set of the block and its ancestors |
| 16 | the empty set: the entry of the index that stands for no block |
| 17 | the blocks of the tree of the frame: those of which `F` is an ancestor |
| 18 | the viable heads |
| 19 | the viable tree: the blocks of the tree of the frame that are ancestors of a viable head |
| 20 | the ancestor candidates: the ancestors of `F` and the viable tree |

The index `blockCapacity` stands for no block. -/

/-- The quadword of a block table that holds the blocks of the tree of the frame. -/
def tableFrameAt : Nat := blockCapacity + 1

/-- The quadword of a block table that holds the viable heads. -/
def tableHeadsAt : Nat := tableFrameAt + 1

/-- The quadword of a block table that holds the viable tree. -/
def tableViableAt : Nat := tableHeadsAt + 1

/-- The quadword of a block table that holds the ancestor candidates. -/
def tableCandidatesAt : Nat := tableViableAt + 1

/-- The number of quadwords of a block table. -/
def tableQwords : Nat := tableCandidatesAt + 1

/-! ## The layout of a view table

A view table is `viewQwords` quadwords right after a block table, in the same memory: a subroutine
that counts votes gets both by one pointer, that of the block table. It holds a view of the votes of
one slot, each vote once.

| quadwords, from `viewAt` | contents |
|---|---|
| 0 | the number of votes |
| 1 … | `viewCapacity` items of `viewItemQwords` quadwords: the votes |

One vote is its `val`, its `head`, the index of the block of the concrete state with the root `head`
(`blockCapacity` when the concrete state has none), and its flags. The bit 0 of the flags is set
when the vote is in the support of the view, the bit 1 when the view has another vote of its
validator, and the bit 2 when no vote before it in the table is of its validator. The bits 1 and 2
are set once the table has all its votes. -/

/-- The capacity of a view table: the votes of one pool, and the declared head votes of all the
blocks. -/
def viewCapacity : Nat := voteCapacity + blockCapacity * declCapacity

/-- The number of quadwords of one vote of a view table: `val`, `head`, the index of the block of
its head, and its flags. -/
def viewItemQwords : Nat := 4

/-- The quadword, counted from the first one of the block table, of the number of votes of the
view table after it. -/
def viewAt : Nat := tableQwords

/-- The number of quadwords of a view table: the number of votes, then the items. -/
def viewQwords : Nat := 1 + viewItemQwords * viewCapacity

/-! ## The layout of a lock table

A lock table is `lockTableQwords` quadwords right after a view table, in the same memory. It holds
the locks a call of the AC works on: the call copies the locks of the concrete state there, changes
them there, and writes them back at its end when they fit in the concrete state. Between the two a
call can hold more locks than a concrete state: each of its two optimistic confirmations can add
one, and the confirmation update of a tick, which runs at another time than the voting transition,
two.

| quadwords, from `lockTableAt` | contents |
|---|---|
| 0 | the number of locks |
| 1 … | `lockTableCapacity` items of `lockQwords` quadwords: the locks |

One lock is as in a concrete state, with 1 for a fast one and 0 for one that is not. -/

/-- The capacity of a lock table: the locks of a concrete state, and the two a call can add to
them. -/
def lockTableCapacity : Nat := lockCapacity + 2

/-- The quadword, counted from the first one of the block table, of the number of locks of the
lock table after the view table. -/
def lockTableAt : Nat := viewAt + viewQwords

/-- The number of quadwords of a lock table: the number of locks, then the items. -/
def lockTableQwords : Nat := 1 + lockQwords * lockTableCapacity

/-! ## The stack of a call

A call that writes a concrete state before it knows whether it rejects keeps a copy of what it can
write on its stack, and writes the copy back when it rejects. -/

/-- The number of quadwords of a copy of what a call of the AC can write: the part of `𝒜`, and the
kind and the time of each item of the metadata of the blocks. -/
def acCopyQwords : Nat := stateQwords - acAt + 2 * blockCapacity

/-- The number of quadwords of a copy of what a block changes outside these: the quadwords before
the blocks, one block, and its metadata. -/
def blockCopyQwords : Nat := attQwords + 5 + blockQwords + metaQwords

/-- The number of bytes of stack a call that can vote takes for its block table, its view table, its
lock table and its copy. -/
def callFrameBytes : Nat := 8 * (lockTableAt + lockTableQwords + acCopyQwords)

/-! ## The byte offsets in the assembly

The assembly reaches into a concrete state, a block argument and a frame output by byte offsets from
their pointers, written as literals. Each is a quadword index of the layouts above times eight;
these checks tie the literals to the constants. -/

-- In a concrete state: the number of blocks, the roots of `F` and `J`, `hj`, `hmax`, and the first
-- block.
example : 8 * attQwords = 776 := rfl
example : 8 * (attQwords + 1) = 784 := rfl
example : 8 * (attQwords + 2) = 792 := rfl
example : 8 * (attQwords + 3) = 800 := rfl
example : 8 * (attQwords + 4) = 808 := rfl
example : 8 * (attQwords + 5) = 816 := rfl

-- The parts of a concrete state after the part of `Σ`, and the size of a concrete state.
example : sigmaQwords = 786774 ∧ metaQwords = 117 ∧ recordAt = 788646 ∧ acAt = 788679 :=
  ⟨rfl, rfl, rfl, rfl⟩
example : latestConfirmedAt = acAt + 180 ∧ stateQwords = acAt + 185 := ⟨rfl, rfl⟩

-- From one item to the next, and from one block to the next.
example : 8 * itemQwords = 48 := rfl
example : 8 * blockQwords = 393336 := rfl

-- In a block argument: the number of attestations, and the first item.
example : 8 * 5 = 40 ∧ 8 * (argQwords - itemQwords * blockAttCapacity) = 48 := ⟨rfl, rfl⟩

-- In a block of a concrete state: `h` of its chain state.
example : 8 * (3 + 2) = 40 := rfl

-- In a frame output: the root of `F`, the number of viable heads, the first block of the tree,
-- from one block of the tree to the next, and the first viable head.
example : 8 * 1 = 8 ∧ 8 * 2 = 16 ∧ 8 * 3 = 24 := ⟨rfl, rfl, rfl⟩
example : 8 * frameItemQwords = 24 := rfl
example : 8 * frameHeadsAt = 408 := rfl

end GoldilocksAsm
