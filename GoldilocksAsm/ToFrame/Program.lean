module

public import GoldilocksAsm.Common.Layout
public import GoldilocksAsm.Common.Program

/-! # The FG frame: the assembly

The procedure that writes the FG frame of a concrete state to a frame output, as a value of kraken's
`Program` type. The proofs (`ToFrame/Correctness/Symbolic.lean`, `ToFrame/Correctness.lean`) and the
`.s` output (the executable `emit`) use this very definition. -/

@[expose] public section

namespace GoldilocksAsm

/-- The implementation of the FG frame (`fg_to_ac`): x86-64 assembly inside Lean. It reads a
concrete state and writes its FG frame to a frame output: the blocks of which `F` is an ancestor,
the root of `F`, and the roots of those of these blocks that are viable. It writes nothing else, and
returns 1 in `rax`.

The calling convention is System V AMD64 with two integer arguments: the pointer to the concrete
state in `rdi` and the pointer to the frame output in `rsi`.

First the root of `F` is copied, and the two numbers of the frame output are set to 0. A concrete
state with no blocks is done (`.LframeDone`). Otherwise one loop takes `rdx` past the last block
(`.LframeEnd`; `rcx` counts the blocks to step over).

The first loop goes over the blocks from the newest to the oldest (`.LframeTree`; `rdx` points
past the block and then to it, `rax` counts the blocks left, `r11` points to the next item of the
frame output). A walk up the tree decides whether `F` is the block or one of its ancestors
(`.LframeTreeAnc`). It goes over the block and the older ones (`r8` points past the block, `rcx`
counts the blocks left), with the root of `F` in `r9` and the root it looks for in `r10`, at first
the `root` of the block. At the block with that root it is done if the root is that of `F`; it
fails if the block has no parent; and otherwise it looks for the parent of the block, which is an
older one. When no block is left it fails. A block that passes is a block of the tree
(`.LframeTreeKeep`): its `root`, the quadword that says whether it has a parent, and its `parent`
are copied to the item `r11` points to, and the number of blocks of the tree goes up by one. All
ways reach `.LframeTreeSkip`, and the loop ends with `rdx` at the first block.

The second loop goes over the blocks from the oldest to the newest (`.LframeHead`; `rdx` points
to the block, `rax` counts the blocks left, `r11` points to the next viable head of the frame
output). The same walk decides whether the block is a block of the tree (`.LframeHeadAnc`); the
number of the blocks it goes over is the number of blocks less `rax`, and one. A block of the tree
(`.LframeHeight`) is viable when its height `h` is at least `hmax`, or is one below `hmax` and
either `hj` is more than one below `hmax` (that is, below `h`) or the block is the block with the
root `J` or one of its descendants: the walk once more, with the root of `J` in `r9`
(`.LframeTipAnc`). The root of a viable block is copied to the quadword `r11` points to, and the
number of viable heads goes up by one (`.LframeHeadKeep`). All ways reach `.LframeHeadSkip`. -/
def toFrameProg : Program :=
  [ .label "toFrame"
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.mem (at_ .rsi 8)) (.reg .r9))          -- movq %r9, 8(%rsi)  ; F of the frame
  , ins (.xor (.reg .rcx) (.reg .rcx))                 -- xorq %rcx, %rcx
  , ins (.mov (.mem (at_ .rsi 0)) (.reg .rcx))         -- movq %rcx, (%rsi)
                                                       --   no block of the tree yet
  , ins (.mov (.mem (at_ .rsi 16)) (.reg .rcx))        -- movq %rcx, 16(%rsi) ; no viable head yet
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax
  , ins (.jcc .z ".LframeDone")                        -- je .LframeDone
  , ins (.lea .rdx (at_ .rdi 816))                     -- leaq 816(%rdi), %rdx ; the first block
  , ins (.mov (.reg .rcx) (.reg .rax))                 -- movq %rax, %rcx
                                                       --   the blocks to step over
  , .label ".LframeEnd"
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LframeEnd")                        -- jne .LframeEnd
  , ins (.lea .r11 (at_ .rsi 24))                      -- leaq 24(%rsi), %r11
                                                       --   the first item of the frame output
  , .label ".LframeTree"
  , ins (.sub (.reg .rdx) (.imm (.int64 393336)))      -- subq $393336, %rdx ; the block before
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 0)))         -- movq (%rdx), %r10  ; the root of the block
  , ins (.mov (.reg .rcx) (.reg .rax))                 -- movq %rax, %rcx
                                                       --   this block and the older ones
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8 ; past this block
  , .label ".LframeTreeAnc"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LframeTreeNext")                   -- jne .LframeTreeNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LframeTreeKeep")                    -- je .LframeTreeKeep
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LframeTreeSkip")                    -- je .LframeTreeSkip
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LframeTreeNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LframeTreeAnc")                    -- jne .LframeTreeAnc
    -- jmp .LframeTreeSkip
  , ins (.jmp (.rel (.sub (.label ".LframeTreeSkip") .after_current_instruction)))
  , .label ".LframeTreeKeep"
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rcx  ; the root
  , ins (.mov (.mem (at_ .r11 0)) (.reg .rcx))         -- movq %rcx, (%r11)
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 8)))         -- movq 8(%rdx), %rcx
                                                       --   whether it has a parent
  , ins (.mov (.mem (at_ .r11 8)) (.reg .rcx))         -- movq %rcx, 8(%r11)
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 16)))        -- movq 16(%rdx), %rcx ; the parent
  , ins (.mov (.mem (at_ .r11 16)) (.reg .rcx))        -- movq %rcx, 16(%r11)
  , ins (.add (.reg .r11) (.imm (.int64 24)))          -- addq $24, %r11     ; the next item
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 0)))         -- movq (%rsi), %rcx
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.mov (.mem (at_ .rsi 0)) (.reg .rcx))         -- movq %rcx, (%rsi)
                                                       --   one more block of the tree
  , .label ".LframeTreeSkip"
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LframeTree")                       -- jne .LframeTree
  , ins (.mov (.reg .rax) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rax
                                                       --   the number of blocks
  , ins (.lea .r11 (at_ .rsi 408))                     -- leaq 408(%rsi), %r11
                                                       --   the first viable head
  , .label ".LframeHead"
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 784)))        -- movq 784(%rdi), %r9 ; the root of F
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 0)))         -- movq (%rdx), %r10  ; the root of the block
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.sub (.reg .rcx) (.reg .rax))                 -- subq %rax, %rcx    ; the older blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and this block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8 ; past this block
  , .label ".LframeHeadAnc"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LframeHeadNext")                   -- jne .LframeHeadNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LframeHeight")                      -- je .LframeHeight
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LframeHeadSkip")                    -- je .LframeHeadSkip
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LframeHeadNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LframeHeadAnc")                    -- jne .LframeHeadAnc
    -- jmp .LframeHeadSkip
  , ins (.jmp (.rel (.sub (.label ".LframeHeadSkip") .after_current_instruction)))
  , .label ".LframeHeight"
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rcx ; h of the block
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 808)))       -- cmpq 808(%rdi), %rcx ; CF := (h < hmax)
  , ins (.jcc .nc ".LframeHeadKeep")                   -- jae .LframeHeadKeep ; at hmax: viable
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.cmp (.reg .rcx) (.mem (at_ .rdi 808)))       -- cmpq 808(%rdi), %rcx
                                                       --   ZF := (h + 1 = hmax)
  , ins (.jcc .nz ".LframeHeadSkip")                   -- jne .LframeHeadSkip
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 40)))        -- movq 40(%rdx), %rcx ; h of the block
  , ins (.cmp (.mem (at_ .rdi 800)) (.reg .rcx))       -- cmpq %rcx, 800(%rdi)
                                                       --   CF := (hj + 1 < hmax)
  , ins (.jcc .c ".LframeHeadKeep")                    -- jb .LframeHeadKeep
  , ins (.mov (.reg .r9) (.mem (at_ .rdi 792)))        -- movq 792(%rdi), %r9 ; the root of J
  , ins (.mov (.reg .r10) (.mem (at_ .rdx 0)))         -- movq (%rdx), %r10  ; the root of the block
  , ins (.mov (.reg .rcx) (.mem (at_ .rdi 776)))       -- movq 776(%rdi), %rcx
                                                       --   the number of blocks
  , ins (.sub (.reg .rcx) (.reg .rax))                 -- subq %rax, %rcx    ; the older blocks
  , ins (.inc (.reg .rcx))                             -- incq %rcx          ; and this block
  , ins (.lea .r8 (at_ .rdx 393336))                   -- leaq 393336(%rdx), %r8 ; past this block
  , .label ".LframeTipAnc"
  , ins (.sub (.reg .r8) (.imm (.int64 393336)))       -- subq $393336, %r8  ; the block before
  , ins (.cmp (.mem (at_ .r8 0)) (.reg .r10))          -- cmpq %r10, (%r8)
                                                       --   ZF := this is the root
  , ins (.jcc .nz ".LframeTipNext")                    -- jne .LframeTipNext
  , ins (.cmp (.reg .r10) (.reg .r9))                  -- cmpq %r9, %r10
                                                       --   ZF := it is the ancestor
  , ins (.jcc .z ".LframeHeadKeep")                    -- je .LframeHeadKeep
  , ins (.cmp (.mem (at_ .r8 8)) (.imm (.int64 0)))    -- cmpq $0, 8(%r8)    ; ZF := no parent
  , ins (.jcc .z ".LframeHeadSkip")                    -- je .LframeHeadSkip
  , ins (.mov (.reg .r10) (.mem (at_ .r8 16)))         -- movq 16(%r8), %r10 ; go on from its parent
  , .label ".LframeTipNext"
  , ins (.dec (.reg .rcx))                             -- decq %rcx
  , ins (.jcc .nz ".LframeTipAnc")                     -- jne .LframeTipAnc
    -- jmp .LframeHeadSkip
  , ins (.jmp (.rel (.sub (.label ".LframeHeadSkip") .after_current_instruction)))
  , .label ".LframeHeadKeep"
  , ins (.mov (.reg .rcx) (.mem (at_ .rdx 0)))         -- movq (%rdx), %rcx  ; the root
  , ins (.mov (.mem (at_ .r11 0)) (.reg .rcx))         -- movq %rcx, (%r11)
  , ins (.add (.reg .r11) (.imm (.int64 8)))           -- addq $8, %r11      ; the next viable head
  , ins (.mov (.reg .rcx) (.mem (at_ .rsi 16)))        -- movq 16(%rsi), %rcx
  , ins (.inc (.reg .rcx))                             -- incq %rcx
  , ins (.mov (.mem (at_ .rsi 16)) (.reg .rcx))        -- movq %rcx, 16(%rsi) ; one more viable head
  , .label ".LframeHeadSkip"
  , ins (.add (.reg .rdx) (.imm (.int64 393336)))      -- addq $393336, %rdx ; the next block
  , ins (.dec (.reg .rax))                             -- decq %rax
  , ins (.jcc .nz ".LframeHead")                       -- jne .LframeHead
  , .label ".LframeDone"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins .ret ]                                         -- ret

end GoldilocksAsm
