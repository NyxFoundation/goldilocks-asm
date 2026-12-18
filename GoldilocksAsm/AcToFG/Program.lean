module

public import GoldilocksAsm.Common.Ac.Program

/-! # `ac_to_fg`: the assembly

The procedure of `ac_to_fg`, as a value of kraken's `Program` type. The `.s` output (the executable
`emit`) uses this very definition, and the theorem about it (`acToFG_spec` in
`AcToFG/Correctness.lean`) is stated for the same one. -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of `ac_to_fg`, without the subroutines it calls: see
`acToFGProg`. -/
def acToFGCode (Δ k : Nat) : Program :=
  [ .label "acToFG"
  , ins (.push (.reg .rbx)) ] ++                       -- pushq %rbx
  slotCheck Δ k ".LacToFGRefuse" ++
  [ ins (.mov (.reg .rbx) (.reg .rdx))                 -- movq %rdx, %rbx    ; s
  , ins (.sub (.reg .rsp) (.imm (.int64 9464)))        -- subq $9464, %rsp
  , ins (.mov (.reg .rsi) (.reg .rsp))                 -- movq %rsp, %rsi    ; the tables
  , callTo ".LadvanceSlot"                             -- call .LadvanceSlot
  , callTo ".LblockTable"                              -- call .LblockTable
  , callTo ".LlockLoad"                                -- call .LlockLoad
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".Ljoined"                                  -- call .Ljoined
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := not joined
  , ins (.jcc .z ".LacToFGNone")                       -- je .LacToFGNone
  , callTo ".LfgSource"                                -- call .LfgSource
  , ins (.cmp (.reg .rax) (.imm (.int64 16)))          -- cmpq $16, %rax     ; ZF := no block
  , ins (.jcc .z ".LacToFGNone")                       -- je .LacToFGNone
  , ins (.mov (.reg .rdx) (.reg .rax))                 -- movq %rax, %rdx
  , ins (.mov (.reg .rcx) (.imm (.int64 49167)))       -- movq $49167, %rcx
  , ins (.mulx .r8 .rcx (.reg .rcx))                   -- mulxq %rcx, %rcx, %r8
  , ins (.mov (.reg .rdx) (.mem (at2_ .rdi .rcx 816))) -- movq 816(%rdi,%rcx,8), %rdx ; its root
  , ins (.mov (.reg .rax) (.imm (.int64 2)))           -- movq $2, %rax
  , jumpTo ".LacToFGOut"                               -- jmp .LacToFGOut
  , .label ".LacToFGNone"
  , ins (.mov (.reg .rax) (.imm (.int64 1)))           -- movq $1, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , .label ".LacToFGOut"
  , ins (.add (.reg .rsp) (.imm (.int64 9464)))        -- addq $9464, %rsp
  , .label ".LacToFGLeave"
  , ins (.pop (.reg .rbx))                             -- popq %rbx
  , ins .ret                                           -- ret
  , .label ".LacToFGRefuse"
  , ins (.xor (.reg .rax) (.reg .rax))                 -- xorq %rax, %rax
  , ins (.xor (.reg .rdx) (.reg .rdx))                 -- xorq %rdx, %rdx
  , jumpTo ".LacToFGLeave" ]                           -- jmp .LacToFGLeave

/-- The implementation of `ac_to_fg` for the parameters `Δ` and `k` of the AC, the genesis root `g`
and the depth `deep` of deep sources, if they are on: x86-64 assembly inside Lean. It returns in
`rax`

* 0 when it rejects the call: `t` is not a time of the slot `s`, `s` is below `m`, or
  `4Δ·(s + k + 2)` reaches the upper bound on times;
* 1 when it ran and `ac_to_fg` returns no block;
* 2 when it ran and `ac_to_fg` returns the block with the root in `rdx`.

`rdx` is 0 after 0 and 1. The concrete state is not written when the call is rejected; else the
current slot moves to `s` (`.LadvanceSlot`), and nothing else of it is written.

The calling convention is System V AMD64 with three integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi` and its slot `s` in `rdx`. The result is a pair of quadwords,
which the convention returns in `rax` and `rdx`.

After the checks (`slotCheck`) the call takes stack for a block table, with its view table and its
lock table, at `rsi`, and fills the block table and the lock table. A node that has not joined
(`.Ljoined`) has no block (`.LacToFGNone`); else the block is that of `.LfgSource`. -/
def acToFGProg (Δ k g : Nat) (deep : Option Nat) : Program :=
  acToFGCode Δ k ++ acSubroutines ++ joined Δ ++ fgSource Δ g deep

end GoldilocksAsm
