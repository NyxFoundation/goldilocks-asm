module

public import GoldilocksAsm.Common.Ac.Call

/-! # `ac_on_block`: the assembly

The procedure of `ac_on_block`, as a value of kraken's `Program` type. The `.s` output (the
executable `emit`) uses this very definition, and so does the specification of the procedure,
`acOnBlock_spec` (`AcOnBlock/Correctness.lean`). -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of `ac_on_block`, without the subroutines it calls: see
`acOnBlockProg`. -/
def acOnBlockCode (Δ k n : Nat) : Program :=
  [ .label "acOnBlock" ] ++ callStart ".LacOnBlock" Δ k n [] ++
  [ ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx    ; the root of the block
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , callTo ".LblockReceipt"                            -- call .LblockReceipt
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , callTo ".Loptimistic"                              -- call .Loptimistic
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , ins (.mov (.reg .r8) (.reg .r12))                  -- movq %r12, %r8
  , ins (.mov (.reg .r9) (.reg .r13))                  -- movq %r13, %r9
  , callTo ".LtryVote" ] ++                            -- call .LtryVote
  callEnd ".LacOnBlock"

/-- The implementation of `ac_on_block` for the parameters `Δ`, `k` and `c` of the AC, the number
`n` of validators, the parameter `committeeSize`, `committee`, and the switch `on` of the optimistic
confirmation: x86-64 assembly inside Lean. It returns in `rax`

* 0 when it rejects the call: `t` is not a time of the slot `s`, `s` is below `m`, `4Δ·(s + k + 2)`
  reaches the upper bound on times, `self` is not below `n`, or what the call leaves does not fit in
  the concrete state (the locks, the votes of the slot `s`);
* 1 when it ran and the node emits no vote;
* 2 when it ran and the node emits the vote of `self` in the slot `s` for the root in `rdx`.

`rdx` is 0 after 0 and 1. The concrete state is as it was when the call is rejected. A call that is
not rejected writes the part of `𝒜`, and the time of the block in its metadata.

The calling convention is System V AMD64 with six integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the validator `self` in `rcx`, its
vote permission of the slot in `r8` (every quadword but 0 is a permission), and the root of the
block in `r9`. The result is a pair of quadwords, which the convention returns in `rax` and `rdx`.

After `callStart`, the block is stamped as received at `t` (`.LblockReceipt`), the optimistic
confirmation runs (`.Loptimistic`), then the voting transition (`.LtryVote`), and `callEnd` writes
the locks back and returns. -/
def acOnBlockProg (Δ k c n committee : Nat) (on : Bool) : Program :=
  acOnBlockCode Δ k n ++ voteSubroutines Δ k c n committee on

end GoldilocksAsm
