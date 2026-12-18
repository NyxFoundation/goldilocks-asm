module

public import GoldilocksAsm.Common.Ac.Call

/-! # `ac_on_message`: the assembly

The procedure of `ac_on_message`, as a value of kraken's `Program` type. The `.s` output (the
executable `emit`) uses this very definition, and so does the specification of the procedure,
`acOnMessage_spec` (`AcOnMessage/Correctness.lean`). -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of `ac_on_message`, without the subroutines it calls: see
`acOnMessageProg`. -/
def acOnMessageCode (Δ k n : Nat) : Program :=
  [ .label "acOnMessage" ] ++ callStart ".LacOnMessage" Δ k n
  [ ins (.cmp (.reg .r14) (.reg .rax))                 -- cmpq %rax, %r14    ; CF := (val < n)
  , ins (.jcc .nc ".LacOnMessageRefuse") ] ++          -- jae .LacOnMessageRefuse
  [ ins (.mov (.reg .rdx) (.reg .r14))                 -- movq %r14, %rdx    ; val
  , ins (.mov (.reg .rcx) (.mem (at_ .rsp 11264)))     -- movq 11264(%rsp), %rcx ; head
  , ins (.mov (.reg .r8) (.reg .rbp))                  -- movq %rbp, %r8
  , ins (.mov (.reg .r9) (.mem (at_ .rsp 11256)))      -- movq 11256(%rsp), %r9
                                                       --   the slot of the vote
  , callTo ".LadmitVote"                               -- call .LadmitVote
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := it does not fit
  , ins (.jcc .z ".LacOnMessageBack")                  -- je .LacOnMessageBack
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , callTo ".Loptimistic"                              -- call .Loptimistic
  , ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , ins (.mov (.reg .r8) (.reg .r12))                  -- movq %r12, %r8
  , ins (.mov (.reg .r9) (.reg .r13))                  -- movq %r13, %r9
  , callTo ".LtryVote" ] ++                            -- call .LtryVote
  callEnd ".LacOnMessage"

/-- The implementation of `ac_on_message` for the parameters `Δ`, `k` and `c` of the AC, the number
`n` of validators, the parameter `committeeSize`, `committee`, and the switch `on` of the optimistic
confirmation: x86-64 assembly inside Lean. It returns in `rax`

* 0 when it rejects the call: `t` is not a time of the slot `s`, `s` is below `m`, `4Δ·(s + k + 2)`
  reaches the upper bound on times, `self` or the `val` of the vote received is not below `n`, or
  what the call leaves does not fit in the concrete state (the locks, the votes of the slot `s` or
  of the slot `s − 1`);
* 1 when it ran and the node emits no vote;
* 2 when it ran and the node emits the vote of `self` in the slot `s` for the root in `rdx`.

`rdx` is 0 after 0 and 1. The concrete state is as it was when the call is rejected. A call that is
not rejected writes the part of `𝒜`.

The calling convention is System V AMD64 with eight integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the validator `self` in `rcx`, its
vote permission of the slot in `r8` (every quadword but 0 is a permission), and the vote received,
its `val` in `r9`, its `slot` at `8(%rsp)` and its `head` at `16(%rsp)`. The result is a pair of
quadwords, which the convention returns in `rax` and `rdx`.

After `callStart`, which here also compares `val` with `n`, the vote is admitted (`.LadmitVote`),
the optimistic confirmation runs (`.Loptimistic`), then the voting transition (`.LtryVote`), and
`callEnd` writes the locks back and returns. The two quadwords the caller put on the stack are
`callFrameBytes` and the six registers of `callStart` further from `rsp` by then. -/
def acOnMessageProg (Δ k c n committee : Nat) (on : Bool) : Program :=
  acOnMessageCode Δ k n ++ voteSubroutines Δ k c n committee on

example : callFrameBytes + 8 * 6 + 8 = 11256 ∧ callFrameBytes + 8 * 6 + 16 = 11264 := ⟨rfl, rfl⟩

end GoldilocksAsm
