module

public import GoldilocksAsm.Common.Ac.Call

/-! # `ac_on_tick`: the assembly

The procedure of `ac_on_tick`, as a value of kraken's `Program` type. The `.s` output (the
executable `emit`) uses this very definition, and so does the specification of the procedure,
`acOnTick_spec` (`AcOnTick/Correctness.lean`). -/

@[expose] public section

namespace GoldilocksAsm

/-- The instructions of the procedure of `ac_on_tick`, without the subroutines it calls: see
`acOnTickProg`. -/
def acOnTickCode (Δ k n : Nat) : Program :=
  [ .label "acOnTick" ] ++ callStart ".LacOnTick" Δ k n [] ++
  [ ins (.mov (.reg .rdx) (.reg .rbx))                 -- movq %rbx, %rdx
  , callTo ".Ljoined"                                  -- call .Ljoined
  , ins (.test (.reg .rax) (.reg .rax))                -- testq %rax, %rax   ; ZF := not joined
  , ins (.jcc .z ".LacOnTickNone")                     -- je .LacOnTickNone
  , ins (.mov (.reg .rcx) (.imm (.int64 (.ofNat Δ))))  -- movq $Δ, %rcx
  , ins (.mulx .r8 .rax (.reg .rcx))                   -- mulxq %rcx, %rax, %r8 ; rax := Δ·s
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax
  , ins (.add (.reg .rax) (.reg .rax))                 -- addq %rax, %rax
  , ins (.add (.reg .rax) (.reg .rcx))                 -- addq %rcx, %rax    ; 4Δ·s + Δ
  , ins (.cmp (.reg .rbp) (.reg .rax))                 -- cmpq %rax, %rbp
                                                       --   ZF := the time to vote
  , ins (.jcc .nz ".LacOnTickUpdate")                  -- jne .LacOnTickUpdate
  , ins (.mov (.reg .rcx) (.reg .rbp))                 -- movq %rbp, %rcx
  , ins (.mov (.reg .r8) (.reg .r12))                  -- movq %r12, %r8
  , ins (.mov (.reg .r9) (.reg .r13))                  -- movq %r13, %r9
  , callTo ".LtryVote"                                 -- call .LtryVote
  , jumpTo ".LacOnTickEnd"                             -- jmp .LacOnTickEnd
  , .label ".LacOnTickUpdate"
  , ins (.add (.reg .rax) (.reg .rcx))                 -- addq %rcx, %rax    ; 4Δ·s + 2Δ
  , ins (.cmp (.reg .rbp) (.reg .rax))                 -- cmpq %rax, %rbp
                                                       --   ZF := the time of the update
  , ins (.jcc .nz ".LacOnTickNone")                    -- jne .LacOnTickNone
  , ins (.test (.reg .rdx) (.reg .rdx))                -- testq %rdx, %rdx   ; ZF := the slot 0
  , ins (.jcc .z ".LacOnTickNone")                     -- je .LacOnTickNone
  , callTo ".Lconfirmation"                            -- call .Lconfirmation
  , .label ".LacOnTickNone"
  , ins (.mov (.reg .rax) (.imm (.int64 1))) ] ++      -- movq $1, %rax      ; no vote
  callEnd ".LacOnTick"

/-- The implementation of `ac_on_tick` for the parameters `Δ`, `k` and `c` of the AC, the number `n`
of validators, the genesis root `g`, the parameter `committeeSize`, `committee`, and the switch `on`
of the optimistic confirmation: x86-64 assembly inside Lean. It returns in `rax`

* 0 when it rejects the call: `t` is not a time of the slot `s`, `s` is below `m`, `4Δ·(s + k + 2)`
  reaches the upper bound on times, `self` is not below `n`, or what the call leaves does not fit in
  the concrete state (the locks, the votes of the slot `s`);
* 1 when it ran and the node emits no vote;
* 2 when it ran and the node emits the vote of `self` in the slot `s` for the root in `rdx`.

`rdx` is 0 after 0 and 1. The concrete state is as it was when the call is rejected. A call that is
not rejected writes the part of `𝒜`.

The calling convention is System V AMD64 with five integer arguments: the pointer to the concrete
state in `rdi`, the time `t` in `rsi`, its slot `s` in `rdx`, the validator `self` in `rcx` and its
vote permission of the slot in `r8` (every quadword but 0 is a permission). The result is a pair of
quadwords, which the convention returns in `rax` and `rdx`.

After `callStart`, a node that has not joined (`.Ljoined`) does nothing more. Else, at `4Δ·s + Δ`
the voting transition runs (`.LtryVote`), and at `4Δ·s + 2Δ`, in a slot after 0, the confirmation
update of the slot `s − 1` (`.LacOnTickUpdate`, `.Lconfirmation`). `callEnd` writes the locks back
and returns. -/
def acOnTickProg (Δ k c n g committee : Nat) (on : Bool) : Program :=
  acOnTickCode Δ k n ++ voteSubroutines Δ k c n committee on ++ confirmation Δ k g committee

end GoldilocksAsm
