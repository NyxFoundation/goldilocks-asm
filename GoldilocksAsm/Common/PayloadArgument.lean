module

public import GoldilocksAsm.Common.ConcreteState.Node

/-! # AC payload arguments and their abstraction function

An AC payload argument is memory of `payloadQwords` quadwords (`Common/Layout.lean`): the number of
declared head votes, and `declCapacity` items of four quadwords, each the `val`, the `slot` and the
`head` of a vote and its support flag, as the metadata of a block holds them. This file reads those
quadwords as the declared head votes, each with whether it is also in the support
(`absPayloadArg`). Nothing here depends on the machine.

An argument does not have an abstract value exactly when it says it has more votes than
`declCapacity`, which it has no room for, or the `val` of one of its votes is not below `n`
(`absPayloadArg_eq_none_iff`). -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The number of declared head votes an AC payload argument says it has. -/
def payloadCount (D : List UInt8) : Nat := (qwordAt D 0).toNat

/-- The abstraction function of an AC payload argument: its declared head votes, in the order of the
items, each with whether it is also in the support. There is none when the argument says it has
more votes than `declCapacity`, or the `val` of one of them is not below `n`. -/
def absPayloadArg (n : Nat) (D : List UInt8) : Option (List (AC.Vote n × Bool)) :=
  if payloadCount D ≤ declCapacity ∧
      ∀ k, k < payloadCount D → (qwordAt D (1 + declQwords * k)).toNat < n then
    some ((List.range (payloadCount D)).filterMap fun k => declAt n D (1 + declQwords * k))
  else none

section
variable {n : Nat} {D : List UInt8} {d : List (AC.Vote n × Bool)}

/-- An AC payload argument does not have an abstract value exactly when it says it has more votes
than `declCapacity`, or the `val` of one of them is not below `n`. -/
theorem absPayloadArg_eq_none_iff :
    absPayloadArg n D = none ↔
      declCapacity < payloadCount D ∨
        ∃ k, k < payloadCount D ∧ n ≤ (qwordAt D (1 + declQwords * k)).toNat := by
  unfold absPayloadArg
  constructor
  · intro h
    split at h
    · exact nomatch h
    · next hc =>
      by_cases h1 : payloadCount D ≤ declCapacity
      · refine .inr (Classical.byContradiction fun hne => hc ⟨h1, fun k hk => ?_⟩)
        exact Nat.lt_of_not_le fun hle => hne ⟨k, hk, hle⟩
      · exact .inl (Nat.lt_of_not_le h1)
  · intro h
    refine ite_eq_right fun hc => ?_
    rcases h with h | ⟨k, hk, hle⟩
    · exact absurd hc.1 (Nat.not_le.2 h)
    · exact absurd (hc.2 k hk) (Nat.not_lt.2 hle)

/-- The abstract value of an AC payload argument: the argument has room for its votes, each has its
`val` below `n`, and the value is the votes of its items. -/
theorem absPayloadArg_eq_some (h : absPayloadArg n D = some d) :
    payloadCount D ≤ declCapacity ∧
      (∀ k, k < payloadCount D → (qwordAt D (1 + declQwords * k)).toNat < n) ∧
      d = (List.range (payloadCount D)).filterMap fun k => declAt n D (1 + declQwords * k) := by
  unfold absPayloadArg at h
  split at h
  · next hc => exact ⟨hc.1, hc.2, (Option.some.inj h).symm⟩
  · exact nomatch h

/-- The abstract value of an AC payload argument has at most `declCapacity` votes. -/
theorem length_absPayloadArg_le (h : absPayloadArg n D = some d) : d.length ≤ declCapacity := by
  obtain ⟨h1, -, rfl⟩ := absPayloadArg_eq_some h
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  rw [List.length_range]
  exact h1

/-- Each vote of the abstract value of an AC payload argument is the vote of one of its items, and
has the `slot` of that item. -/
theorem slot_of_mem_absPayloadArg (h : absPayloadArg n D = some d) {x : AC.Vote n × Bool}
    (hx : x ∈ d) :
    ∃ k, k < payloadCount D ∧ x.1.slot = (qwordAt D (1 + declQwords * k + 1)).toNat := by
  obtain ⟨-, -, rfl⟩ := absPayloadArg_eq_some h
  obtain ⟨k, hk, hk2⟩ := List.mem_filterMap.1 hx
  refine ⟨k, List.mem_range.1 hk, ?_⟩
  unfold declAt at hk2
  split at hk2
  · rw [← Option.some.inj hk2]
  · exact nomatch hk2

/-- Each item of an AC payload argument that has an abstract value gives a vote of that value, with
the `slot` of the item. -/
theorem mem_absPayloadArg_of_lt (h : absPayloadArg n D = some d) {k : Nat}
    (hk : k < payloadCount D) :
    ∃ x ∈ d, x.1.slot = (qwordAt D (1 + declQwords * k + 1)).toNat := by
  obtain ⟨-, hv, rfl⟩ := absPayloadArg_eq_some h
  have hlt := hv k hk
  refine ⟨(⟨⟨_, hlt⟩, (qwordAt D (1 + declQwords * k + 1)).toNat,
    (qwordAt D (1 + declQwords * k + 2)).toNat⟩,
    decide (qwordAt D (1 + declQwords * k + 3) ≠ 0#64)),
    List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, ?_⟩, rfl⟩
  unfold declAt
  split
  · rfl
  · next hge => exact absurd hlt hge

end

end GoldilocksAsm
