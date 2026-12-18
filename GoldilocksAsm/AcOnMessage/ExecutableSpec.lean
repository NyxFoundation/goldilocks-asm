module

public import GoldilocksAsm.AcOnMessage.Executable
public import GoldilocksAsm.Common.Ac.VoteSpec
public import GoldilocksAsm.AcProposal.ExecutableSpec

/-! # `ac_on_message` on abstract values agrees with the abstract specification

`acOnMessageExecutable` (`AcOnMessage/Executable.lean`) computes `ac_on_message` on the abstract
value of a concrete state with all its parts. This file proves `acOnMessageExecutable_spec`: for a
concrete state that satisfies the representation invariant, every store and every AC state the
concrete state is in the abstraction relation with, and every vote, the function rejects exactly in
the cases it names, the value it returns is in the abstraction relation of the AC state with the
state `AC.acOnMessage` returns for the frame of the store, and the vote it returns is the message
`AC.acOnMessage` emits.

`AC.acOnMessage` admits the vote, runs the optimistic confirmation and then the voting transition;
the admission is what `admitValue` computes (`AbsAC.admit`), and the other two are what their forms
on abstract values compute (`Common/Ac/VoteSpec.lean`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- What `admitValue` does not write: the part of `Σ`, the metadata of the blocks, the record and
the current slot stay, and a vote it adds to the pool of the slot before is of the slot `m − 1`. -/
theorem admit_fields {n : Nat} (v : AbsNodeValue n) (x : AC.Vote n) (t : Nat) :
    (admitValue v x t).sigma = v.sigma ∧ (admitValue v x t).metadata = v.metadata ∧
      (admitValue v x t).record = v.record ∧ (admitValue v x t).m = v.m ∧
      ∀ y ∈ (admitValue v x t).poolBefore, y ∈ v.poolBefore ∨ y.1.slot + 1 = v.m := by
  unfold admitValue
  split
  · obtain ⟨g1, g2, g3, g4, g5⟩ := admitOwn_same v x t
    exact ⟨g1, g2, g3, g4, fun y hy => .inl (by rw [← g5]; exact hy)⟩
  · split
    case isTrue c1 =>
      split
      · exact ⟨rfl, rfl, rfl, rfl, fun y hy => .inl hy⟩
      · refine ⟨rfl, rfl, rfl, rfl, fun y hy => ?_⟩
        rcases List.mem_append.1 hy with h | h
        · exact .inl h
        · rw [List.mem_singleton.1 h]
          exact .inr c1
    case isFalse => exact ⟨rfl, rfl, rfl, rfl, fun y hy => .inl hy⟩

/-- **The admission of a vote keeps the abstraction relation of the AC state.** At the time `t` of
the slot `s`, for a value whose current slot is `s`, the value `admitValue` gives is in the relation
with the state `AC.admitVote` gives. -/
theorem AbsAC.admit {sp : AC.ACParams} {v : AbsNodeValue sp.n} {A : AC.ACState sp.n}
    (hA : AbsAC v A) {x : AC.Vote sp.n} {t s : Nat} (hs : sp.slot (t : Int) = s) (hm : v.m = s) :
    AbsAC (admitValue v x t) (AC.admitVote sp A (t : Int) x) := by
  unfold admitValue
  by_cases c0 : x.slot = v.m
  · rw [ite_eq_left c0]
    exact hA.admitOwn hs hm (c0.trans hm)
  · rw [ite_eq_right c0]
    by_cases c1 : x.slot + 1 = v.m
    · rw [ite_eq_left c1]
      have h0 : 0 < v.m := by omega
      have hx : x.slot = v.m - 1 := by omega
      have hp : A.pool x.slot = v.poolBefore.map Prod.fst := by
        unfold AC.ACState.pool
        rw [hx, hA.poolBefore h0]
      unfold AC.admitVote
      rw [hp, hs]
      by_cases c : x ∈ v.poolBefore.map Prod.fst
      · have h1 : (x.slot : Int) < (s : Int) - 1 ∨ s < x.slot ∨ x ∈ v.poolBefore.map Prod.fst :=
          .inr (.inr c)
        have h2 : x ∈ v.poolBefore.map Prod.fst ∨ 2 ≤ ((v.poolBefore.map Prod.fst).filter
            fun y => decide (y.val = x.val)).dedup.length := .inl c
        rw [ite_eq_left h1, ite_eq_left h2]
        exact hA
      · have h1 : ¬ ((x.slot : Int) < (s : Int) - 1 ∨ s < x.slot ∨
            x ∈ v.poolBefore.map Prod.fst) := by
          rintro (h | h | h)
          · omega
          · omega
          · exact c h
        rw [ite_eq_right h1]
        by_cases c2 : 2 ≤ ((v.poolBefore.map Prod.fst).filter
            fun y => decide (y.val = x.val)).dedup.length
        · have h2 : x ∈ v.poolBefore.map Prod.fst ∨ 2 ≤ ((v.poolBefore.map Prod.fst).filter
              fun y => decide (y.val = x.val)).dedup.length := .inr c2
          rw [ite_eq_left c2, ite_eq_left h2]
          exact hA
        · have h2 : ¬ (x ∈ v.poolBefore.map Prod.fst ∨ 2 ≤ ((v.poolBefore.map Prod.fst).filter
              fun y => decide (y.val = x.val)).dedup.length) := by
            rintro (h | h)
            · exact c h
            · exact c2 h
          rw [ite_eq_right c2, ite_eq_right h2]
          unfold AC.ACState.append
          refine
            { pool := ?_
              poolBefore := fun _ => ?_
              entriesAfter := fun s' h => ?_
              saved := hA.saved
              savedAfter := hA.savedAfter
              locks := hA.locks
              latestConfirmed := hA.latestConfirmed
              votedSlot := hA.votedSlot
              restartTime := hA.restartTime
              stamps := hA.stamps }
          · show Function.update A.entries x.slot (A.entries x.slot ++ [(x, (t : Int))]) v.m =
              v.pool
            rw [Function.update_of_ne (by omega), hA.pool]
          · show Function.update A.entries x.slot (A.entries x.slot ++ [(x, (t : Int))])
              (v.m - 1) = v.poolBefore ++ [(x, (t : Int))]
            rw [hx, Function.update_self, hA.poolBefore h0]
          · have h' : v.m < s' := h
            show Function.update A.entries x.slot (A.entries x.slot ++ [(x, (t : Int))]) s' = []
            rw [Function.update_of_ne (by omega)]
            exact hA.entriesAfter s' h'
    · rw [ite_eq_right c1]
      unfold AC.admitVote
      rw [hs]
      have h1 : (x.slot : Int) < (s : Int) - 1 ∨ s < x.slot ∨ x ∈ A.pool x.slot := by
        by_cases c : s < x.slot
        · exact .inr (.inl c)
        · exact .inl (by omega)
      rw [ite_eq_left h1]
      exact hA

/-- **`ac_on_message` on abstract values agrees with `AC.acOnMessage`.** For parameters `sp` of the
abstract specification, a concrete state `B` that satisfies the representation invariant with all
its parts, every store `st` and every AC state `A` that `B` is in the abstraction relation with,
every validator `self`, every vote `x`, every time `t` and slot `s`, and the vote permission `mv` of
`A` for the slot `s`: `acOnMessageExecutable` rejects exactly when `t` is not a time of the slot
`s`, `s` is before `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the state
`AC.acOnMessage` returns for the frame of `st` has more locks than the capacity of the locks, more
votes of the slot `s` than the capacity of a pool or, in a slot after 0, more votes of the slot `s −
1` than the capacity of a pool; and when it returns a value and a vote, the part of `Σ`, the record
and the metadata of the blocks stay, the declared head votes are still each of the slot before that
of their block, the value is in the abstraction relation of the AC state with the state
`AC.acOnMessage` returns, and the vote is the message `AC.acOnMessage` emits, none when it emits
none.

The only hypotheses are the representation invariant, the abstraction relation, and that `mv` is the
vote permission of the slot. -/
theorem acOnMessageExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (self : Fin sp.n)
    (mv : Bool) (x : AC.Vote sp.n) (t s : Nat)
    (hI : InvNode sp.n B.bytes) (hS : Abs B.bytes st) (hN : AbsMeta (absNodeValue sp.n B.bytes) st)
    (hA : AbsAC (absNodeValue sp.n B.bytes) A) (hmv : A.mayVote s = mv) :
    (acOnMessageExecutable sp (absNodeValue sp.n B.bytes) self mv t s x = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < (AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1.locks.ncard ∨
        voteCapacity <
          ((AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1.entries s).length ∨
        0 < s ∧ voteCapacity <
          ((AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1.entries (s - 1)).length) ∧
      ∀ v' r, acOnMessageExecutable sp (absNodeValue sp.n B.bytes) self mv t s x = some (v', r) →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        v'.metadata = (absNodeValue sp.n B.bytes).metadata ∧
        DeclSlots v' ∧
        AbsAC v' (AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1 ∧
        (AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).2.map (fun e => e.msg) =
          r.toList := by
  have hw : ParentsFirst (absNodeValue sp.n B.bytes).sigma.tree := by
    show ParentsFirst (absValue sp.n B.bytes).tree
    rw [tree_absValue]; exact hI.1.parentsFirst
  have hv : AbsD (absNodeValue sp.n B.bytes).sigma st := Abs_iff.1 hS
  have hD : DeclSlots (absNodeValue sp.n B.bytes) := hI.2
  have hpb : ∀ y ∈ (absNodeValue sp.n B.bytes).poolBefore,
      y.1.slot = (absNodeValue sp.n B.bytes).m - 1 := fun y hy => poolVotes_slot hy
  have hpl : ∀ y ∈ (absNodeValue sp.n B.bytes).pool, y.1.slot = (absNodeValue sp.n B.bytes).m :=
    fun y hy => poolVotes_slot hy
  generalize absNodeValue sp.n B.bytes = v at hA hN hw hv hD hpb hpl
  -- What the call does when the times are those of a call that is not rejected.
  have main : 4 * sp.Δ * (s : Int) ≤ (t : Int) → (t : Int) < 4 * sp.Δ * ((s : Int) + 1) →
      v.m ≤ s →
      (acOnMessageStep sp v self mv t s x).1.sigma = v.sigma ∧
      (acOnMessageStep sp v self mv t s x).1.record = v.record ∧
      (acOnMessageStep sp v self mv t s x).1.metadata = v.metadata ∧
      (acOnMessageStep sp v self mv t s x).1.m = s ∧
      AbsAC (acOnMessageStep sp v self mv t s x).1
        (AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1 ∧
      (AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).2.map (fun e => e.msg) =
        (acOnMessageStep sp v self mv t s x).2.toList := by
    intro h1 h2 h3
    unfold acOnMessageStep AC.acOnMessage
    have hs : sp.slot (t : Int) = s := slot_of_range sp h1 h2
    have hA1 : AbsAC (advanceSlot v s) A := hA.advanceSlot h3
    have hsl : ∀ y ∈ (advanceSlot v s).poolBefore, y.1.slot = s - 1 := by
      intro y hy
      have hy' : y ∈ (if s = v.m then v.poolBefore else
          if s = v.m + 1 then v.pool else []) := hy
      by_cases e : s = v.m
      · rw [ite_eq_left e] at hy'
        rw [hpb y hy', e]
      · rw [ite_eq_right e] at hy'
        by_cases e2 : s = v.m + 1
        · rw [ite_eq_left e2] at hy'
          rw [hpl y hy', e2]
          rfl
        · rw [ite_eq_right e2] at hy'
          exact nomatch hy'
    -- The admission of the vote.
    have hA2 : AbsAC (admitValue (advanceSlot v s) x t) (AC.admitVote sp A (t : Int) x) :=
      hA1.admit hs rfl
    obtain ⟨a1, a2, a3, a4, a5⟩ := admit_fields (advanceSlot v s) x t
    have hsl2 : ∀ y ∈ (admitValue (advanceSlot v s) x t).poolBefore, y.1.slot = s - 1 := by
      intro y hy
      rcases a5 y hy with h | h
      · exact hsl y h
      · have h' : y.1.slot + 1 = s := h
        omega
    generalize admitValue (advanceSlot v s) x t = v2 at hA2 a1 a2 a3 a4 hsl2 ⊢
    have a1' : v2.sigma = v.sigma := a1
    have a2' : v2.metadata = v.metadata := a2
    have a3' : v2.record = v.record := a3
    have a4' : v2.m = s := a4
    have hv2 : AbsD v2.sigma st := by rw [a1']; exact hv
    have hw2 : ParentsFirst v2.sigma.tree := by rw [a1']; exact hw
    -- The optimistic confirmation.
    have hA3 := AbsAC.optimistic (v := v2) hv2 hw2 hA2 hs a4'
    have hsame := optimistic_same sp v2 t s
    generalize optimisticValue sp v2 t s = v3 at hA3 hsame ⊢
    obtain ⟨g1, g2, g3, g4, g5⟩ := hsame
    have hv3 : AbsD v3.sigma st := by rw [g1]; exact hv2
    have hw3 : ParentsFirst v3.sigma.tree := by rw [g1]; exact hw2
    have hN3 : AbsMeta v3 st := by
      show List.Forall₂ _ v3.sigma.blocks v3.metadata
      rw [g1, g2, a1', a2']
      exact hN
    have hD3 : DeclSlots v3 := fun f hf => hD f (by rw [← a2', ← g2]; exact hf)
    -- The voting transition.
    have hvote := tryVote_abs (mv := mv) hv3 hw3 hN3 hD3 hA3 self hs (g4.trans a4')
      (by rw [g5]; exact hsl2)
      (by
        rw [optimistic_mayVote]
        unfold AC.admitVote
        split
        · exact hmv
        · split
          · exact hmv
          · exact hmv)
    have hsame' := tryVote_same sp v3 self mv t s
    exact ⟨(hsame'.1.trans g1).trans a1', (hsame'.2.2.1.trans g3).trans a3',
      (hsame'.2.1.trans g2).trans a2', (hsame'.2.2.2.1.trans g4).trans a4', hvote.1, hvote.2⟩
  unfold acOnMessageExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      obtain ⟨-, -, -, hm, hAw, -⟩ := main h1 h2 h3
      have hlocks : (AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1.locks.ncard =
          (acOnMessageStep sp v self mv t s x).1.locks.dedup.length := by
        rw [hAw.locks]
        exact ncard_list _
      have hpool : ((AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1.entries s).length =
          (acOnMessageStep sp v self mv t s x).1.pool.length := by
        have h := hAw.pool
        rw [hm] at h
        rw [h]
      have hbefore : 0 < s →
          ((AC.acOnMessage sp self A (Store.toFrame st) (t : Int) x).1.entries (s - 1)).length =
            (acOnMessageStep sp v self mv t s x).1.poolBefore.length := by
        intro h0
        have h := hAw.poolBefore (by rw [hm]; exact h0)
        rw [hm] at h
        rw [h]
      rw [hlocks, hpool]
      dsimp only
      by_cases hcap : (acOnMessageStep sp v self mv t s x).1.locks.dedup.length ≤ lockCapacity ∧
          (acOnMessageStep sp v self mv t s x).1.pool.length ≤ voteCapacity ∧
          (s = 0 ∨ (acOnMessageStep sp v self mv t s x).1.poolBefore.length ≤ voteCapacity)
      · rw [ite_eq_left hcap]
        refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => ?_⟩
        rcases h with h | h | h | h | h | h | h
        · exact absurd ⟨h1, h2⟩ h
        · omega
        · omega
        · exact absurd h5 (Int.not_lt.2 h)
        · omega
        · omega
        · have := hbefore h.1
          omega
      · rw [ite_eq_right hcap]
        refine ⟨fun _ => .inr (.inr (.inr (.inr ?_))), fun _ => rfl⟩
        by_cases h0 : 0 < s
        · have := hbefore h0
          omega
        · omega
    · rw [ite_eq_right hc]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
      · by_cases h3 : v.m ≤ s
        · by_cases h4 : t < timeLimit
          · exact .inr (.inr (.inr (.inl (Int.not_lt.1 fun h5 => hc ⟨h1.1, h1.2, h3, h4, h5⟩))))
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl h1
  · intro v' r hr
    split at hr
    case isFalse => exact nomatch hr
    case isTrue hc =>
      obtain ⟨g1, g2, g3, -, hAw, hmsg⟩ := main hc.1 hc.2.1 hc.2.2.1
      dsimp only at hr
      split at hr
      case isFalse => exact nomatch hr
      case isTrue =>
        cases hr
        refine ⟨g1, g2, g3, ?_, ?_, hmsg⟩
        · exact fun f hf => hD f (by rw [← g3]; exact hf)
        · refine hAw.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
            hAw.latestConfirmed
          rw [hAw.locks]
          ext l
          exact List.mem_dedup.symm

end GoldilocksAsm
