module

public import GoldilocksAsm.AcOnBlock.Executable
public import GoldilocksAsm.Common.Ac.VoteSpec
public import GoldilocksAsm.AcProposal.ExecutableSpec

/-! # `ac_on_block` on abstract values agrees with the abstract specification

`acOnBlockExecutable` (`AcOnBlock/Executable.lean`) computes `ac_on_block` on the abstract value of
a concrete state with all its parts. This file proves `acOnBlockExecutable_spec`: for a concrete
state that satisfies the representation invariant, every store and every AC state the concrete state
is in the abstraction relation with, and every block with the root of the call, the function rejects
exactly in the cases it names, the value it returns is in the abstraction relation of the AC state
with the state `AC.acOnBlock` returns for the frame of the store, and the vote it returns is the
message `AC.acOnBlock` emits.

`AC.acOnBlock` stamps the block, runs the optimistic confirmation and then the voting transition;
each is what its form on abstract values computes (`Common/Ac/VoteSpec.lean`). Nothing here depends
on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- A list zipped with a second one in a relation with it, as a relation between the first and the
result. -/
private theorem forall₂_zipWith_of {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop}
    {g : α → β → γ} (hQ : ∀ a b, R a b → Q a (g a b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ Q l₁ (List.zipWith g l₁ l₂)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hQ _ _ h) (forall₂_zipWith_of hQ t)

/-- A list zipped with a second one of its length, as a relation between the second and the
result. -/
private theorem forall₂_zipWith_right {α β γ : Type} {R : α → β → Prop} {Q : β → γ → Prop}
    {g : α → β → γ} (hQ : ∀ a b, Q b (g a b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ Q l₂ (List.zipWith g l₁ l₂)
  | _, _, .nil => .nil
  | _, _, .cons _ h => .cons (hQ _ _) (forall₂_zipWith_right hQ h)

/-- What holds of each element of a list holds of each element of a list in a relation with it
that keeps it. -/
private theorem forall_of_forall₂ {α : Type} {R : α → α → Prop} {p : α → Prop}
    (hR : ∀ a b, R a b → p a → p b) :
    ∀ {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, p a) → ∀ b ∈ l₂, p b
  | _, _, .nil, _, _, hb => nomatch hb
  | _, _, .cons h t, hp, b, hb => by
    rcases List.mem_cons.1 hb with e | hb
    · rw [e]
      exact hR _ _ h (hp _ List.mem_cons_self)
    · exact forall_of_forall₂ hR t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) b hb

/-- `ac_on_block` on abstract values agrees with `AC.acOnBlock`, for a value that need not be the
abstract value of a concrete state: a value `v` whose part of `Σ` and whose metadata are in the
abstraction relation with a store `st`, whose tree has each `parent` at an older block, whose
declared head votes are each of the slot before that of their block, whose pool of the slot before
holds votes of that slot once the current slot is moved, and that is in the abstraction relation of
the AC state with `A`. The node handler of a block calls `ac_on_block` on the value after the block
handler of the FG. -/
theorem acOnBlockExecutable_absValue (sp : AC.ACParams) (v : AbsNodeValue sp.n)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (self : Fin sp.n)
    (mv : Bool) (blk : NodeBlock sp.toParams (AC.Payload sp.n)) (t s : Nat)
    (hv : AbsD v.sigma st) (hw : ParentsFirst v.sigma.tree) (hD : DeclSlots v)
    (hsl : ∀ x ∈ (advanceSlot v s).poolBefore, x.1.slot = s - 1)
    (hN : AbsMeta v st) (hA : AbsAC v A) (hmv : A.mayVote s = mv) :
    (acOnBlockExecutable sp v self mv t s blk.root = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < v.m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1.locks.ncard ∨
        voteCapacity <
          ((AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1.entries s).length) ∧
      ∀ v' r, acOnBlockExecutable sp v self mv t s blk.root = some (v', r) →
        v'.sigma = v.sigma ∧
        v'.record = v.record ∧
        List.Forall₂ (fun f f' => f'.slot = f.slot ∧ f'.atts = f.atts ∧ f'.declared = f.declared)
          v.metadata v'.metadata ∧
        DeclSlots v' ∧
        AbsAC v' (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1 ∧
        (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).2.map (fun e => e.msg) =
          r.toList ∧
        v'.m = s ∧ v'.poolBefore = (advanceSlot v s).poolBefore := by
  -- What the call does when the times are those of a call that is not rejected.
  have main : 4 * sp.Δ * (s : Int) ≤ (t : Int) → (t : Int) < 4 * sp.Δ * ((s : Int) + 1) →
      v.m ≤ s →
      (acOnBlockStep sp v self mv t s blk.root).1.sigma = v.sigma ∧
      (acOnBlockStep sp v self mv t s blk.root).1.record = v.record ∧
      List.Forall₂ (fun f f' => f'.slot = f.slot ∧ f'.atts = f.atts ∧ f'.declared = f.declared)
        v.metadata (acOnBlockStep sp v self mv t s blk.root).1.metadata ∧
      (acOnBlockStep sp v self mv t s blk.root).1.m = s ∧
      AbsAC (acOnBlockStep sp v self mv t s blk.root).1
        (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1 ∧
      (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).2.map (fun e => e.msg) =
        (acOnBlockStep sp v self mv t s blk.root).2.toList ∧
      (acOnBlockStep sp v self mv t s blk.root).1.poolBefore = (advanceSlot v s).poolBefore := by
    intro h1 h2 h3
    unfold acOnBlockStep AC.acOnBlock
    have hs : sp.slot (t : Int) = s := slot_of_range sp h1 h2
    have hA1 : AbsAC (advanceSlot v s) A := hA.advanceSlot h3
    -- The stamp of the block.
    have hmeta : List.Forall₂
        (fun f f' => f'.slot = f.slot ∧ f'.atts = f.atts ∧ f'.declared = f.declared) v.metadata
        (blockReceiptValue (advanceSlot v s) blk.root t).metadata :=
      forall₂_zipWith_right (R := fun e f => A.blockStamp e.1 = f.stamp) (fun e f => by
        split <;> exact ⟨rfl, rfl, rfl⟩) hA.stamps
    have hA2 : AbsAC (blockReceiptValue (advanceSlot v s) blk.root t)
        (AC.blockReceipt sp A (t : Int) blk) :=
      { pool := hA1.pool
        poolBefore := hA1.poolBefore
        entriesAfter := hA1.entriesAfter
        saved := hA1.saved
        savedAfter := hA1.savedAfter
        locks := hA1.locks
        latestConfirmed := hA1.latestConfirmed
        votedSlot := hA1.votedSlot
        restartTime := hA1.restartTime
        stamps := forall₂_zipWith_of (fun e f h => by
          show Function.update A.blockStamp blk.root (AC.ETime.of (t : Int)) e.1 =
            (if e.1 = blk.root then { f with stamp := AC.ETime.of ((t : Int) : Time) } else f).stamp
          by_cases c : e.1 = blk.root
          · rw [ite_eq_left c, c, Function.update_self]
          · rw [ite_eq_right c, Function.update_of_ne c]
            exact h) hA.stamps }
    have hN2 : AbsMeta (blockReceiptValue (advanceSlot v s) blk.root t) st :=
      forall₂_zipWith_of (fun e f h => by
        split
        · exact h
        · exact h) hN
    have hD2 : DeclSlots (blockReceiptValue (advanceSlot v s) blk.root t) :=
      forall_of_forall₂ (fun f f' h hp x hx => by
        rw [h.1, h.2.2] at *
        exact hp x hx) hmeta hD
    -- The optimistic confirmation.
    have hA3 := AbsAC.optimistic (v := blockReceiptValue (advanceSlot v s) blk.root t) hv hw hA2
      hs rfl
    have hsame := optimistic_same sp (blockReceiptValue (advanceSlot v s) blk.root t) t s
    generalize optimisticValue sp (blockReceiptValue (advanceSlot v s) blk.root t) t s = v3
      at hA3 hsame ⊢
    obtain ⟨g1, g2, g3, g4, g5⟩ := hsame
    have hv3 : AbsD v3.sigma st := by rw [g1]; exact hv
    have hw3 : ParentsFirst v3.sigma.tree := by rw [g1]; exact hw
    have hN3 : AbsMeta v3 st := by
      show List.Forall₂ _ v3.sigma.blocks v3.metadata
      rw [g1, g2]
      exact hN2
    have hD3 : DeclSlots v3 := fun f hf => hD2 f (by rw [← g2]; exact hf)
    -- The voting transition.
    have hvote := tryVote_abs (mv := mv) hv3 hw3 hN3 hD3 hA3 self hs g4
      (by rw [g5]; exact hsl)
      (by rw [optimistic_mayVote]; exact hmv)
    have hsame' := tryVote_same sp v3 self mv t s
    refine ⟨hsame'.1.trans g1, hsame'.2.2.1.trans g3, ?_, hsame'.2.2.2.1.trans g4, hvote.1,
      hvote.2, hsame'.2.2.2.2.trans g5⟩
    rw [hsame'.2.1, g2]
    exact hmeta
  unfold acOnBlockExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      obtain ⟨-, -, -, hm, hAw, -, -⟩ := main h1 h2 h3
      have hlocks : (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1.locks.ncard =
          (acOnBlockStep sp v self mv t s blk.root).1.locks.dedup.length := by
        rw [hAw.locks]
        exact ncard_list _
      have hpool : ((AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1.entries s).length =
          (acOnBlockStep sp v self mv t s blk.root).1.pool.length := by
        have h := hAw.pool
        rw [hm] at h
        rw [h]
      rw [hlocks, hpool]
      dsimp only
      by_cases hcap : (acOnBlockStep sp v self mv t s blk.root).1.locks.dedup.length ≤
          lockCapacity ∧ (acOnBlockStep sp v self mv t s blk.root).1.pool.length ≤ voteCapacity
      · rw [ite_eq_left hcap]
        refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => ?_⟩
        rcases h with h | h | h | h | h | h
        · exact absurd ⟨h1, h2⟩ h
        · omega
        · omega
        · exact absurd h5 (Int.not_lt.2 h)
        · omega
        · omega
      · rw [ite_eq_right hcap]
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        by_cases hl : (acOnBlockStep sp v self mv t s blk.root).1.locks.dedup.length ≤
            lockCapacity
        · exact .inr (.inr (.inr (.inr (.inr (by
            have := fun h => hcap ⟨hl, h⟩
            omega)))))
        · exact .inr (.inr (.inr (.inr (.inl (by omega)))))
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
      obtain ⟨g1, g2, g3, gm, hAw, hmsg, gpb⟩ := main hc.1 hc.2.1 hc.2.2.1
      dsimp only at hr
      split at hr
      case isFalse => exact nomatch hr
      case isTrue =>
        cases hr
        refine ⟨g1, g2, g3, ?_, ?_, hmsg, gm, gpb⟩
        · exact forall_of_forall₂ (fun f f' h hp x hx => by
            rw [h.1, h.2.2] at *
            exact hp x hx) g3 hD
        · refine hAw.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
            hAw.latestConfirmed
          rw [hAw.locks]
          ext l
          exact List.mem_dedup.symm


/-- **`ac_on_block` on abstract values agrees with `AC.acOnBlock`.** For parameters `sp` of the
abstract specification, a concrete state `B` that satisfies the representation invariant with all
its parts, every store `st` and every AC state `A` that `B` is in the abstraction relation with,
every validator `self`, every block `blk`, every time `t` and slot `s`, and the vote permission `mv`
of `A` for the slot `s`: `acOnBlockExecutable` at the root of `blk` rejects exactly when `t` is not
a time of the slot `s`, `s` is before `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times,
or the state `AC.acOnBlock` returns for the frame of `st` has more locks than the capacity of the
locks or more votes of the slot `s` than the capacity of a pool; and when it returns a value and a
vote, the part of `Σ` and the record stay, the metadata of the blocks stays but for the times, the
declared head votes are still each of the slot before that of their block, the value is in the
abstraction relation of the AC state with the state `AC.acOnBlock` returns, and the vote is the
message `AC.acOnBlock` emits, none when it emits none.

The only hypotheses are the representation invariant, the abstraction relation, and that `mv` is the
vote permission of the slot. -/
theorem acOnBlockExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (self : Fin sp.n)
    (mv : Bool) (blk : NodeBlock sp.toParams (AC.Payload sp.n)) (t s : Nat)
    (hI : InvNode sp.n B.bytes) (hS : Abs B.bytes st) (hN : AbsMeta (absNodeValue sp.n B.bytes) st)
    (hA : AbsAC (absNodeValue sp.n B.bytes) A) (hmv : A.mayVote s = mv) :
    (acOnBlockExecutable sp (absNodeValue sp.n B.bytes) self mv t s blk.root = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) ∨
        lockCapacity < (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1.locks.ncard ∨
        voteCapacity <
          ((AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1.entries s).length) ∧
      ∀ v' r,
        acOnBlockExecutable sp (absNodeValue sp.n B.bytes) self mv t s blk.root = some (v', r) →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        List.Forall₂ (fun f f' => f'.slot = f.slot ∧ f'.atts = f.atts ∧ f'.declared = f.declared)
          (absNodeValue sp.n B.bytes).metadata v'.metadata ∧
        DeclSlots v' ∧
        AbsAC v' (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).1 ∧
        (AC.acOnBlock sp self A (Store.toFrame st) (t : Int) blk).2.map (fun e => e.msg) =
          r.toList := by
  have hw : ParentsFirst (absNodeValue sp.n B.bytes).sigma.tree := by
    show ParentsFirst (absValue sp.n B.bytes).tree
    rw [tree_absValue]; exact hI.1.parentsFirst
  have hv : AbsD (absNodeValue sp.n B.bytes).sigma st := Abs_iff.1 hS
  have hD : DeclSlots (absNodeValue sp.n B.bytes) := hI.2
  have hpb : ∀ x ∈ (absNodeValue sp.n B.bytes).poolBefore,
      x.1.slot = (absNodeValue sp.n B.bytes).m - 1 := fun x hx => poolVotes_slot hx
  have hpl : ∀ x ∈ (absNodeValue sp.n B.bytes).pool, x.1.slot = (absNodeValue sp.n B.bytes).m :=
    fun x hx => poolVotes_slot hx
  have h := acOnBlockExecutable_absValue sp _ st A self mv blk t s hv hw hD
    (advanceSlot_slots s hpb hpl) hN hA hmv
  exact ⟨h.1, fun v' r hr => by
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := h.2 v' r hr
    exact ⟨g1, g2, g3, g4, g5, g6⟩⟩

end GoldilocksAsm
