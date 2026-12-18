module

public import GoldilocksAsm.AcRestart.Executable
public import GoldilocksAsm.ToFrame.ExecutableSpec

/-! # The restart of the AC on abstract values agrees with the abstract specification

`acRestartExecutable` (`AcRestart/Executable.lean`) computes the restart of the AC on the abstract
value of a concrete state with all its parts. This file proves `acRestartExecutable_spec`: for a
concrete state that satisfies the representation invariant, every store and every AC state the
concrete state is in the abstraction relation with, the function rejects exactly in the cases it
names, and the value it returns is in the abstraction relation of the AC state with the state
`AC.acRestart` returns for the frame of the store.

The roots `AC.acRestart` stamps are those of the tree of the frame, which are the roots of the
tree `toFrameExecutable` returns (`toFrameExecutable_spec`). Nothing here depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- A list zipped with a second one of its length, as a relation between the first and the
result. -/
private theorem forall₂_zipWith {α β γ : Type} {R : α → β → Prop} {Q : α → γ → Prop}
    {g : α → β → γ} (hQ : ∀ a b, Q a (g a b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ Q l₁ (List.zipWith g l₁ l₂)
  | _, _, .nil => .nil
  | _, _, .cons _ h => .cons (hQ _ _) (forall₂_zipWith hQ h)

/-- A list zipped with a second one of its length, as a relation between the second and the
result. -/
private theorem forall₂_zipWith_right {α β γ : Type} {R : α → β → Prop} {Q : β → γ → Prop}
    {g : α → β → γ} (hQ : ∀ a b, Q b (g a b)) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ Q l₂ (List.zipWith g l₁ l₂)
  | _, _, .nil => .nil
  | _, _, .cons _ h => .cons (hQ _ _) (forall₂_zipWith_right hQ h)

/-- Two relations between lists, one after the other. -/
theorem forall₂_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop}
    {Q : α → γ → Prop} (h : ∀ a b c, R a b → S b c → Q a c) :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
      List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ → List.Forall₂ Q l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h _ _ _ h₁ h₂) (forall₂_comp h t₁ t₂)

/-- A root is the root of a block of the tree of a frame exactly when the tree of a value in the
abstraction relation of frames with it has that root. -/
theorem inTree_iff {n : Nat} {FGP : Type} {w : FrameValue} {Φ : AC.Frm n FGP} (h : AbsFrame w Φ)
    (r : Nat) : AC.InTree Φ r ↔ w.tree.any (fun e => e.1 == r) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨(X.root, X.parent), (h.tree _ _).2 ⟨X, hX, rfl, rfl⟩, beq_self_eq_true _⟩
  · rintro ⟨⟨r', p⟩, he, hr⟩
    obtain ⟨X, hX, hr', -⟩ := (h.tree _ _).1 he
    exact ⟨X, hX, hr'.trans (eq_of_beq hr)⟩

/-- **The restart of the AC on abstract values agrees with `AC.acRestart`.** For parameters `sp` of
the abstract specification, a concrete state `B` that satisfies the representation invariant, every
store `st` and every AC state `A` that `B` is in the abstraction relation with, every validator
`self`, time `t` and slot `s`: `acRestartExecutable` rejects exactly when `t` is not a time of the
slot `s`, `s` is before `m`, or `t` or `4Δ·(s + k + 2)` reaches the upper bound on times; and when
it returns a value, the part of `Σ`, the record, and the metadata of the blocks but for the times
stay, the value is in the abstraction relation of the AC state with the state `AC.acRestart` returns
for the frame of `st`, and `AC.acRestart` emits nothing.

The only hypotheses are the representation invariant and the abstraction relation. -/
theorem acRestartExecutable_spec (sp : AC.ACParams) (B : ConcreteState)
    (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n) (self : Fin sp.n) (t s : Nat)
    (hI : Inv sp.n B.bytes) (hS : Abs B.bytes st) (hA : AbsAC (absNodeValue sp.n B.bytes) A) :
    (acRestartExecutable sp (absNodeValue sp.n B.bytes) t s = none ↔
      ¬ (4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)) ∨
        s < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t ∨
        (timeLimit : Int) ≤ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2)) ∧
      ∀ v', acRestartExecutable sp (absNodeValue sp.n B.bytes) t s = some v' →
        v'.sigma = (absNodeValue sp.n B.bytes).sigma ∧
        v'.record = (absNodeValue sp.n B.bytes).record ∧
        List.Forall₂ (fun f f' => f'.slot = f.slot ∧ f'.atts = f.atts ∧ f'.declared = f.declared)
          (absNodeValue sp.n B.bytes).metadata v'.metadata ∧
        AbsAC v' (AC.acRestart sp self A (Store.toFrame st) (t : Int)).1 ∧
        (AC.acRestart sp self A (Store.toFrame st) (t : Int)).2 = [] := by
  have hF : AbsFrame (toFrameExecutable (absNodeValue sp.n B.bytes).sigma) (Store.toFrame st) :=
    toFrameExecutable_spec sp.toParams B st hI hS
  generalize absNodeValue sp.n B.bytes = v at hA hF
  unfold acRestartExecutable
  constructor
  · by_cases hc : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧
        v.m ≤ s ∧ t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)
    · rw [ite_eq_left hc]
      refine ⟨fun h => (Option.some_ne_none _ h).elim, fun h => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      rcases h with h | h | h | h
      · exact absurd ⟨h1, h2⟩ h
      · omega
      · omega
      · exact absurd h5 (Int.not_lt.2 h)
    · rw [ite_eq_right hc]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      by_cases h1 : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1)
      · by_cases h3 : v.m ≤ s
        · by_cases h4 : t < timeLimit
          · exact .inr (.inr (.inr (Int.not_lt.1 fun h5 => hc ⟨h1.1, h1.2, h3, h4, h5⟩)))
          · exact .inr (.inr (.inl (by omega)))
        · exact .inr (.inl (by omega))
      · exact .inl h1
  · intro v' hv
    split at hv
    case isFalse => exact nomatch hv
    cases hv
    refine ⟨rfl, rfl, forall₂_zipWith_right (fun _ _ => ⟨rfl, rfl, rfl⟩) hA.stamps, ?_, rfl⟩
    refine
      { pool := rfl
        poolBefore := fun _ => rfl
        entriesAfter := fun _ _ => rfl
        saved := ?_
        savedAfter := fun _ _ => rfl
        locks := hA.locks
        latestConfirmed := hA.latestConfirmed
        votedSlot := rfl
        restartTime := rfl
        stamps := forall₂_zipWith (fun e _ => ?_) hA.stamps }
    · show List.replicate lockWindowLimit none = (List.range lockWindowLimit).map fun _ => none
      symm
      rw [List.eq_replicate_iff]
      refine ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb
      rfl
    · show (AC.acRestart sp self A (Store.toFrame st) (t : Int)).1.blockStamp e.1 =
        restartStamp sp.genesisRoot (toFrameExecutable v.sigma).tree t e.1
      unfold AC.acRestart restartStamp
      dsimp only
      by_cases hg : e.1 = sp.genesisRoot
      · rw [ite_eq_left hg, ite_eq_left hg]
      · rw [ite_eq_right hg, ite_eq_right hg]
        by_cases ht : AC.InTree (Store.toFrame st) e.1
        · rw [ite_eq_left ht, ite_eq_left ((inTree_iff hF _).1 ht)]
        · rw [ite_eq_right ht, ite_eq_right (fun h => ht ((inTree_iff hF _).2 h))]
          rfl

end GoldilocksAsm
