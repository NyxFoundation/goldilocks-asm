module

public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction

/-! # The parts of `Σ` and `Λ` alone

The calls of the FG read and write the part of `Σ` and the part of `Λ` of a concrete state, and
nothing else of it. This file states what the representation invariant with all the parts
(`InvNode`) and the abstraction relation with the node state (`AbsNode`) say of these two parts:
`InvFG` and `AbsFG`. A call of the FG that adds a block leaves the metadata of that block to the
node handler of a block, so after it `InvFG` holds and `InvNode` need not. Nothing here depends on
the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks

/-- The representation invariant of the part of `Λ`: the number of heights of the record, and at
each height the number of roots of the timeouts, are at most the capacities for them. -/
def InvRecord (B : List UInt8) : Prop :=
  (qwordAt B recordAt).toNat ≤ recordCapacity ∧
    ∀ i, i < (qwordAt B recordAt).toNat → (qwordAt B (recordItemAt i + 5)).toNat ≤ timeoutCapacity

/-- **The representation invariant of the parts of `Σ` and `Λ`**: what `InvNode` says of them. -/
def InvFG (n : Nat) (B : List UInt8) : Prop := Inv n B ∧ InvRecord B

/-- **The abstraction relation of the parts of `Σ` and `Λ`**, between a concrete state and a store
with a record: what `AbsNode` says of them. -/
def AbsFG {P : Params} {ACP : Type} (B : List UInt8) (s : Store P ACP × FG.Record) : Prop :=
  Abs B s.1 ∧ AbsRecord (recordItems B) s.2

section
variable {n : Nat} {B B' : List UInt8}

theorem InvNode.fg (h : InvNode n B) : InvFG n B :=
  ⟨h.sigma, h.recordCount_le, h.timeoutCount_le⟩

/-- The heights of the record read the same when the quadwords after the part of `Σ` are the
same. -/
theorem recordItems_of_after (h : ∀ j, sigmaQwords ≤ j → qwordAt B' j = qwordAt B j) :
    recordItems B' = recordItems B := by
  have h1 : sigmaQwords = 786774 := rfl
  have h2 : recordAt = 788646 := rfl
  have q : ∀ i k, qwordAt B' (recordItemAt i + k) = qwordAt B (recordItemAt i + k) := fun i k =>
    h _ (by have : recordItemAt i = recordAt + 1 + recordQwords * i := rfl; omega)
  have q0 : ∀ i, qwordAt B' (recordItemAt i) = qwordAt B (recordItemAt i) := fun i => q i 0
  have e : recordItem B' = recordItem B := funext fun i => by
    simp only [recordItem, optionAt, Nat.add_assoc, q, q0]
  unfold recordItems
  rw [e, h recordAt (by omega)]

/-- The representation invariant of the part of `Λ` is kept when the quadwords after the part of
`Σ` are the same. -/
theorem InvRecord.of_after (hI : InvRecord B)
    (h : ∀ j, sigmaQwords ≤ j → qwordAt B' j = qwordAt B j) : InvRecord B' := by
  have h1 : sigmaQwords = 786774 := rfl
  have h2 : recordAt = 788646 := rfl
  have e0 := h recordAt (by omega)
  refine ⟨by rw [e0]; exact hI.1, fun i hi => ?_⟩
  rw [e0] at hi
  rw [h _ (by have : recordItemAt i = recordAt + 1 + recordQwords * i := rfl; omega)]
  exact hI.2 i hi

/-- A change of the attestations alone leaves the quadwords after the part of `Σ`. -/
theorem after_of_rest (h : rest B' = rest B) :
    ∀ j, sigmaQwords ≤ j → qwordAt B' j = qwordAt B j := fun _ hj =>
  qwordAt_of_rest h (Nat.le_trans (by decide : attQwords ≤ sigmaQwords) hj)

end

/-- The initial concrete state satisfies the representation invariant of the two parts. -/
theorem InvFG_init (n g : Nat) : InvFG n (initBytes g) := (InvNode_init n g).fg

/-- **The initial concrete state is in the abstraction relation** with the initial store and the
empty record. -/
theorem AbsFG_init (P : Params) (hn : P.n ≤ validatorLimit) (hg : P.genesisRoot < 2 ^ 64)
    {ACP : Type} (acp₀ : ACP) :
    AbsFG (initBytes P.genesisRoot) (Store.init (P := P) acp₀, FG.Record.empty) := by
  have h : ∀ B, recordItems B = (absNodeValue P.n B).record := fun _ => rfl
  have e : recordItems (initBytes P.genesisRoot) = [] := by
    rw [h, absNodeValue_init P.n P.genesisRoot hg]
  refine ⟨Abs_init P hn hg acp₀, ?_⟩
  show AbsRecord (recordItems (initBytes P.genesisRoot)) FG.Record.empty
  rw [e]
  exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end GoldilocksAsm
