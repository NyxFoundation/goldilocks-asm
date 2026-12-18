module

public import GoldilocksAsm.Common.ConcreteState.AbstractValue
public import GoldilocksAsm.Common.BlockArgument

/-! # The block handler on abstract values

The function `onBlockExecutable`: from the abstract value of a concrete state and the abstract value
of a block argument, it computes whether the block handler accepts, and the abstract value of the
concrete state afterwards.

`Store.onBlock` of the abstract specification cannot be run: it tests ancestry in the tree and the
existence of a viable descendant, which are propositions about sets of blocks. `onBlockExecutable`
runs: it decides the same tests on the list of blocks of the concrete state (`anc`, `newJ`, `newF`),
and for the chain state it calls the state transition of the abstract specification itself, which
does run. That the two agree is `onBlockExecutable_spec` (`OnBlock/ExecutableSpec.lean`). The
expected values of the check on real hardware come from this function. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The parts of the block handler that the abstract specification states as propositions -/

/-- Ancestry in a tree, the newest block first: whether the block with root `a` is the block with
root `b` or one of its ancestors. It looks for `b`, and then for its parent among the older
blocks. -/
def anc : List (Nat × Option Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (r, p) :: l, a, b =>
    if b = r then decide (a = b) || (match p with | some q => anc l a q | none => false)
    else anc l a b

/-- `anc` at the newest block of a tree. -/
theorem anc_cons (r : Nat) (p : Option Nat) (l : List (Nat × Option Nat)) (a b : Nat) :
    anc ((r, p) :: l) a b =
      if b = r then decide (a = b) || (match p with | some q => anc l a q | none => false)
      else anc l a b := by
  cases p <;> rfl

/-- The attestations `l` added to the list `acc` in order, one copy of each: the `atts` that
`Store.addAtts` leaves. -/
def addList {n : Nat} (l acc : List (FG.Att n)) : List (FG.Att n) :=
  l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) acc

/-- The root of `J` and `hj` after `Store.updateFinality`, in the tree `t` with the roots `F` and
`J` and the height `hj`, for a chain state whose justification is `σJ` at the height `σhj`: the
justification of the chain state is taken when `F` is its ancestor and it is greater in the
lexicographic order. -/
def newJ (t : List (Nat × Option Nat)) (F J hj σJ σhj : Nat) : Nat × Nat :=
  if anc t F σJ = true ∧ (hj < σhj ∨ (hj = σhj ∧ J < σJ)) then (σJ, σhj) else (J, hj)

/-- The root of `F` after `Store.updateFinality`, for a chain state whose finalization is `σF`:
`σF` is taken when it is a proper descendant of `F`, an ancestor of `J`, and has a viable
descendant. `hs` lists each block's root and the height of its chain state; `J`, `hj` and `hmax`
are those after the steps before. -/
def newF (t : List (Nat × Option Nat)) (hs : List (Nat × Nat)) (F J hj hmax σF : Nat) : Nat :=
  if anc t F σF = true ∧ F ≠ σF ∧ anc t σF J = true ∧
      ∃ e ∈ hs, anc t σF e.1 = true ∧
        (hmax ≤ e.2 ∨ (e.2 + 1 = hmax ∧ (hj + 1 < hmax ∨ anc t J e.1 = true)))
  then σF else F

/-- A chain state as a concrete state keeps it: the set `fin` at the heights of the pending pairs
only, and empty at every other height. -/
def kept {n : Nat} (σ : FG.ChainState n) : FG.ChainState n :=
  { σ with fin := fun j => if ∃ p ∈ σ.pending, p.1 = j then σ.fin j else ∅ }

/-- The state transition of the abstract specification, for the parameters `P`. -/
def chainStep (P : Params) (σ : FG.ChainState P.n) (b : FG.FGBlock P.n) :
    Option (FG.ChainState P.n) :=
  P.fg.stateTransition σ b

/-! ## The block handler on abstract values -/

/-- **The block handler on abstract values.** From the abstract value `v` of a concrete state and
the abstract value of a block argument (none when it does not have an abstract value), the abstract
value of the concrete state after the block is accepted, or none when the block is rejected.

A block is rejected when the argument does not have an abstract value; when it has no parent; when a
capacity is exceeded (the concrete state is full of blocks, the block carries more attestations than
`blockAttCapacity`, or the attestations of the concrete state with those of the block added are more
than `attCapacity`); when the concrete state already has a block with its root; when the concrete
state has no block with the root of its parent; when `F` is not an ancestor of the parent; or when
the state transition from the chain state of the parent fails. Otherwise the block is added with the
chain state the transition gives (as a concrete state keeps it, `kept`), `hmax`, `J`, `hj` and `F`
are updated as `Store.updateFinality` does, and the attestations of the block are added. -/
def onBlockExecutable (P : Params) (v : AbsValue P.n) :
    Option (BlockArg P.n) → Option (AbsValue P.n)
  | none => none
  | some a =>
    match a.parent with
    | none => none
    | some pr =>
      if blockCapacity ≤ v.blocks.length ∨ blockAttCapacity < a.atts.length ∨
          attCapacity < (addList a.atts v.atts).length then none
      else if a.root ∈ v.tree.map Prod.fst then none
      else
        match v.blocks.find? fun e => decide (e.1 = pr) with
        | none => none
        | some e =>
          if anc v.tree v.F pr = true then
            match chainStep P e.2.2 ⟨a.root, a.slot, a.proposer, a.atts⟩ with
            | none => none
            | some σ =>
              let blocks := v.blocks ++ [(a.root, some pr, (kept σ : FG.ChainState P.n))]
              let t := (a.root, some pr) :: v.tree
              let hmax := max v.hmax σ.h
              let j := newJ t v.F v.J v.hj σ.J σ.hj
              some { atts := addList a.atts v.atts, blocks := blocks,
                     F := newF t (blocks.map fun e => (e.1, e.2.2.h)) v.F j.1 j.2 hmax σ.F,
                     J := j.1, hj := j.2, hmax := hmax }
          else none

end GoldilocksAsm
