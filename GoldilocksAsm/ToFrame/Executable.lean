module

public import GoldilocksAsm.OnBlock.Executable

/-! # The FG frame on abstract values

The function `toFrameExecutable`: from the abstract value of a concrete state, it computes the FG
frame, what the FG gives to the AC (`fg_to_ac`).

`Store.toFrame` of the abstract specification cannot be run: its tree and its viable heads are sets
of blocks, stated with ancestry in the tree. `toFrameExecutable` runs: it decides ancestry on the
list of blocks of the concrete state (`anc`) and returns lists (`FrameValue`). A concrete state does
not keep the whole of a block, so the lists name the blocks by `root` and `parent`; `AbsFrame` says
when such a value stands for a frame of the abstract specification. That the two agree is
`toFrameExecutable_spec` (`ToFrame/ExecutableSpec.lean`). `absFrameOutput` reads such a value from
the quadwords the procedure writes. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- An FG frame as a concrete state can give it: the `root` and the `parent` of each block of the
tree, the newest first; the root of `F`; and the roots of the viable heads, the oldest first. -/
structure FrameValue where
  /-- The blocks of the tree, the newest first: `root` and `parent`. -/
  tree : List (Nat × Option Nat)
  /-- The root of `F`. -/
  F : Nat
  /-- The roots of the viable heads, the oldest first. -/
  viableHeads : List Nat

/-- Whether a block is viable (`Store.IsViable`), for the block with root `r` whose chain state
has the height `h`, in the tree `t` with the root `J` and the heights `hj` and `hmax`: `h` is at
least `hmax`, or it is `hmax - 1` and either `hj + 1 < hmax` or `J` is an ancestor of the block. -/
def viable (t : List (Nat × Option Nat)) (J hj hmax r h : Nat) : Bool :=
  decide (hmax ≤ h ∨ (h + 1 = hmax ∧ (hj + 1 < hmax ∨ anc t J r = true)))

/-- **The FG frame on abstract values.** From the abstract value `v` of a concrete state: the blocks
of which `F` is an ancestor, the root of `F`, and the roots of those of these blocks that are
viable. -/
def toFrameExecutable {n : Nat} (v : AbsValue n) : FrameValue where
  tree := v.tree.filter fun e => anc v.tree v.F e.1
  F := v.F
  viableHeads := (v.blocks.filter fun e =>
    anc v.tree v.F e.1 && viable v.tree v.J v.hj v.hmax e.1 e.2.2.h).map fun e => e.1

/-- The size of a frame output in bytes. -/
def frameBytes : Nat := 8 * frameQwords

/-- The abstraction function of a frame output: the FG frame that its quadwords stand for (the
layout is in `Common/Layout.lean`). -/
def absFrameOutput (W : List UInt8) : FrameValue where
  tree := (List.range (qwordAt W 0).toNat).map fun j =>
    ((qwordAt W (3 + frameItemQwords * j)).toNat,
      if qwordAt W (3 + frameItemQwords * j + 1) = 0#64 then none
      else some (qwordAt W (3 + frameItemQwords * j + 2)).toNat)
  F := (qwordAt W 1).toNat
  viableHeads := (List.range (qwordAt W 2).toNat).map fun j => (qwordAt W (frameHeadsAt + j)).toNat

/-- **The abstraction relation of frames**, between an FG frame as a concrete state can give it and
a frame of the abstract specification.

The other parts of the blocks of the frame are not constrained: their `slot`, `proposer`, `input`
and payloads. -/
structure AbsFrame {n : Nat} {FGP ACP : Type} (w : FrameValue) (Φ : Frame n FGP ACP) : Prop where
  /-- The tree of the value has a `root` with a `parent` exactly when the tree of the frame has
  a block with that `root` and that `parent`. -/
  tree : ∀ r p, (r, p) ∈ w.tree ↔ ∃ X ∈ Φ.tree, X.root = r ∧ X.parent = p
  /-- The root of `F` in the value is that of `F` of the frame. -/
  finalized : w.F = Φ.F.root
  /-- The viable heads of the value are exactly the roots of the viable heads of the frame. -/
  viableHeads : ∀ r, r ∈ w.viableHeads ↔ ∃ X ∈ Φ.viableHeads, X.root = r

end GoldilocksAsm
