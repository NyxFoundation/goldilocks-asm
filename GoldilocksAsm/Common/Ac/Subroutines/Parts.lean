module

public import GoldilocksAsm.Common.Ac.Program
public import GoldilocksAsm.Common.Machine.Subroutine

/-! # Where the shared subroutines are

A procedure of a call of the AC puts `acSubroutines` (`Common/Ac/Program.lean`) after its own
instructions. This file says that a program that has them has each of the subroutines the calls
start with (`AcParts`). Nothing here depends on how an instruction executes. -/

public section

namespace GoldilocksAsm

/-- The program `P` has the subroutines that read the blocks, the current slot and the locks, those
that write the locks, those of the view table, those that admit a vote to a pool, the one of the
receipt of a block, the one of the blocks no lock vetoes, and the one that moves
`latest_confirmed`. -/
structure AcParts (P : Program) : Prop where
  blockIndex : ∃ b, HasAt P blockIndex b
  blockTable : ∃ b, HasAt P blockTable b
  deepest : ∃ b, HasAt P deepest b
  viableAncestor : ∃ b, HasAt P viableAncestor b
  advanceSlot : ∃ b, HasAt P advanceSlotSubroutine b
  lockSet : ∃ b, HasAt P lockSet b
  anchor : ∃ b, HasAt P anchor b
  lockLoad : ∃ b, HasAt P lockLoad b
  viewAdd : ∃ b, HasAt P viewAdd b
  viewSeal : ∃ b, HasAt P viewSeal b
  viewTally : ∃ b, HasAt P viewTally b
  viewSupporters : ∃ b, HasAt P viewSupporters b
  viewOpponents : ∃ b, HasAt P viewOpponents b
  lockStore : ∃ b, HasAt P lockStore b
  lockAdd : ∃ b, HasAt P lockAdd b
  poolCounted : ∃ b, HasAt P poolCounted b
  admitVote : ∃ b, HasAt P admitVote b
  blockReceipt : ∃ b, HasAt P blockReceipt b
  unvetoed : ∃ b, HasAt P unvetoed b
  updateLatest : ∃ b, HasAt P updateLatest b

/-- A part of a program, given by what is before it and after it. -/
theorem HasAt.part_of {P Q Q' : Program} {b : Nat} (h : HasAt P Q b) (pre post : Program)
    (e : Q = pre ++ (Q' ++ post)) (hn : newLabels pre Q' = true) : ∃ b', HasAt P Q' b' :=
  ⟨_, HasAt.part (by rw [← e]; exact h) hn⟩

-- The parts are compared directive by directive.
set_option maxRecDepth 100000 in
theorem HasAt.acParts {P : Program} {b : Nat} (h : HasAt P acSubroutines b) : AcParts P where
  blockIndex := h.part_of [] (acSubroutines.drop 16) rfl rfl
  blockTable := h.part_of (acSubroutines.take 16) (acSubroutines.drop 94) rfl rfl
  deepest := h.part_of (acSubroutines.take 94) (acSubroutines.drop 125) rfl rfl
  viableAncestor := h.part_of (acSubroutines.take 125) (acSubroutines.drop 143) rfl rfl
  advanceSlot := h.part_of (acSubroutines.take 143) (acSubroutines.drop 184) rfl rfl
  lockSet := h.part_of (acSubroutines.take 184) (acSubroutines.drop 229) rfl rfl
  anchor := h.part_of (acSubroutines.take 229) (acSubroutines.drop 240) rfl rfl
  lockLoad := h.part_of (acSubroutines.take 240) (acSubroutines.drop 265) rfl rfl
  viewAdd := h.part_of (acSubroutines.take 387) (acSubroutines.drop 417) rfl rfl
  viewSeal := h.part_of (acSubroutines.take 492) (acSubroutines.drop 525) rfl rfl
  viewTally := h.part_of (acSubroutines.take 525) (acSubroutines.drop 546) rfl rfl
  viewSupporters := h.part_of (acSubroutines.take 546) (acSubroutines.drop 569) rfl rfl
  viewOpponents := h.part_of (acSubroutines.take 569) [] rfl rfl
  lockStore := h.part_of (acSubroutines.take 265) (acSubroutines.drop 327) rfl rfl
  lockAdd := h.part_of (acSubroutines.take 352) (acSubroutines.drop 372) rfl rfl
  poolCounted := h.part_of (acSubroutines.take 417) (acSubroutines.drop 444) rfl rfl
  admitVote := h.part_of (acSubroutines.take 444) (acSubroutines.drop 479) rfl rfl
  blockReceipt := h.part_of (acSubroutines.take 479) (acSubroutines.drop 492) rfl rfl
  unvetoed := h.part_of (acSubroutines.take 327) (acSubroutines.drop 352) rfl rfl
  updateLatest := h.part_of (acSubroutines.take 372) (acSubroutines.drop 387) rfl rfl

end GoldilocksAsm
