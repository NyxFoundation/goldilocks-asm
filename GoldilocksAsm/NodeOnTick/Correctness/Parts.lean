module

public import GoldilocksAsm.NodeOnTick.Program
public import GoldilocksAsm.Common.Ac.Subroutines.VoteParts
import GoldilocksAsm.Common.Machine.KernelDecide

/-! # The node handler of a tick: the parts of its program

`nodeOnTick_exec` (`NodeOnTick/Correctness/Run.lean`) runs the procedure of the node handler of a
tick in any program that has its instructions, the six procedures it calls and their subroutines.
This file says where each of them is in `nodeOnTickProg` (`NodeOnTick/Program.lean`), how the
program is cut at the checks of the time and the slot of the procedures it calls, and that each part
a procedure is run in defines the labels it uses. Nothing here depends on how an instruction
executes. -/

namespace GoldilocksAsm

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-! ## The program and its parts -/

/-- A part of a program, after the directives before it, when they define none of its labels. -/
private theorem has_part {P pre Q post : Program} (e : P = pre ++ (Q ++ post))
    (hn : newLabels pre Q = true) : HasAt P Q pre.length := by
  have h : HasAt P (pre ++ (Q ++ post)) 0 := by rw [← e]; exact HasAt.refl _
  have h' := h.part hn
  rwa [Nat.zero_add] at h'

section
variable (Δ k c n δt g cm : Nat) (on : Bool) (deep : Option Nat)

/-- The procedures and the subroutines after those of `ac_to_fg`. -/
public abbrev tickTail₆ : Program :=
  attestProg n ++ (blockCopySubroutines ++ (voteSubroutines Δ k c n cm on ++
    (confirmation Δ k g cm ++ fgSource Δ g deep)))

/-- The procedures and the subroutines after those of `ac_on_block`. -/
public abbrev tickTail₅ : Program := acToFGCode Δ k ++ tickTail₆ Δ k c n g cm on deep

/-- The procedures and the subroutines after the block handler of the FG. -/
public abbrev tickTail₄ : Program :=
  acOnBlockCode Δ k n ++ tickTail₅ Δ k c n g cm on deep

/-- The procedures and the subroutines after the procedure that builds the block. -/
public abbrev tickTail₃ : Program :=
  attCarried ++ (nodeOnBlockCode n ++ (onBlockProg n δt ++ tickTail₄ Δ k c n g cm on deep))

/-- The procedures and the subroutines after those of `ac_proposal`. -/
public abbrev tickTail₂ : Program :=
  mkBlockCode Δ k n ++ tickTail₃ Δ k c n δt g cm on deep

/-- The procedures and the subroutines after those of `ac_on_tick`. -/
public abbrev tickTail₁ : Program :=
  acProposalCode Δ k n ++ tickTail₂ Δ k c n δt g cm on deep

/-- The program, part after part. -/
public theorem tickProg_eq : nodeOnTickProg Δ k c n δt g cm on deep =
    nodeOnTickCode Δ n ++ (acOnTickCode Δ k n ++ tickTail₁ Δ k c n δt g cm on deep) := by
  simp only [nodeOnTickProg, List.append_assoc]

public theorem tickProg_code :
    HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (nodeOnTickCode Δ n) 0 :=
  has_part (pre := []) (post := acOnTickCode Δ k n ++ tickTail₁ Δ k c n δt g cm on deep)
    (by rw [List.nil_append]; exact tickProg_eq ..) rfl

public theorem tickProg_acOnTick :
    HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (acOnTickCode Δ k n)
    ((nodeOnTickCode Δ n).length) :=
  has_part (tickProg_eq ..) (by kernel_decide)

public theorem tickProg_acProposal :
    HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (acProposalCode Δ k n)
      ((nodeOnTickCode Δ n ++ acOnTickCode Δ k n).length) :=
  has_part (post := tickTail₂ Δ k c n δt g cm on deep)
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)

public theorem tickProg_mkBlock :
    HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (mkBlockCode Δ k n)
      ((nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ acProposalCode Δ k n).length) :=
  has_part (post := tickTail₃ Δ k c n δt g cm on deep)
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)

public theorem tickProg_carried :
    ∃ b, HasAt (nodeOnTickProg Δ k c n δt g cm on deep) attCarried b :=
  ⟨_, has_part (pre := nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ acProposalCode Δ k n ++
      mkBlockCode Δ k n)
    (post := nodeOnBlockCode n ++ (onBlockProg n δt ++ tickTail₄ Δ k c n g cm on deep))
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)⟩

public theorem tickProg_nodeOnBlock :
    ∃ b, HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (nodeOnBlockCode n) b :=
  ⟨_, has_part (pre := nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ acProposalCode Δ k n ++
      mkBlockCode Δ k n ++ attCarried)
    (post := onBlockProg n δt ++ tickTail₄ Δ k c n g cm on deep)
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)⟩

/-- The directives before the block handler of the FG. -/
public abbrev tickHead₄ : Program :=
  nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ acProposalCode Δ k n ++ mkBlockCode Δ k n ++
    attCarried ++ nodeOnBlockCode n

public theorem tickProg_block : nodeOnTickProg Δ k c n δt g cm on deep =
    tickHead₄ Δ k n ++ (onBlockProg n δt ++ tickTail₄ Δ k c n g cm on deep) := by
  simp only [nodeOnTickProg, List.append_assoc]

public theorem tickProg_onBlock : HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (onBlockProg n δt)
    ((tickHead₄ Δ k n).length) :=
  has_part (tickProg_block ..) (by kernel_decide)

public theorem tickProg_acOnBlock :
    HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (acOnBlockCode Δ k n)
      ((tickHead₄ Δ k n ++ onBlockProg n δt).length) :=
  has_part (post := tickTail₅ Δ k c n g cm on deep)
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)

public theorem tickProg_acToFG : HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (acToFGCode Δ k)
    ((tickHead₄ Δ k n ++ onBlockProg n δt ++ acOnBlockCode Δ k n).length) :=
  has_part (post := tickTail₆ Δ k c n g cm on deep)
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)

/-- The directives before the procedure of the attestation duty of the FG. -/
public abbrev tickHead₇ : Program :=
  tickHead₄ Δ k n ++ onBlockProg n δt ++ acOnBlockCode Δ k n ++ acToFGCode Δ k

public theorem tickProg_attestCut : nodeOnTickProg Δ k c n δt g cm on deep =
    tickHead₇ Δ k n δt ++ (attestProg n ++ (blockCopySubroutines ++
      (voteSubroutines Δ k c n cm on ++ (confirmation Δ k g cm ++ fgSource Δ g deep)))) := by
  simp only [nodeOnTickProg, List.append_assoc]

public theorem tickProg_attest : HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (attestProg n)
    ((tickHead₇ Δ k n δt).length) :=
  has_part (tickProg_attestCut ..) (by kernel_decide)

public theorem tickProg_blockCopy :
    ∃ b, HasAt (nodeOnTickProg Δ k c n δt g cm on deep) blockCopySubroutines b :=
  ⟨_, has_part (pre := tickHead₇ Δ k n δt ++ attestProg n)
    (post := voteSubroutines Δ k c n cm on ++ (confirmation Δ k g cm ++ fgSource Δ g deep))
    (by simp only [nodeOnTickProg, List.append_assoc]) (by kernel_decide)⟩

public theorem tickProg_vote :
    VoteParts (nodeOnTickProg Δ k c n δt g cm on deep) Δ k c n cm on :=
  (has_part (pre := tickHead₇ Δ k n δt ++ attestProg n ++ blockCopySubroutines)
    (post := confirmation Δ k g cm ++ fgSource Δ g deep)
    (by simp only [nodeOnTickProg, List.append_assoc])
    (by cases on <;> kernel_decide)).voteParts

public theorem tickProg_confirmation :
    ∃ b, HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (confirmation Δ k g cm) b :=
  ⟨_, has_part (pre := tickHead₇ Δ k n δt ++ attestProg n ++ blockCopySubroutines ++
      voteSubroutines Δ k c n cm on) (post := fgSource Δ g deep)
    (by simp only [nodeOnTickProg, List.append_assoc]) (by cases on <;> kernel_decide)⟩

public theorem tickProg_fgSource :
    ∃ b, HasAt (nodeOnTickProg Δ k c n δt g cm on deep) (fgSource Δ g deep) b :=
  ⟨_, has_part (pre := tickHead₇ Δ k n δt ++ attestProg n ++ blockCopySubroutines ++
      voteSubroutines Δ k c n cm on ++ confirmation Δ k g cm) (post := [])
    (by simp only [nodeOnTickProg, List.append_assoc, List.append_nil])
    (by
      cases deep with
      | none => cases on <;> kernel_decide
      | some D => cases on <;> kernel_decide)⟩

/-! ## The program, cut at the checks of the time and the slot of the procedures it calls -/

/-- The program from the checks of the procedure of `ac_on_tick` on. -/
public abbrev tickFrom₁ : Program :=
  slotCheck Δ k (".LacOnTick" ++ "Refuse") ++ ((acOnTickCode Δ k n).drop 37 ++
    tickTail₁ Δ k c n δt g cm on deep)

/-- The program from the checks of the procedure of `ac_proposal` on. -/
public abbrev tickFrom₂ : Program :=
  slotCheck Δ k ".LacProposalRefuse" ++ ((acProposalCode Δ k n).drop 32 ++
    tickTail₂ Δ k c n δt g cm on deep)

/-- The program from the checks of the procedure that builds the block on. -/
public abbrev tickFrom₃ : Program :=
  slotCheck Δ k ".LmkBlockRefuse" ++ ((mkBlockCode Δ k n).drop 37 ++
    tickTail₃ Δ k c n δt g cm on deep)

/-- The program from the checks of the procedure of `ac_on_block` on. -/
public abbrev tickFrom₅ : Program :=
  slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++ ((acOnBlockCode Δ k n).drop 37 ++
    tickTail₅ Δ k c n g cm on deep)

/-- The program from the checks of the procedure of `ac_to_fg` on. -/
public abbrev tickFrom₆ : Program :=
  slotCheck Δ k ".LacToFGRefuse" ++ ((acToFGCode Δ k).drop 29 ++ tickTail₆ Δ k c n g cm on deep)

private theorem tick_cut : acOnTickCode Δ k n = (acOnTickCode Δ k n).take 10 ++
    (slotCheck Δ k (".LacOnTick" ++ "Refuse") ++ (acOnTickCode Δ k n).drop 37) := rfl

private theorem proposal_cut : acProposalCode Δ k n = (acProposalCode Δ k n).take 5 ++
    (slotCheck Δ k ".LacProposalRefuse" ++ (acProposalCode Δ k n).drop 32) := rfl

private theorem mkBlock_cut : mkBlockCode Δ k n = (mkBlockCode Δ k n).take 10 ++
    (slotCheck Δ k ".LmkBlockRefuse" ++ (mkBlockCode Δ k n).drop 37) := rfl

private theorem acBlock_cut : acOnBlockCode Δ k n = (acOnBlockCode Δ k n).take 10 ++
    (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++ (acOnBlockCode Δ k n).drop 37) := rfl

private theorem toFG_cut : acToFGCode Δ k = (acToFGCode Δ k).take 2 ++
    (slotCheck Δ k ".LacToFGRefuse" ++ (acToFGCode Δ k).drop 29) := rfl

public theorem tickProg_cut₁ : nodeOnTickProg Δ k c n δt g cm on deep =
    (nodeOnTickCode Δ n ++ (acOnTickCode Δ k n).take 10) ++ tickFrom₁ Δ k c n δt g cm on deep := by
  have e : nodeOnTickProg Δ k c n δt g cm on deep = nodeOnTickCode Δ n ++
      (((acOnTickCode Δ k n).take 10 ++ (slotCheck Δ k (".LacOnTick" ++ "Refuse") ++
        (acOnTickCode Δ k n).drop 37)) ++ tickTail₁ Δ k c n δt g cm on deep) := by
    rw [← tick_cut]; exact tickProg_eq ..
  rw [e]
  simp only [List.append_assoc]

public theorem tickProg_cut₂ : nodeOnTickProg Δ k c n δt g cm on deep =
    (nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ (acProposalCode Δ k n).take 5) ++
      tickFrom₂ Δ k c n δt g cm on deep := by
  have e : nodeOnTickProg Δ k c n δt g cm on deep = nodeOnTickCode Δ n ++ (acOnTickCode Δ k n ++
      (((acProposalCode Δ k n).take 5 ++ (slotCheck Δ k ".LacProposalRefuse" ++
        (acProposalCode Δ k n).drop 32)) ++ tickTail₂ Δ k c n δt g cm on deep)) := by
    rw [← proposal_cut]; exact tickProg_eq ..
  rw [e]
  simp only [List.append_assoc]

public theorem tickProg_cut₃ : nodeOnTickProg Δ k c n δt g cm on deep =
    (nodeOnTickCode Δ n ++ acOnTickCode Δ k n ++ acProposalCode Δ k n ++
      (mkBlockCode Δ k n).take 10) ++ tickFrom₃ Δ k c n δt g cm on deep := by
  have e : nodeOnTickProg Δ k c n δt g cm on deep = nodeOnTickCode Δ n ++ (acOnTickCode Δ k n ++
      (acProposalCode Δ k n ++ (((mkBlockCode Δ k n).take 10 ++
        (slotCheck Δ k ".LmkBlockRefuse" ++ (mkBlockCode Δ k n).drop 37)) ++
          tickTail₃ Δ k c n δt g cm on deep))) := by
    rw [← mkBlock_cut]; exact tickProg_eq ..
  rw [e]
  simp only [List.append_assoc]

public theorem tickProg_cut₅ : nodeOnTickProg Δ k c n δt g cm on deep =
    (tickHead₄ Δ k n ++ onBlockProg n δt ++ (acOnBlockCode Δ k n).take 10) ++
      tickFrom₅ Δ k c n g cm on deep := by
  have e : nodeOnTickProg Δ k c n δt g cm on deep = tickHead₄ Δ k n ++ (onBlockProg n δt ++
      (((acOnBlockCode Δ k n).take 10 ++ (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++
        (acOnBlockCode Δ k n).drop 37)) ++ tickTail₅ Δ k c n g cm on deep)) := by
    rw [← acBlock_cut]; exact tickProg_block ..
  rw [e]
  simp only [List.append_assoc]

public theorem tickProg_cut₆ : nodeOnTickProg Δ k c n δt g cm on deep =
    (tickHead₄ Δ k n ++ onBlockProg n δt ++ acOnBlockCode Δ k n ++ (acToFGCode Δ k).take 2) ++
      tickFrom₆ Δ k c n g cm on deep := by
  have e : nodeOnTickProg Δ k c n δt g cm on deep = tickHead₄ Δ k n ++ (onBlockProg n δt ++
      (acOnBlockCode Δ k n ++ (((acToFGCode Δ k).take 2 ++ (slotCheck Δ k ".LacToFGRefuse" ++
        (acToFGCode Δ k).drop 29)) ++ tickTail₆ Δ k c n g cm on deep))) := by
    rw [← toFG_cut]; exact tickProg_block ..
  rw [e]
  simp only [List.append_assoc]

/-! ## The labels

Each part of the program a procedure of the call is run in, from its checks or its first directive
to the end of the program, defines the labels it uses. -/

public theorem tickProg_labels₁ :
    (".LacOnTick" ++ "Refuse") ∈ Kraken.Program.labels (tickFrom₁ Δ k c n δt g cm on deep) ∧
    (tickFrom₁ Δ k c n δt g cm on deep).usedLabels ⊆
      Kraken.Program.labels (tickFrom₁ Δ k c n δt g cm on deep) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

public theorem tickProg_labels₂ :
    ".LacProposalRefuse" ∈ Kraken.Program.labels (tickFrom₂ Δ k c n δt g cm on deep) ∧
    (tickFrom₂ Δ k c n δt g cm on deep).usedLabels ⊆
      Kraken.Program.labels (tickFrom₂ Δ k c n δt g cm on deep) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

public theorem tickProg_labels₃ :
    ".LmkBlockRefuse" ∈ Kraken.Program.labels (tickFrom₃ Δ k c n δt g cm on deep) ∧
    (tickFrom₃ Δ k c n δt g cm on deep).usedLabels ⊆
      Kraken.Program.labels (tickFrom₃ Δ k c n δt g cm on deep) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

public theorem tickProg_labels₄ :
    (onBlockProg n δt).usedLabels ⊆ Kraken.Program.labels (onBlockProg n δt) ∧
    (onBlockProg n δt ++ tickTail₄ Δ k c n g cm on deep : Program).usedLabels ⊆
      Kraken.Program.labels (onBlockProg n δt ++ tickTail₄ Δ k c n g cm on deep : Program) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

public theorem tickProg_labels₅ :
    (".LacOnBlock" ++ "Refuse") ∈ Kraken.Program.labels (tickFrom₅ Δ k c n g cm on deep) ∧
    (tickFrom₅ Δ k c n g cm on deep).usedLabels ⊆
      Kraken.Program.labels (tickFrom₅ Δ k c n g cm on deep) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

public theorem tickProg_labels₆ :
    ".LacToFGRefuse" ∈ Kraken.Program.labels (tickFrom₆ Δ k c n g cm on deep) ∧
    (tickFrom₆ Δ k c n g cm on deep).usedLabels ⊆
      Kraken.Program.labels (tickFrom₆ Δ k c n g cm on deep) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

public theorem tickProg_labels₇ :
    (attestProg n).usedLabels ⊆ Kraken.Program.labels (attestProg n) ∧
    (tickTail₆ Δ k c n g cm on deep).usedLabels ⊆
      Kraken.Program.labels (tickTail₆ Δ k c n g cm on deep) := by
  cases on <;> cases deep <;> exact ⟨by kernel_decide, by kernel_decide⟩

end

end GoldilocksAsm
