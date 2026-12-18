module

public import GoldilocksAsm.Common.Ac.Call
public import GoldilocksAsm.Common.Ac.Subroutines.Parts
import GoldilocksAsm.Common.Machine.KernelDecide

/-! # Where the subroutines of a call that can vote are

The procedures of `ac_on_tick`, `ac_on_message` and `ac_on_block` put `voteSubroutines`
(`Common/Ac/Call.lean`) after their own instructions. This file says that a program that has them
has each of the subroutines such a call needs (`VoteParts`). Nothing here depends on how an
instruction executes. -/

public section

namespace GoldilocksAsm

/-- The program `P` has the subroutines a call that can vote needs, for the parameters `Δ`, `k` and
`c` of the AC, the number `n` of validators, the parameter `committeeSize`, `committee`, and the
switch `on` of the optimistic confirmation: the shared ones (`AcParts`), those with parameters up to
the voting transition, and those of the copy of the part of `𝒜`. -/
structure VoteParts (P : Program) (Δ k c n committee : Nat) (on : Bool) : Prop where
  shared : AcParts P
  joined : ∃ b, HasAt P (joined Δ) b
  poolView : ∃ b, HasAt P (poolView n) b
  viewDeclared : ∃ b, HasAt P (viewDeclared n) b
  unlock : ∃ b, HasAt P (unlock committee) b
  head : ∃ b, HasAt P head b
  voteDomain : ∃ b, HasAt P (voteDomain Δ) b
  fastLock : ∃ b, HasAt P (fastLock k c) b
  optimistic : ∃ b, HasAt P (optimistic Δ n committee on) b
  tryVote : ∃ b, HasAt P (tryVote Δ) b
  copy : ∃ b, HasAt P acCopySubroutines b

-- The parts are compared directive by directive.
set_option maxRecDepth 100000 in
theorem HasAt.voteParts {P : Program} {b Δ k c n committee : Nat} {on : Bool}
    (h : HasAt P (voteSubroutines Δ k c n committee on) b) :
    VoteParts P Δ k c n committee on := by
  have e : ∀ pre Q post : Program, voteSubroutines Δ k c n committee on = pre ++ (Q ++ post) →
      newLabels pre Q = true → ∃ b', HasAt P Q b' := fun pre Q post e hn => h.part_of pre post e hn
  obtain ⟨_, hs⟩ := e [] acSubroutines (joined Δ ++ (poolView n ++ (viewDeclared n ++
    (unlock committee ++ (head ++ (voteDomain Δ ++ (fastLock k c ++
      (optimistic Δ n committee on ++ (tryVote Δ ++ acCopySubroutines)))))))))
    (by simp only [voteSubroutines, List.append_assoc, List.nil_append]) rfl
  exact
    { shared := hs.acParts
      joined := e acSubroutines _ (poolView n ++ (viewDeclared n ++ (unlock committee ++ (head ++
          (voteDomain Δ ++ (fastLock k c ++ (optimistic Δ n committee on ++ (tryVote Δ ++
            acCopySubroutines))))))))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      poolView := e (acSubroutines ++ joined Δ) _ (viewDeclared n ++ (unlock committee ++ (head ++
          (voteDomain Δ ++ (fastLock k c ++ (optimistic Δ n committee on ++ (tryVote Δ ++
            acCopySubroutines)))))))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      viewDeclared := e (acSubroutines ++ joined Δ ++ poolView n) _ (unlock committee ++ (head ++
          (voteDomain Δ ++ (fastLock k c ++ (optimistic Δ n committee on ++ (tryVote Δ ++
            acCopySubroutines))))))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      unlock := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n) _ (head ++
          (voteDomain Δ ++ (fastLock k c ++ (optimistic Δ n committee on ++ (tryVote Δ ++
            acCopySubroutines)))))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      head := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++ unlock committee) _
        (voteDomain Δ ++ (fastLock k c ++ (optimistic Δ n committee on ++ (tryVote Δ ++
          acCopySubroutines))))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      voteDomain := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++
          unlock committee ++ head) _
        (fastLock k c ++ (optimistic Δ n committee on ++ (tryVote Δ ++ acCopySubroutines)))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      fastLock := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++
          unlock committee ++ head ++ voteDomain Δ) _
        (optimistic Δ n committee on ++ (tryVote Δ ++ acCopySubroutines))
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      optimistic := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++
          unlock committee ++ head ++ voteDomain Δ ++ fastLock k c) _
        (tryVote Δ ++ acCopySubroutines)
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      tryVote := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++
          unlock committee ++ head ++ voteDomain Δ ++ fastLock k c ++
          optimistic Δ n committee on) _ acCopySubroutines
        (by simp only [voteSubroutines, List.append_assoc]) (by cases on <;> kernel_decide)
      copy := e (acSubroutines ++ joined Δ ++ poolView n ++ viewDeclared n ++
          unlock committee ++ head ++ voteDomain Δ ++ fastLock k c ++
          optimistic Δ n committee on ++ tryVote Δ) _ []
        (by simp only [voteSubroutines, List.append_assoc, List.append_nil])
        (by cases on <;> kernel_decide) }

end GoldilocksAsm
