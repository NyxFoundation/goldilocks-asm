module

public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.Common.Ac.Subroutines.SlotReadBack
import Kraken.X64.Sep

/-! # The checks on the time and the slot, and the move of the current slot, in a call

`slot_run` runs the checks on the time and the slot (`Common/Ac/SlotCheck.lean`) as a step of the
proof about a procedure, in the style of `Common/Machine/Operands.lean`. `MovedTo` says what
`.LadvanceSlot` leaves of the concrete state, and `MovedTo.value` reads it as the value
`advanceSlot` gives. Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The concrete state `B'` is `B` with the current slot moved to the slot `σ`. -/
@[expose] def MovedTo (B B' : List UInt8) (σ : BitVec 64) : Prop :=
  (σ = qwordAt B 788679 ∧ B' = B) ∨ (0 < σ.toNat - (qwordAt B 788679).toNat ∧
    Advanced B B' σ (σ.toNat - (qwordAt B 788679).toNat))

/-- The move of the current slot, on the abstract value and the representation invariant. -/
theorem MovedTo.value {n : Nat} {B B' : List UInt8} {σ : BitVec 64} (hn : n ≤ validatorLimit)
    (hI : InvNode n B) (hle : (qwordAt B 788679).toNat ≤ σ.toNat) (h : MovedTo B B' σ) :
    absNodeValue n B' = advanceSlot (absNodeValue n B) σ.toNat ∧ InvNode n B' := by
  rcases h with ⟨e, rfl⟩ | ⟨he, hadv⟩
  · refine ⟨?_, hI⟩
    rw [e]; exact (advanceSlot_self n B').symm
  · exact ⟨absNodeValue_advanced hn hI he (by omega) hadv, InvNode_advanced hI hadv⟩

/-- The quadwords before the part of `𝒜` stay. -/
theorem MovedTo.before {B B' : List UInt8} {σ : BitVec 64} (h : MovedTo B B' σ) (j : Nat)
    (hj : j < 788679) : qwordAt B' j = qwordAt B j := by
  rcases h with ⟨-, rfl⟩ | ⟨-, h⟩
  · rfl
  · exact h.before j hj

/-- The registers the checks keep. -/
theorem slot_keeps {s st : MachineData} (h : SlotKept s st) :
    Keeps [.rax, .rcx, .rdx, .r8] s.regs st.regs := by
  obtain ⟨h1, ⟨h2, h3, h4, h5, h6, h7⟩, -, -, h8, h9, h10, h11, h12⟩ := h
  intro r hr
  cases r
  case rax | rcx | rdx | r8 => exact absurd (by decide) hr
  all_goals
    simp only [Reg64s.get64, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The checks on the time and the slot, in a program that has them at an index. -/
theorem slot_run {Δ k : Nat} {reject : String} {pre rest : Program} {n : Nat}
    (hP : P = pre ++ (slotCheck Δ k reject ++ rest))
    (hreject : reject ∈ Kraken.Program.labels (slotCheck Δ k reject ++ rest : Program))
    (hbound : (slotCheck Δ k reject ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k reject ++ rest : Program))
    (hn : P.findIdx? (·.isLabel reject) = some n)
    (hΔ : Δ < 2 ^ 64) (hk : k ≤ lockWindowLimit) (s : MachineData)
    (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (hB : 8 * acAt + 8 ≤ B.length)
    (hBl : B.length ≤ 2 ^ 64) (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R)
    (h1 : ∀ st : MachineData, SlotKept s st → st.regs.rdx = s.regs.rdx →
      SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat s.regs.rdx.toBitVec.toNat →
      Runs ⟨st, (exe).addrOf (pre.length + 27)⟩)
    (h2 : ∀ st : MachineData, SlotKept s st →
      ¬ SlotPasses Δ k (qwordAt B acAt).toNat s.regs.rsi.toBitVec.toNat s.regs.rdx.toBitVec.toNat →
      Runs ⟨st, (exe).addrOf n⟩) :
    Runs ⟨s, (exe).addrOf pre.length⟩ := by
  subst hP
  refine eventually_trans _ _ _ _
    (slotCheck_exec_at Δ k reject pre rest hreject hbound hΔ hk s B p R hB hBl hdi hm) ?_
  rintro ⟨st, pc⟩ ⟨hkept, (⟨hpc, hdx, -, hp⟩ | ⟨hpc, hp⟩)⟩
  · dsimp only at hkept hpc hdx
    subst hpc
    exact h1 st hkept hdx hp
  · dsimp only at hkept hpc
    subst hpc
    rw [Labels.label!_of_label? (label?_eq_some_addrOf hn)]
    exact h2 st hkept hp

end

end GoldilocksAsm
