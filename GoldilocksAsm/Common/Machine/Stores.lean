module

public import GoldilocksAsm.Common.Program
public import GoldilocksAsm.Common.Machine.Qwords
public import Kraken.X64.ProcSpec
import Kraken.Tactics
import Kraken.X64.Sep

/-! # A run of stores of one register

The procedures clear and set runs of quadwords of a concrete state with one `mov` each.
`stores_exec` runs such a list of stores, in any program that has them, and says which bytes the
memory holds afterwards (`fillQwords`, `Common/Machine/Qwords.lean`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels)
open Std.ExtHashMap

-- `kstep` unfolds kraken's interpreter by definitional reduction, which nests deeply.
set_option maxRecDepth 100000

/-- The store of the register `r` at the quadword `j` of what `rdi` points to. -/
@[expose] public def storeTo (r : Reg64) (j : Nat) : Directive :=
  ins (.mov (.mem (at_ .rdi (.ofNat (8 * j)))) (.reg (.low r .W64)))

/-- One store. -/
private theorem store_exec {P : Program} [WellFormedLayout P] {i : Nat} {r : Reg64} {j : Nat}
    (hd : P[i]? = some (storeTo r j)) (s : MachineData) (B : List UInt8) (p : BitVec 64)
    (R : Mem 64 → Prop) (hj : 8 * j + 8 ≤ B.length) (hl : B.length ≤ 2 ^ 64)
    (hdi : s.regs.rdi.toBitVec = p) (hm : s.dmem =⋆ Eq (B.At p) ⋆ R) :
    Eventually (step1 P.toExecutable)
      (fun st => ∃ m : Mem 64, st = ⟨{ s with dmem := m }, P.toExecutable.addrOf (i + 1)⟩ ∧
        (m =⋆ Eq ((setQword B j (s.regs.get64 r)).At p) ⋆ R))
      ⟨s, P.toExecutable.addrOf i⟩ := by
  have hJ : BitVec.ofInt 64 (Int64.ofNat (8 * j)).toInt = BitVec.ofNat 64 (8 * j) := by
    rw [← Int64.toBitVec_ofNat', ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  refine step_at (d := ins (.mov (.mem (at_ .rdi (.ofNat (8 * j)))) (.reg (.low r .W64)))) hd ?_
  cases r
  case
    rax | rbx | rcx | rdx | rsi | rdi | rsp | rbp | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 =>
    sym =>
    kstep 0
    case h_mem => tactic =>
      simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
        BitVec.ofInt_ofNat, BitVec.add_zero, hJ]
      rw [hdi]
      exact qword_sep j hm hj hl
    case h_len => exact length_qword j hj
    kstep 0
    tactic =>
    refine Eventually.done _ ⟨_, rfl, ?_⟩
    simp only [BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofInt_toInt,
      BitVec.ofInt_ofNat, BitVec.add_zero, hJ]
    rw [hdi]
    exact store_qword j _ hm hj hl

/-- **A run of stores of one register.** When the program has, from index `i` on, the stores of the
register `r` at the quadwords of the list `js` of what `rdi` points to, every execution from there
in kraken's semantics reaches the instruction after them. Only the memory has changed, and it holds
the bytes with the value of `r` at each of the quadwords (`fillQwords`). -/
public theorem stores_exec {P : Program} [WellFormedLayout P] {r : Reg64} {p : BitVec 64}
    {R : Mem 64 → Prop} : ∀ (js : List Nat) (i : Nat) (s : MachineData) (B : List UInt8),
    (∀ k, k < js.length → P[i + k]? = (js[k]?).map (storeTo r)) →
    (∀ j ∈ js, 8 * j + 8 ≤ B.length) → B.length ≤ 2 ^ 64 → s.regs.rdi.toBitVec = p →
    (s.dmem =⋆ Eq (B.At p) ⋆ R) →
    Eventually (step1 P.toExecutable)
      (fun st => ∃ m : Mem 64,
        st = ⟨{ s with dmem := m }, P.toExecutable.addrOf (i + js.length)⟩ ∧
        (m =⋆ Eq ((fillQwords B js (s.regs.get64 r)).At p) ⋆ R))
      ⟨s, P.toExecutable.addrOf i⟩
  | [], _, s, _, _, _, _, _, hm => .done _ ⟨s.dmem, rfl, hm⟩
  | j :: js, i, s, B, hP, hj, hl, hdi, hm => by
    have hj0 := hj j List.mem_cons_self
    have hlen := length_setQword (s.regs.get64 r) hj0
    refine eventually_trans _ _ _ _
      (store_exec (hP 0 (Nat.succ_pos _)) s B p R hj0 hl hdi hm) ?_
    rintro _ ⟨m, rfl, hm1⟩
    refine eventually_weaken _ _ _ _ ?_
      (stores_exec (r := r) (p := p) (R := R) js (i + 1) { s with dmem := m }
        (setQword B j (s.regs.get64 r))
        (fun k hk => ?_) (fun a ha => ?_) (by rw [hlen]; exact hl) hdi hm1)
    · rintro _ ⟨m', rfl, hm'⟩
      exact ⟨m', by rw [List.length_cons, Nat.add_comm js.length 1, Nat.add_assoc], hm'⟩
    · have := hP (k + 1) (Nat.succ_lt_succ hk)
      rw [List.getElem?_cons_succ] at this
      rw [← this, Nat.add_assoc, Nat.add_comm 1 k]
    · rw [hlen]; exact hj a (List.mem_cons_of_mem _ ha)

end GoldilocksAsm
