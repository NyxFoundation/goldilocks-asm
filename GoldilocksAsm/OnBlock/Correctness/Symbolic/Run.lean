module

public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Adds
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Votes
public import GoldilocksAsm.OnBlock.Correctness.Model.Accepted
import Kraken.Tactics
import Kraken.X64.Sep

/-! # The execution of the block procedure, from the entry to the return

This file puts the parts of the execution of the program `onBlockProg n δt` (`OnBlock/Program.lean`)
in kraken's x86-64 semantics (`step1`) together. Nothing in it defines how an instruction executes,
and no instruction is executed here: each part is a lemma of another file.

`onBlock_exec` runs the program from the entry, with the pointer to the concrete state in `rdi` and
the pointer to the block argument in `rsi`, back to the caller. When every step that decides passes
(`Accepts`, `OnBlock/Correctness/Model/Accepted.lean`), `rax` holds 1 and the concrete state is as
`acceptedState` (`OnBlock/Correctness/Model/Adds.lean`) says. When one of them fails (`Rejects`),
`rax` holds 0 and the memory is as it was. In both cases the callee-saved registers are as they
were, and of the memory only the concrete state is changed.

The proofs follow the program: the steps that decide (`run_decides`: `onBlock_checks`,
`onBlock_scan`, `onBlock_anc`, `onBlock_asserts`, `onBlock_counts`), then the steps that write
(`run_writes`: `onBlock_starts`, `onBlock_votes`, `onBlock_finalizes`, `onBlock_events`,
`onBlock_takes`, `onBlock_moves`, `onBlock_adds`), then the return (`onBlock_accepts`,
`onBlock_rejects`). -/

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The same for the second and the third of three things. -/
private theorem inner {m : Mem 64} {P Q S R : Mem 64 → Prop} (h : m =⋆ P ⋆ (Q ⋆ (S ⋆ R))) :
    m =⋆ P ⋆ (S ⋆ (Q ⋆ R)) := by
  rw [sep_comm_l S Q R]; exact h

/-- The third of three things first. -/
private theorem third {m : Mem 64} {P Q S R : Mem 64 → Prop} (h : m =⋆ P ⋆ (Q ⋆ (S ⋆ R))) :
    m =⋆ S ⋆ (P ⋆ (Q ⋆ R)) := swap (inner h)

private theorem savedRegs_trans {a b c : MachineData} (h1 : SavedRegs a b) (h2 : SavedRegs b c) :
    SavedRegs a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

section
variable (n : Nat) {δt : Nat} [WellFormedLayout (onBlockProg n δt)]

/-- The steps that decide: from the entry to the label `.LblockRoom` when all of them pass, with
the pointer to the block with the root `parent` in `r8`, and to the label `.LblockReject` when one
of them fails. -/
private theorem run_decides (hn : n < 2 ^ 64) (s : MachineData) (A B : List UInt8) (p q : BitVec 64)
    (RA RB : Mem 64 → Prop) (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64)
    (hB : 8 * stateQwords ≤ B.length) (hBl : B.length ≤ 2 ^ 64)
    (hcB : attCount B ≤ attCapacity) (hbc : blockCount B ≤ blockCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hmA : s.dmem =⋆ Eq (A.At q) ⋆ RA) (hmB : s.dmem =⋆ Eq (B.At p) ⋆ RB) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Preserved s st.data ∧
        ((st.pc = (onBlockProg n δt).toExecutable.addrOf 175 ∧ ∃ i, Accepts n A B i ∧
            st.data.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i)) ∨
         (st.pc = (onBlockProg n δt).toExecutable.addrOf 528 ∧ Rejects n A B)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 0⟩ := by
  have hrq : stateQwords = 788864 := rfl
  -- what a later step needs of the state, from what the earlier steps preserve
  have at_ : ∀ {t : MachineData}, Preserved s t →
      t.regs.rdi.toBitVec = p ∧ t.regs.rsi.toBitVec = q ∧
      (t.dmem =⋆ Eq (A.At q) ⋆ RA) ∧ (t.dmem =⋆ Eq (B.At p) ⋆ RB) := by
    intro t h
    refine ⟨by rw [h.2.2.2.2.1]; exact hdi, by rw [h.2.2.2.2.2]; exact hsi, ?_, ?_⟩
    · rw [h.2.2.2.1]; exact hmA
    · rw [h.2.2.2.1]; exact hmB
  refine eventually_trans _ _ _ _
    (onBlock_checks n hn s A B p q RA RB hA hAl (by omega) hBl hdi hsi hmA hmB) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, h⟩
  rcases h with ⟨hpc1, hck⟩ | ⟨hpc1, hno⟩
  rotate_left
  · exact .done _ ⟨hp1, .inr ⟨hpc1, .inl hno⟩⟩
  dsimp only at hp1 hpc1
  subst hpc1
  obtain ⟨hdi1, hsi1, hmA1, hmB1⟩ := at_ hp1
  refine eventually_trans _ _ _ _
    (onBlock_scan n s1 A B p q RA RB hA hAl hB hBl hbc hdi1 hsi1 hmA1 hmB1) ?_
  rintro ⟨s2, pc2⟩ ⟨hp2, h⟩
  rcases h with ⟨hpc2, hfr, ⟨i, hpf, h82⟩, hdx2⟩ | ⟨hpc2, hno⟩
  rotate_left
  · exact .done _ ⟨hp1.trans hp2, .inr ⟨hpc2, .inr (.inl hno)⟩⟩
  dsimp only at hp2 hpc2 h82 hdx2
  subst hpc2
  have hp12 := hp1.trans hp2
  obtain ⟨hdi2, hsi2, hmA2, hmB2⟩ := at_ hp12
  have hi := hpf.1
  refine eventually_trans _ _ _ _
    (onBlock_anc n s2 A B p q RA RB hA hAl hB hBl hbc (by omega) hdi2 hsi2 hdx2 hmA2 hmB2) ?_
  rintro ⟨s3, pc3⟩ ⟨hp3, h83, h⟩
  rcases h with ⟨hpc3, hanc⟩ | ⟨hpc3, hno⟩
  rotate_left
  · exact .done _ ⟨hp12.trans hp3, .inr ⟨hpc3, .inr (.inr (.inl hno))⟩⟩
  dsimp only at hp3 hpc3 h83
  subst hpc3
  have hp13 := hp12.trans hp3
  obtain ⟨hdi3, hsi3, hmA3, hmB3⟩ := at_ hp13
  have h83' : s3.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i) := by rw [h83]; exact h82
  refine eventually_trans _ _ _ _
    (onBlock_asserts n s3 A B p q RA RB i hA hAl hB hBl (by omega) hck.1 hsi3 h83' hmA3 hmB3) ?_
  rintro ⟨s4, pc4⟩ ⟨hp4, h84, h⟩
  rcases h with ⟨hpc4, has⟩ | ⟨hpc4, hno⟩
  rotate_left
  · exact .done _ ⟨hp13.trans hp4, .inr ⟨hpc4, .inr (.inr (.inr (.inl ⟨i, hpf, hno⟩)))⟩⟩
  dsimp only at hp4 hpc4 h84
  subst hpc4
  have hp14 := hp13.trans hp4
  obtain ⟨hdi4, hsi4, hmA4, hmB4⟩ := at_ hp14
  refine eventually_weaken _ _ _ _ ?_
    (onBlock_counts n s4 A B p q RA RB hA hAl hB hBl hcB hck.1 hdi4 hsi4 hmA4 hmB4)
  rintro ⟨s5, pc5⟩ ⟨hp5, h85, h⟩
  dsimp only at hp5 h85 h
  rcases h with ⟨hpc5, hroom⟩ | ⟨hpc5, hno⟩
  · refine ⟨hp14.trans hp5, .inl ⟨hpc5, i, ⟨hck, hfr, hpf, hanc, has, hroom⟩, ?_⟩⟩
    show s5.regs.r8.toBitVec = _
    rw [h85, h84]; exact h83'
  · exact ⟨hp14.trans hp5, .inr ⟨hpc5, .inr (.inr (.inr (.inr hno)))⟩⟩

/-- The steps that write: from the label `.LblockRoom`, with the pointer to the block with the root
`parent` in `r8`, to the label `.LblockAdded`, with the concrete state changed in everything but the
number of blocks. -/
private theorem run_writes (hN : n ≤ validatorLimit) (hδ : δt < 2 ^ 64) (s : MachineData)
    (A B : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop) (i : Nat)
    (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (hac : Accepts n A B i)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (h8 : s.regs.r8.toBitVec = p + BitVec.ofNat 64 (8 * blockAt i))
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (A.At q) ⋆ R)) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => Saved s st.data ∧
        (st.data.dmem =⋆ Eq ((addItems A (cachedState n δt A B i) (argCount A)).At p) ⋆
          (Eq (A.At q) ⋆ R)) ∧
        (addItems A (cachedState n δt A B i) (argCount A)).length = stateBytes ∧
        st.pc = (onBlockProg n δt).toExecutable.addrOf 522)
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 175⟩ := by
  obtain ⟨⟨c1, -, -, c4, c5⟩, -, hpf, -, -, hroom⟩ := hac
  have hrb : stateBytes = 6310912 := rfl
  have hrq : stateQwords = 788864 := rfl
  have hvl : validatorLimit = 1048576 := rfl
  have hn : n < 2 ^ 64 := by omega
  have hB' : 8 * stateQwords ≤ B.length := by omega
  have hBl : B.length ≤ 2 ^ 64 := by omega
  have hv : ∀ k < (qwordAt A 5).toNat, (qwordAt A (6 + 6 * k)).toNat < validatorLimit :=
    fun k hk => Nat.lt_of_lt_of_le (c5 k hk) hN
  refine eventually_trans _ _ _ _
    (onBlock_starts n s A B p q _ _ i hA hAl hB' hBl hpf.1 c4 hdi hsi h8 (swap hm) hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hs1, hdx1, hm1, hpc1⟩
  dsimp only at hs1 hdx1 hm1 hpc1
  subst hpc1
  refine eventually_trans _ _ _ _
    (onBlock_votes n s1 A B p q R i hA hAl hB' hBl c4 c1 hv (by rw [hs1.2.2.2.2]; exact hsi)
      hdx1 hm1) ?_
  rintro ⟨s2, pc2⟩ ⟨hs2, hdx2, hm2, hpc2⟩
  dsimp only at hs2 hdx2 hm2 hpc2
  subst hpc2
  rw [← hdx2] at hdx1
  refine eventually_trans _ _ _ _ (onBlock_finalizes n hn s2 A B p _ i hB' hBl c4 hv hdx1 hm2) ?_
  rintro ⟨s3, pc3⟩ ⟨hs3, hdx3, h93, h103, hm3, hpc3⟩
  dsimp only at hs3 hdx3 h93 h103 hm3 hpc3
  subst hpc3
  rw [← hdx3] at hdx1
  refine eventually_trans _ _ _ _
    (onBlock_events n hn hδ s3 A B p _ i hB' hBl c4 hv hdx1 h93 h103 hm3) ?_
  rintro ⟨s4, pc4⟩ ⟨hs4, hdx4, hm4, hpc4⟩
  dsimp only at hs4 hdx4 hm4 hpc4
  subst hpc4
  rw [← hdx4] at hdx1
  have hs14 : Saved s s4 := ((hs1.trans hs2).trans hs3).trans hs4
  refine eventually_trans _ _ _ _
    (onBlock_takes n s4 A B p _ i hB' hBl c4 hv (by rw [hs14.2.2.2.1]; exact hdi) hdx1 hm4) ?_
  rintro ⟨s5, pc5⟩ ⟨hs5, hdx5, hm5, hpc5⟩
  dsimp only at hs5 hdx5 hm5 hpc5
  subst hpc5
  rw [← hdx5] at hdx1
  have hs15 : Saved s s5 := hs14.trans hs5
  refine eventually_trans _ _ _ _
    (onBlock_moves n s5 A B p _ i hB' hBl c4 hv (by rw [hs15.2.2.2.1]; exact hdi) hdx1 hm5) ?_
  rintro ⟨s6, pc6⟩ ⟨hs6, hdx6, hm6, hpc6⟩
  dsimp only at hs6 hdx6 hm6 hpc6
  subst hpc6
  have hs16 : Saved s s6 := hs15.trans hs6
  have hX : (cachedState n δt A B i).length = stateBytes := by
    rw [length_cachedState hB' c4 hv]; exact hB
  have hf : Fits A (cachedState n δt A B i) :=
    fits_of_room hX (room_cachedState hB' c4 hv hcB hroom)
  refine eventually_weaken _ _ _ _ ?_
    (onBlock_adds n s6 A _ p q R hA hAl hX (by rw [attCount_cachedState hB' c4 hv]; exact hcB) c1 hf
      (by rw [hs16.2.2.2.1]; exact hdi) (by rw [hs16.2.2.2.2]; exact hsi) hm6)
  rintro ⟨s7, pc7⟩ ⟨hs7, hm7, hpc7⟩
  exact ⟨hs16.trans hs7, hm7, length_addItems hX hf _ (Nat.le_refl _), hpc7⟩

/-- **The execution of the block procedure.** From the entry, with the pointer `p` to the concrete
state `B` in `rdi`, the pointer `q` to the block argument `A` in `rsi` and the return address `ra`
on the stack, every execution in kraken's semantics returns to the caller. Either `rax` holds 1,
every step that decides passes with the block at some index `i` as the one with the root `parent`
(`Accepts`), and the concrete state is `acceptedState n δt A B i`; or `rax` holds 0, one of the
steps fails (`Rejects`), and the memory is as it was. The callee-saved registers are as they were,
and of the memory only the concrete state is changed. -/
public theorem onBlock_exec (hN : n ≤ validatorLimit) (hδ : δt < 2 ^ 64) (s : MachineData)
    (ra : Int64) (A B : List UInt8) (p q : BitVec 64) (R : Mem 64 → Prop)
    (hA : 8 * 54 ≤ A.length) (hAl : A.length ≤ 2 ^ 64) (hB : B.length = stateBytes)
    (hcB : attCount B ≤ attCapacity) (hbc : blockCount B ≤ blockCapacity)
    (hdi : s.regs.rdi.toBitVec = p) (hsi : s.regs.rsi.toBitVec = q)
    (hm : s.dmem =⋆ Eq (B.At p) ⋆ (Eq (A.At q) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R))) :
    Eventually (step1 (onBlockProg n δt).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 ∧
        st.data.df = s.df ∧ SavedRegs s st.data ∧
        ((st.data.regs.rax.toBitVec = 1#64 ∧ ∃ i, Accepts n A B i ∧
            (st.data.dmem =⋆ Eq ((acceptedState n δt A B i).At p) ⋆
              (Eq (A.At q) ⋆ (RetCell ra s.regs.rsp.toBitVec ⋆ R)))) ∨
         (st.data.regs.rax.toBitVec = 0#64 ∧ Rejects n A B ∧ st.data.dmem = s.dmem)))
      ⟨s, (onBlockProg n δt).toExecutable.addrOf 0⟩ := by
  have hrb : stateBytes = 6310912 := rfl
  have hrq : stateQwords = 788864 := rfl
  have hvl : validatorLimit = 1048576 := rfl
  refine eventually_trans _ _ _ _
    (run_decides n (by omega) s A B p q _ _ hA hAl (by omega) (by omega) hcB hbc hdi hsi (swap hm)
      hm) ?_
  rintro ⟨s1, pc1⟩ ⟨hp1, h⟩
  rcases h with ⟨hpc1, i, hac, h81⟩ | ⟨hpc1, hrej⟩
  rotate_left
  · dsimp only at hp1 hpc1
    subst hpc1
    refine eventually_weaken _ _ _ _ ?_
      (onBlock_rejects n s1 ra (Eq (B.At p) ⋆ (Eq (A.At q) ⋆ R))
        (by rw [hp1.2.2.2.1, hp1.1]; exact third hm))
    rintro ⟨s2, pc2⟩ ⟨hpc2, hsp2, hdf2, hsv2, hd2, hax2⟩
    dsimp only at hpc2 hsp2 hdf2 hsv2 hd2 hax2
    exact ⟨hpc2, by rw [hsp2, hp1.1], hdf2.trans hp1.2.2.1, savedRegs_trans hp1.2.1 hsv2,
      .inr ⟨hax2, hrej, hd2.trans hp1.2.2.2.1⟩⟩
  dsimp only at hp1 hpc1 h81
  subst hpc1
  refine eventually_trans _ _ _ _
    (run_writes n hN hδ s1 A B p q _ i hA hAl hB hcB hac (by rw [hp1.2.2.2.2.1]; exact hdi)
      (by rw [hp1.2.2.2.2.2]; exact hsi) h81 (by rw [hp1.2.2.2.1]; exact hm)) ?_
  rintro ⟨s2, pc2⟩ ⟨hs2, hm2, hl2, hpc2⟩
  dsimp only at hs2 hm2 hpc2
  subst hpc2
  have hs : Saved s s2 := hp1.saved.trans hs2
  refine eventually_weaken _ _ _ _ ?_
    (onBlock_accepts n s2 ra _ p (Eq (A.At q) ⋆ R) hl2 (by rw [hs.2.2.2.1]; exact hdi)
      (by rw [hs.1]; exact inner hm2))
  rintro ⟨s3, pc3⟩ ⟨hpc3, hsp3, hdf3, hsv3, hm3, hax3⟩
  dsimp only at hpc3 hsp3 hdf3 hsv3 hm3 hax3
  rw [hs.1] at hm3 hsp3
  exact ⟨hpc3, hsp3, hdf3.trans hs.2.2.1, savedRegs_trans hs.2.1 hsv3,
    .inl ⟨hax3, i, hac, inner hm3⟩⟩

end
end GoldilocksAsm
