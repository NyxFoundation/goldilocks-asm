module

public import GoldilocksAsm.OnBlock.Correctness.ReadBack.Value
public import GoldilocksAsm.OnBlock.Correctness.ReadBack.AfterSigma
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Run
import Kraken.X64.Sep

/-! # The block handler: the specification of the procedure

`onBlock_spec` states what the program `onBlockProg n δt` (`OnBlock/Program.lean`) does, as a kraken
procedure specification (`Kraken.Executable.ProcSpec`), in terms of the abstract specification:
called on a concrete state that satisfies the representation invariant and is in the abstraction
relation with a store `st`, with a block argument, it returns, and either it rejects and leaves the
concrete state as it was, or it accepts and the concrete state is then in the abstraction relation
with the store `Store.onBlock st B` gives, for every block `B` with the fields of the abstract value
of the argument.

The execution in kraken's semantics is `onBlock_exec` (`OnBlock/Correctness/Symbolic/Run.lean`); the
concrete state it leaves is read back in `OnBlock/Correctness/ReadBack/ConcreteState.lean`,
`OnBlock/Correctness/ReadBack/Chain.lean` and `OnBlock/Correctness/ReadBack/Value.lean`, and that
the parts after the part of `Σ` are as they were in `OnBlock/Correctness/ReadBack/AfterSigma.lean`;
that the block handler on abstract values agrees with `Store.onBlock` is `onBlockExecutable_spec`
(`OnBlock/ExecutableSpec.lean`). This file puts them together. -/

namespace GoldilocksAsm

open Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The arguments of a call of the block procedure, as the System V AMD64 convention passes them in
registers: the pointer `p` to the concrete state and the pointer `q` to the block argument. -/
@[expose] public def BlockArgs (p q : BitVec 64) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = p ∧ s.regs.rsi.toBitVec = q

/-- The label `onBlock` is the address of the first directive of the program. -/
private theorem lbl_onBlock (n δt : Nat) [WellFormedLayout (onBlockProg n δt)] :
    @Labels.label! (onBlockProg n δt).toExecutable.labels "onBlock" =
      (onBlockProg n δt).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- Memory that holds three things and the rest holds them with the first one third. -/
private theorem third {m : Mem 64} {S X Y R : Mem 64 → Prop} (h : m =⋆ S ⋆ (X ⋆ (Y ⋆ R))) :
    m =⋆ X ⋆ (Y ⋆ (S ⋆ R)) := by
  rw [sep_comm_l Y S R, sep_comm_l X S _]; exact h

/-- And with the third one first. -/
private theorem first {m : Mem 64} {S X Y R : Mem 64 → Prop} (h : m =⋆ X ⋆ (Y ⋆ (S ⋆ R))) :
    m =⋆ S ⋆ (X ⋆ (Y ⋆ R)) := by
  rw [sep_comm_l Y S R, sep_comm_l X S _] at h; exact h

/-- **The specification of the procedure, with the parts after the part of `Σ`**: what
`onBlock_spec` says, and that every quadword after the part of `Σ` (the metadata of the blocks, the
part of `Λ` and the part of `𝒜`) is as it was. -/
public theorem onBlock_sigma (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    {ACP : Type} [WellFormedLayout (onBlockProg P.n P.δt)]
    (B : ConcreteState) (A : List UInt8) (st : Store P ACP) (p q : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) :
    (onBlockProg P.n P.δt).toExecutable.ProcSpec
      (@Labels.label! (onBlockProg P.n P.δt).toExecutable.labels "onBlock") ra
      (fun s =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (A.At q) ⋆ R)) ra s ∧
        BlockArgs p q s ∧ A.length = argBytes ∧ Inv P.n B.bytes ∧ Abs B.bytes st)
      (fun s s' => ∃ B' : ConcreteState,
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ (Eq (A.At q) ⋆ R)) ra s s' ∧
        Inv P.n B'.bytes ∧
        (∀ j, sigmaQwords ≤ j → qwordAt B'.bytes j = qwordAt B.bytes j) ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧ ∃ a, absArg P.n A = some a ∧
            ∀ blk : NodeBlock P ACP, a.Of blk →
              ∃ st', Store.onBlock st blk = some st' ∧ Abs B'.bytes st')) ∧
        (absArg P.n A = none → s'.regs.rax.toBitVec = 0#64) ∧
        ∀ a, absArg P.n A = some a → ∀ blk : NodeBlock P ACP, a.Of blk →
          (s'.regs.rax.toBitVec = 0#64 ↔
            (Store.onBlock st blk = none ∨ blockCount B.bytes = blockCapacity ∨
              blockAttCapacity < argCount A ∨
              attCapacity < (st.addAtts blk.fgPayload).atts.length))) := by
  rintro t ⟨⟨-, hdf, hmem⟩, ⟨hdi, hsi⟩, hAlen, hI, hAbs⟩
  simp only [Owned.zero, emp_sep] at hmem
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have hab : argBytes = 432 := rfl
  rw [lbl_onBlock]
  refine eventually_weaken _ _ _ _ ?_
    (onBlock_exec P.n hN hδ t ra A B.bytes p q R (by omega) (by omega) B.size hI.attCount_le
      hI.blockCount_le hdi hsi
      (third hmem))
  rintro ⟨s', pc⟩ ⟨hpc, hsp, hdf', hsv, hout⟩
  dsimp only at hpc hsp hdf' hsv hout ⊢
  have hret : ∀ B'' : List UInt8,
      (s'.dmem =⋆ Eq (B''.At p) ⋆ (Eq (A.At q) ⋆ (RetCell ra t.regs.rsp.toBitVec ⋆ R))) →
      (s'.dmem =⋆ Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆
        (Eq (B''.At p) ⋆ (Eq (A.At q) ⋆ R)))) := by
    intro B'' h
    simp only [Owned.zero, emp_sep]
    exact Owned.intro (first h) (Int.toBytes_length _ _)
  have hspec := onBlockExecutable_spec P B st hI hAbs
  rcases hout with ⟨hax, i, hac, hm⟩ | ⟨hax, hrej, hm⟩
  · -- accepted
    obtain ⟨a, hd⟩ := absArg_of_argChecked hac.1
    have hval := onBlockExecutable_acceptedState P hN B.size hI hac hd
    refine ⟨hpc, ⟨acceptedState P.n P.δt A B.bytes i,
      length_acceptedState hN B.size hI.attCount_le hac⟩,
      ⟨hsp, hdf'.trans hdf, hsv, hret _ hm⟩, Inv_acceptedState_params P hN B.size hI hac,
      fun j hj => qwordAt_acceptedState_after hN B.size hI.attCount_le hac hj,
      .inr ⟨hax, a, hd, fun blk hb => ?_⟩, fun h => ?_, fun a' hd' blk hb => ?_⟩
    · obtain ⟨st', ho, hA'⟩ := (hspec.2 a blk hb).2 _ hval
      exact ⟨st', ho, hA' ⟨_, length_acceptedState hN B.size hI.attCount_le hac⟩ rfl⟩
    · rw [hd] at h; exact absurd h (by simp)
    · rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      refine ⟨fun h => absurd (hax.symm.trans h) h10, fun h => ?_⟩
      have hnn : ¬ onBlockExecutable P (absValue P.n B.bytes) (some a) = none := by
        rw [hval]; simp
      refine absurd ((hspec.2 a blk hb).1.2 ?_) hnn
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd hac.1.1 (Nat.not_le.2 h)
      · exact .inr (.inr (.inr h))
  · -- rejected
    refine ⟨hpc, B, ⟨hsp, hdf'.trans hdf, hsv, hret _ (by rw [hm]; exact third hmem)⟩, hI,
      fun _ _ => rfl,
      .inl ⟨hax, rfl⟩, fun _ => hax, fun a hd blk hb => ⟨fun _ => ?_, fun _ => hax⟩⟩
    by_cases hc : argCount A ≤ blockAttCapacity
    · rcases (hspec.2 a blk hb).1.1 (onBlockExecutable_rejects P hI hd hc hrej) with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · rw [hb.2.2.2.2, length_atts_of_absArg hd] at h
        exact absurd (Nat.min_le_right _ _) (Nat.not_le.2 h)
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl (Nat.not_le.1 hc)))

/-- **The specification of the procedure of the block handler**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`).

For parameters `P` of the abstract specification whose number of validators `n` is at most
`validatorLimit` and whose `δt` fits in 64 bits, for every contents `B` of a concrete state that
satisfy the representation invariant, every contents `A` of a block argument, and every store `st`
that `B` is in the abstraction relation with: entered at the label `onBlock` under the System V
AMD64 convention (`SysV.Call`: the return address `ra` on top of the stack) with the pointer `p` to
the concrete state and the pointer `q` to the block argument as arguments, in memory that holds the
concrete state at `p` and the block argument at `q`, every execution in kraken's semantics reaches
the return address `ra`, and at that point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the block argument and the rest of the memory `R` are unchanged),
  and the memory holds `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `rax` is 1 (accepted), the argument has an abstract
  value `a`, and for every block `blk` with the fields of `a` (`a.Of blk`), `Store.onBlock st blk`
  is some store `st'` and `B'` is in the abstraction relation with `st'`;
- an argument that does not have an abstract value (`proposer ≥ n`, or the `val` of one of the
  attestations it carries is not below `n`: `absArg_eq_none_iff`) is rejected;
- and for every abstract value `a` of the argument and every block `blk` with the fields of `a`, it
  is rejected exactly when `Store.onBlock st blk` is none, or the concrete state is full of blocks,
  or the block carries more attestations than `blockAttCapacity`, or the attestations of the store
  with those of the block added are more than `attCapacity`.

The only hypotheses are the calling convention, the ownership of the concrete state and of the block
argument, the representation invariant, the abstraction relation, that `n` is at most
`validatorLimit`, that `δt` fits in 64 bits, and kraken's assumption on the placement of the program
(`WellFormedLayout`). -/
public theorem onBlock_spec (P : Params) (hN : P.n ≤ validatorLimit) (hδ : P.δt < 2 ^ 64)
    {ACP : Type} [WellFormedLayout (onBlockProg P.n P.δt)]
    (B : ConcreteState) (A : List UInt8) (st : Store P ACP) (p q : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) :
    (onBlockProg P.n P.δt).toExecutable.ProcSpec
      (@Labels.label! (onBlockProg P.n P.δt).toExecutable.labels "onBlock") ra
      (fun s =>
        SysV.Call 0 (Eq (B.bytes.At p) ⋆ (Eq (A.At q) ⋆ R)) ra s ∧
        BlockArgs p q s ∧ A.length = argBytes ∧ Inv P.n B.bytes ∧ Abs B.bytes st)
      (fun s s' => ∃ B' : ConcreteState,
        SysV.Ret 0 (Eq (B'.bytes.At p) ⋆ (Eq (A.At q) ⋆ R)) ra s s' ∧
        Inv P.n B'.bytes ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧ ∃ a, absArg P.n A = some a ∧
            ∀ blk : NodeBlock P ACP, a.Of blk →
              ∃ st', Store.onBlock st blk = some st' ∧ Abs B'.bytes st')) ∧
        (absArg P.n A = none → s'.regs.rax.toBitVec = 0#64) ∧
        ∀ a, absArg P.n A = some a → ∀ blk : NodeBlock P ACP, a.Of blk →
          (s'.regs.rax.toBitVec = 0#64 ↔
            (Store.onBlock st blk = none ∨ blockCount B.bytes = blockCapacity ∨
              blockAttCapacity < argCount A ∨
              attCapacity < (st.addAtts blk.fgPayload).atts.length))) := by
  intro s hs
  refine eventually_weaken _ _ _ _ ?_ (onBlock_sigma P hN hδ B A st p q ra R s hs)
  rintro s' ⟨hpc, B', hret, hI', -, h⟩
  exact ⟨hpc, B', hret, hI', h⟩

end GoldilocksAsm
