module

public import GoldilocksAsm.AcOnTick.Program
public import GoldilocksAsm.AcOnTick.Executable
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import GoldilocksAsm.AcOnTick.Correctness.Symbolic
import GoldilocksAsm.AcOnTick.ExecutableSpec
import GoldilocksAsm.AcRestart.ExecutableSpec
import GoldilocksAsm.Common.Machine.KernelDecide
import Kraken.X64.Sep

/-! # `ac_on_tick`: the specification of the procedure

`acOnTick_spec` states what the program `acOnTickProg Δ k c n g committee on`
(`AcOnTick/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of `AC.acOnTick` of the abstract specification and the
abstraction relation.

The execution in kraken's semantics is `acOnTick_exec` (`AcOnTick/Correctness/Symbolic.lean`),
which puts together those of the subroutines (`Common/Ac/Subroutines/`) and reads what they leave as
`acOnTickStep`. `acOnTick_left_value` reads what it leaves as `acOnTickExecutable`,
`acOnTick_value` is the two together, and `acOnTickExecutable_spec`
(`AcOnTick/ExecutableSpec.lean`) turns the value into what the abstract specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The arguments of the procedure of `ac_on_tick`, as the System V AMD64 convention passes them:
the pointer `p` to the concrete state, the time `t`, its slot `s`, the validator `v`, and its vote
permission `pm` of the slot. -/
@[expose] public def AcOnTickArgs (p t s v pm : BitVec 64) (d : MachineData) : Prop :=
  TimeArgs p t s d ∧ d.regs.rcx.toBitVec = v ∧ d.regs.r8.toBitVec = pm

/-- The label `acOnTick` is the address of the first directive of the program. -/
private theorem lbl_acOnTick (Δ k c n g cm : Nat) (on : Bool)
    [WellFormedLayout (acOnTickProg Δ k c n g cm on)] :
    @Labels.label! (acOnTickProg Δ k c n g cm on).toExecutable.labels "acOnTick" =
      (acOnTickProg Δ k c n g cm on).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

private theorem has_code (Δ k c n g cm : Nat) (on : Bool) :
    HasAt (acOnTickProg Δ k c n g cm on) (acOnTickCode Δ k n) 0 := by
  have h : HasAt (acOnTickProg Δ k c n g cm on) ([] ++ (acOnTickCode Δ k n ++
      (voteSubroutines Δ k c n cm on ++ confirmation Δ k g cm))) 0 := by
    rw [List.nil_append, ← List.append_assoc]; exact HasAt.refl _
  exact h.part rfl

private theorem has_vote (Δ k c n g cm : Nat) (on : Bool) :
    VoteParts (acOnTickProg Δ k c n g cm on) Δ k c n cm on := by
  have h : HasAt (acOnTickProg Δ k c n g cm on) (acOnTickCode Δ k n ++
      (voteSubroutines Δ k c n cm on ++ confirmation Δ k g cm)) 0 := by
    rw [← List.append_assoc]; exact HasAt.refl _
  exact (h.part (by cases on <;> kernel_decide)).voteParts

private theorem has_confirmation (Δ k c n g cm : Nat) (on : Bool) :
    ∃ b, HasAt (acOnTickProg Δ k c n g cm on) (confirmation Δ k g cm) b := by
  have h : HasAt (acOnTickProg Δ k c n g cm on) ((acOnTickCode Δ k n ++
      voteSubroutines Δ k c n cm on) ++ (confirmation Δ k g cm ++ [])) 0 := by
    rw [List.append_nil]; exact HasAt.refl _
  exact ⟨_, h.part (by cases on <;> kernel_decide)⟩

/-- The program from the checks on defines the labels it uses. -/
private theorem labels_defined (Δ k c n g cm : Nat) (on : Bool) :
    (".LacOnTick" ++ "Refuse") ∈ Kraken.Program.labels
      (slotCheck Δ k (".LacOnTick" ++ "Refuse") ++ (acOnTickProg Δ k c n g cm on).drop 37 :
        Program) ∧
    (slotCheck Δ k (".LacOnTick" ++ "Refuse") ++ (acOnTickProg Δ k c n g cm on).drop 37 :
        Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k (".LacOnTick" ++ "Refuse") ++
        (acOnTickProg Δ k c n g cm on).drop 37 : Program) := by
  cases on <;> exact ⟨by kernel_decide, by kernel_decide⟩

/-- `acOnTickExecutable` when the time and the slot pass the checks: the test of the capacities
on the value of `acOnTickStep`. -/
private theorem executable_of_step (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n)
    (mv : Bool) (t s : Nat)
    (h : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)) :
    acOnTickExecutable sp v self mv t s =
      if (acOnTickStep sp v self mv t s).1.locks.dedup.length ≤ lockCapacity ∧
          (acOnTickStep sp v self mv t s).1.pool.length ≤ voteCapacity then
        some ({ (acOnTickStep sp v self mv t s).1 with
          locks := (acOnTickStep sp v self mv t s).1.locks.dedup },
          (acOnTickStep sp v self mv t s).2)
      else none := by
  unfold acOnTickExecutable
  rw [ite_eq_left h]

/-- **What a call of `ac_on_tick` leaves, read as `acOnTickExecutable`.** For a concrete state `B`
that satisfies the representation invariant, the concrete state `B'` and the two quadwords `rax` and
`rdx` that `acOnTick_exec` says the procedure leaves, for the time `τ`, the slot `σ`, the validator
`v` and its vote permission `pm`: `B'` satisfies the representation invariant, and either `rax` is
0, `B'` is `B`, and `v` is not below `n` or `acOnTickExecutable` rejects, or `v` is below `n`, the
abstract value of `B'` is the one `acOnTickExecutable` returns, and `rax` is 1 when it returns no
vote and 2, with the root of the head in `rdx`, when it returns the vote of `v` in the slot `σ`. The
node handler of a tick, which calls the procedure, reads what it leaves with this. -/
public theorem acOnTick_left_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B B' : List UInt8} {σ τ v pm rax rdx : BitVec 64}
    (hI : InvNode sp.n B)
    (hout : (rax = 0#64 ∧ rdx = 0#64 ∧ B' = B ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
          AcOnTickLeft sp B B' σ τ pm ⟨v.toNat, hv⟩ rax rdx)) :
    InvNode sp.n B' ∧
    ((rax = 0#64 ∧ B' = B ∧
        (sp.n ≤ v.toNat ∨ ∃ hv : v.toNat < sp.n,
          acOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩
            (decide (pm ≠ 0#64)) τ.toNat σ.toNat = none)) ∨
     ∃ (hv : v.toNat < sp.n) (e : Option (AC.Vote sp.n)),
        acOnTickExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩
            (decide (pm ≠ 0#64)) τ.toNat σ.toNat =
          some (absNodeValue sp.n B', e) ∧
        ((rax = 1#64 ∧ e = none) ∨
         (rax = 2#64 ∧ e = some ⟨⟨v.toNat, hv⟩, σ.toNat, rdx.toNat⟩))) := by
  have hpass := slotPasses_iff hDl sp.k (absNodeValue sp.n B).m τ.toNat σ.toNat
  rcases hout with ⟨hax, -, rfl, hno⟩ | ⟨hp, hv, B₄, L, x, hd, hI₄, hB₄, hstep, hend⟩
  · -- The call is rejected by its checks.
    refine ⟨hI, .inl ⟨hax, rfl, ?_⟩⟩
    by_cases hv : v.toNat < sp.n
    · refine .inr ⟨hv, ?_⟩
      unfold acOnTickExecutable
      rw [ite_eq_right fun h => hno ⟨hpass.2 h, hv⟩]
    · exact .inl (Nat.le_of_not_lt hv)
  have hex := executable_of_step sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩
    (decide (pm ≠ 0#64)) τ.toNat σ.toNat (hpass.1 hp)
  generalize acOnTickStep sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
    τ.toNat σ.toNat = w at hstep hex
  rcases hend with ⟨hax, -, rfl, hfail⟩ | ⟨hx0, hfit, hst, hax, hdxv⟩
  · -- A vote or the locks do not fit.
    refine ⟨hI, .inl ⟨hax, rfl, .inr ⟨hv, ?_⟩⟩⟩
    rw [hex]
    refine ite_eq_right fun h => ?_
    rcases hstep with ⟨-, hpool⟩ | ⟨e, rfl, hxe⟩
    · exact absurd h.2 (Nat.not_le.2 hpool)
    · rcases hfail with hx | hlk
      · rcases hxe with ⟨h1, -⟩ | ⟨h2, -⟩
        · rw [hx] at h1; exact absurd h1 (by decide)
        · rw [hx] at h2; exact absurd h2 (by decide)
      · exact absurd h.1 (Nat.not_le.2 hlk)
  -- The call ran.
  rcases hstep with ⟨hx, -⟩ | ⟨e, rfl, hxe⟩
  · exact absurd hx hx0
  have hpool : (absNodeValue sp.n B₄).pool.length ≤ voteCapacity := by
    show (poolVotes sp.n B₄ 1 (currentSlot B₄)).length ≤ _
    unfold poolVotes
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_range]
    exact (hI₄.pools 1 (by decide)).1
  refine ⟨InvNode_locksStored hI₄ hfit hst, .inr ⟨hv, e, ?_, ?_⟩⟩
  · rw [hex]
    refine (ite_eq_left ⟨hfit, hpool⟩).trans ?_
    show some _ = some (absNodeValue sp.n B', e)
    rw [absNodeValue_locksStored hn hI₄ hfit hst]
  · rcases hxe with ⟨hx1, he1⟩ | ⟨hx2, he2⟩
    · exact .inl ⟨hax.trans hx1, he1⟩
    · refine .inr ⟨hax.trans hx2, he2.trans ?_⟩
      have hdx' : rdx = hd := hdxv.trans (ite_eq_left hx2)
      rw [hdx']

/-- **The procedure of `ac_on_tick` computes `acOnTickExecutable`.** Called on a concrete state `B`
that satisfies the representation invariant and has a block with the root of `F`, with the time `t`,
the slot `s`, the validator `v` and its vote permission `pm`, it returns, and either `rax` is 0, the
concrete state is as it was, and `v` is not below `n` or `acOnTickExecutable` rejects, or `v` is
below `n`, the abstract value of the concrete state is the one `acOnTickExecutable` returns, and
`rax` is 1 when it returns no vote and 2, with the root of the head in `rdx`, when it returns the
vote of `v` in the slot `s`. -/
public theorem acOnTick_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64)
    [WellFormedLayout
      (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize sp.optimistic)]
    (B : ConcreteState) (p t s v pm : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes) :
    (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
        sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
        sp.optimistic).toExecutable.labels "acOnTick") ra
      (fun d => SysV.Call 12144 (Eq (B.bytes.At p) ⋆ R) ra d ∧ AcOnTickArgs p t s v pm d ∧
        InvNode sp.n B.bytes)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 12144 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧
            (sp.n ≤ v.toNat ∨ ∃ hv : v.toNat < sp.n,
              acOnTickExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                (decide (pm ≠ 0#64)) t.toNat s.toNat = none)) ∨
         ∃ (hv : v.toNat < sp.n) (e : Option (AC.Vote sp.n)),
            acOnTickExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                (decide (pm ≠ 0#64)) t.toNat s.toNat =
              some (absNodeValue sp.n B'.bytes, e) ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧ e = none) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                e = some ⟨⟨v.toNat, hv⟩, s.toNat, d'.regs.rdx.toBitVec.toNat⟩)))) := by
  rintro d ⟨⟨-, hdf, hmem⟩, ⟨⟨hdi, hsi, hdx⟩, hcx, h8⟩, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  rw [lbl_acOnTick]
  have hlab := labels_defined sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
    sp.optimistic
  obtain ⟨bcf, hCf⟩ := has_confirmation sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot
    sp.committeeSize sp.optimistic
  refine acOnTick_exec sp hDl hΔl hn hk hcm hcc hg (has_code _ _ _ _ _ _ _)
    (has_vote _ _ _ _ _ _ _) hCf
    (pre := (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
      sp.optimistic).take 10)
    (rest := (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
      sp.optimistic).drop 37)
    rfl rfl hlab.1 hlab.2 d ra B.bytes p s t v pm R B.size hI hF hdi hsi hdx hcx h8 hmem
    fun d' B' hdf' hkeep hsp hB' hm' hout => ?_
  refine ⟨rfl, ⟨B', hB'⟩, ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ a : Reg64, a ∉ .rsp :: .rsi :: lockRegs → d'.regs.get64 a = d.regs.get64 a := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  obtain ⟨hI', hres⟩ := acOnTick_left_value sp hn hDl hI hout
  rcases hres with ⟨hax, rfl, hno⟩ | hres
  · exact ⟨hI', .inl ⟨hax, rfl, hno⟩⟩
  · exact ⟨hI', .inr hres⟩

/-- **The specification of the procedure of `ac_on_tick`**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ`, `c`, `committeeSize` and
genesis root fit in 64 bits, for every contents `B` of a concrete state that satisfy the
representation invariant, every store `st` and every AC state `A` that `B` is in the abstraction
relation with, and every quadwords `t`, `s`, `v` and `pm`, where `pm` is not 0 exactly when `A` may
vote in the slot `s`: entered at the label `acOnTick` under the System V AMD64 convention
(`SysV.Call`: the return address `ra` on top of the stack, and 12144 bytes of free stack below it)
with the pointer `p` to the concrete state, the time `t`, the slot `s`, the validator `v` and the
vote permission `pm` as arguments, in memory that holds the concrete state at `p`, every execution
in kraken's semantics reaches the return address `ra`, and at that point, for some contents `B'` of
the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers and the rest of the memory `R` are unchanged), and the memory holds
  `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `v` is a validator, `B'` is in the abstraction
  relation with the same store `st` and with the state `AC.acOnTick` returns for the validator,
  the frame of `st` and the time `t`, the record is as it was, and `rax` is 1 when `AC.acOnTick`
  emits no vote, and 2 when it emits one: the vote of the validator in the slot `s` for the root in
  `rdx`;
- it is rejected when `v` is not below `n`, the argument without an abstract value; and when `v` is
  a validator, it is rejected exactly when `t` is not a time of the slot `s`, `s` is before `m`,
  `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the state `AC.acOnTick` returns has
  more locks than the capacity of the locks or more votes of the slot `s` than the capacity of a
  pool.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state, the representation invariant, the abstraction relation, that the permission
passed is the vote permission of the slot, the bounds on the parameters, and kraken's assumption on
the placement of the program (`WellFormedLayout`). -/
public theorem acOnTick_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hg : sp.genesisRoot < 2 ^ 64)
    [WellFormedLayout
      (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize sp.optimistic)]
    (B : ConcreteState) (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n)
    (p t s v pm : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
        sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (acOnTickProg sp.Δ.toNat sp.k sp.c sp.n sp.genesisRoot sp.committeeSize
        sp.optimistic).toExecutable.labels "acOnTick") ra
      (fun d =>
        SysV.Call 12144 (Eq (B.bytes.At p) ⋆ R) ra d ∧ AcOnTickArgs p t s v pm d ∧
        InvNode sp.n B.bytes ∧ Abs B.bytes st ∧ AbsMeta (absNodeValue sp.n B.bytes) st ∧
        AbsAC (absNodeValue sp.n B.bytes) A ∧ A.mayVote s.toNat = decide (pm ≠ 0#64))
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 12144 (Eq (B'.bytes.At p) ⋆ R) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         ∃ hv : v.toNat < sp.n,
            Abs B'.bytes st ∧ AbsMeta (absNodeValue sp.n B'.bytes) st ∧
            (absNodeValue sp.n B'.bytes).record = (absNodeValue sp.n B.bytes).record ∧
            AbsAC (absNodeValue sp.n B'.bytes)
              (AC.acOnTick sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)).1 ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧
                (AC.acOnTick sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)).2.map
                  (fun e => e.msg) = []) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                (AC.acOnTick sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)).2.map
                  (fun e => e.msg) =
                  [⟨⟨v.toNat, hv⟩, s.toNat, d'.regs.rdx.toBitVec.toNat⟩]))) ∧
        (sp.n ≤ v.toNat → d'.regs.rax.toBitVec = 0#64) ∧
        ∀ hv : v.toNat < sp.n,
          (d'.regs.rax.toBitVec = 0#64 ↔
            (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
                (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
              s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
              (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2) ∨
              lockCapacity < (AC.acOnTick sp ⟨v.toNat, hv⟩ A (Store.toFrame st)
                (t.toNat : Int)).1.locks.ncard ∨
              voteCapacity < ((AC.acOnTick sp ⟨v.toNat, hv⟩ A (Store.toFrame st)
                (t.toNat : Int)).1.entries s.toNat).length))) := by
  rintro d ⟨hcall, hargs, hI, hS, hM, hA, hmv⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
    (hS.roots (rootF B.bytes)).1 (by rw [hS.finalized.1, hS.finalized.2]; rfl)
  refine eventually_weaken _ _ _ _ ?_
    (acOnTick_value sp hn hΔ hk hcm hcc hg B p t s v pm ra R hF d ⟨hcall, hargs, hI⟩)
  rintro d' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨hv, e, hval, hr⟩)⟩
  · -- Rejected.
    refine ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hax, fun hv' => ?_⟩
    rcases hv with hv | ⟨_, hv⟩
    · exact absurd hv' (Nat.not_lt.2 hv)
    · exact ⟨fun _ => (acOnTickExecutable_spec sp B st A ⟨v.toNat, hv'⟩ _ t.toNat s.toNat
        hI hS hM hA hk hmv).1.1 hv, fun _ => hax⟩
  -- The call ran.
  have hne : d'.data.regs.rax.toBitVec ≠ 0#64 := by
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact h10
    · exact h20
  refine ⟨hpc, B', hret, hI', .inr ⟨hv, ?_⟩, fun hge =>
    absurd hv (Nat.not_lt.2 hge), fun hv' => ⟨fun h => absurd h hne, fun h => ?_⟩⟩
  · obtain ⟨hσ, hrec, hmeta, -, hac, hmsg⟩ := (acOnTickExecutable_spec sp B st A ⟨v.toNat, hv⟩ _
      t.toNat s.toNat hI hS hM hA hk hmv).2 _ _ hval
    have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
    refine ⟨Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hS), ?_, hrec, hac, ?_⟩
    · show List.Forall₂ _ (absNodeValue sp.n B'.bytes).sigma.blocks
        (absNodeValue sp.n B'.bytes).metadata
      rw [hσ, hmeta]
      exact hM
    · rcases hr with ⟨hax, he⟩ | ⟨hax, he⟩
      · rw [he] at hmsg
        exact .inl ⟨hax, hmsg⟩
      · rw [he] at hmsg
        exact .inr ⟨hax, hmsg⟩
  · exact absurd (((acOnTickExecutable_spec sp B st A ⟨v.toNat, hv⟩ _ t.toNat s.toNat hI hS
      hM hA hk hmv).1.2 h).symm.trans hval) (Option.some_ne_none _).symm

end GoldilocksAsm
