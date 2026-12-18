module

public import GoldilocksAsm.AcOnMessage.Program
public import GoldilocksAsm.AcOnMessage.Executable
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import GoldilocksAsm.Common.Machine.StackFrame
import GoldilocksAsm.AcOnMessage.ExecutableSpec
import GoldilocksAsm.AcOnMessage.Correctness.Symbolic
import GoldilocksAsm.AcRestart.ExecutableSpec
import GoldilocksAsm.Common.Machine.KernelDecide
import Kraken.X64.Sep

/-! # `ac_on_message`: the specification of the procedure

`acOnMessage_spec` states what the program `acOnMessageProg Δ k c n committee on`
(`AcOnMessage/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of `AC.acOnMessage` of the abstract specification and the
abstraction relation.

The execution in kraken's semantics is `acOnMessage_exec` (`AcOnMessage/Correctness/Symbolic.lean`),
which puts together those of the subroutines (`Common/Ac/Subroutines/`) and reads what they leave as
`acOnMessageStep`. `acOnMessage_value` reads it as `acOnMessageExecutable`, and
`acOnMessageExecutable_spec` (`AcOnMessage/ExecutableSpec.lean`) turns the value into what the
abstract specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The arguments of the procedure of `ac_on_message` that the System V AMD64 convention passes in
registers: the pointer `p` to the concrete state, the time `t`, its slot `s`, the validator `v`, its
vote permission `pm` of the slot, and the `val` `y` of the vote of the message. The slot and the
head of the vote are on the stack (`StackArg`). -/
@[expose] public def AcOnMessageArgs (p t s v pm y : BitVec 64) (d : MachineData) : Prop :=
  TimeArgs p t s d ∧ d.regs.rcx.toBitVec = v ∧ d.regs.r8.toBitVec = pm ∧ d.regs.r9.toBitVec = y

/-- The label `acOnMessage` is the address of the first directive of the program. -/
private theorem lbl_acOnMessage (Δ k c n cm : Nat) (on : Bool)
    [WellFormedLayout (acOnMessageProg Δ k c n cm on)] :
    @Labels.label! (acOnMessageProg Δ k c n cm on).toExecutable.labels "acOnMessage" =
      (acOnMessageProg Δ k c n cm on).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

private theorem has_code (Δ k c n cm : Nat) (on : Bool) :
    HasAt (acOnMessageProg Δ k c n cm on) (acOnMessageCode Δ k n) 0 := by
  have h : HasAt (acOnMessageProg Δ k c n cm on) ([] ++ (acOnMessageCode Δ k n ++
      voteSubroutines Δ k c n cm on)) 0 := HasAt.refl _
  exact h.part rfl

private theorem has_vote (Δ k c n cm : Nat) (on : Bool) :
    VoteParts (acOnMessageProg Δ k c n cm on) Δ k c n cm on := by
  have h : HasAt (acOnMessageProg Δ k c n cm on) (acOnMessageCode Δ k n ++
      (voteSubroutines Δ k c n cm on ++ [])) 0 := by
    rw [List.append_nil]; exact HasAt.refl _
  exact (h.part (by cases on <;> kernel_decide)).voteParts

/-- The program from the checks on defines the labels it uses. -/
private theorem labels_defined (Δ k c n cm : Nat) (on : Bool) :
    (".LacOnMessage" ++ "Refuse") ∈ Kraken.Program.labels
      (slotCheck Δ k (".LacOnMessage" ++ "Refuse") ++ (acOnMessageProg Δ k c n cm on).drop 37 :
        Program) ∧
    (slotCheck Δ k (".LacOnMessage" ++ "Refuse") ++ (acOnMessageProg Δ k c n cm on).drop 37 :
        Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k (".LacOnMessage" ++ "Refuse") ++
        (acOnMessageProg Δ k c n cm on).drop 37 : Program) := by
  cases on <;> exact ⟨by kernel_decide, by kernel_decide⟩

/-- `acOnMessageExecutable` when the time and the slot pass the checks: the test of the capacities
on the value of `acOnMessageStep`. -/
private theorem executable_of_step (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n)
    (mv : Bool) (t s : Nat) (x : AC.Vote sp.n)
    (h : 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) ∧ v.m ≤ s ∧
      t < timeLimit ∧ 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int)) :
    acOnMessageExecutable sp v self mv t s x =
      if (acOnMessageStep sp v self mv t s x).1.locks.dedup.length ≤ lockCapacity ∧
          (acOnMessageStep sp v self mv t s x).1.pool.length ≤ voteCapacity ∧
          (s = 0 ∨ (acOnMessageStep sp v self mv t s x).1.poolBefore.length ≤ voteCapacity) then
        some ({ (acOnMessageStep sp v self mv t s x).1 with
          locks := (acOnMessageStep sp v self mv t s x).1.locks.dedup },
          (acOnMessageStep sp v self mv t s x).2)
      else none := by
  unfold acOnMessageExecutable
  rw [ite_eq_left h]

/-- The pools of the value after the call hold at least the votes of the value after the
admission. -/
private theorem step_pools (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n)
    (mv : Bool) (t s : Nat) (x : AC.Vote sp.n) :
    (admitValue (advanceSlot v s) x t).pool.length ≤
        (acOnMessageStep sp v self mv t s x).1.pool.length ∧
      (acOnMessageStep sp v self mv t s x).1.poolBefore =
        (admitValue (advanceSlot v s) x t).poolBefore := by
  constructor
  · have h := tryVote_pool_le sp (optimisticValue sp (admitValue (advanceSlot v s) x t) t s) self
      mv t s
    rw [optimistic_pool] at h
    exact h
  · exact (tryVote_same sp _ self mv t s).2.2.2.2.trans
      (optimistic_same sp (admitValue (advanceSlot v s) x t) t s).2.2.2.2

/-- The votes of a pool of a concrete state that satisfies the representation invariant are at
most the capacity of a pool. -/
private theorem length_pool_le {n : Nat} {B : List UInt8} (hI : InvNode n B) (k : Nat)
    (hk : k < 2) (s : Nat) : (poolVotes n B k s).length ≤ voteCapacity := by
  unfold poolVotes
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  rw [List.length_range]
  exact (hI.pools k hk).1

/-- **The procedure of `ac_on_message` computes `acOnMessageExecutable`.** Called on a concrete
state `B` that satisfies the representation invariant and has a block with the root of `F`, with the
time `t`, the slot `s`, the validator `v`, its vote permission `pm`, and the vote of the message
(the `val` `y`, and on the stack the slot `ψ` and the head `η`), it returns, and either `rax` is 0,
the concrete state is as it was, and `v` or `y` is not below `n` or `acOnMessageExecutable` rejects,
or both are below `n`, the abstract value of the concrete state is the one `acOnMessageExecutable`
returns, and `rax` is 1 when it returns no vote and 2, with the root of the head in `rdx`, when it
returns the vote of `v` in the slot `s`. -/
public theorem acOnMessage_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64)
    [WellFormedLayout
      (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic)]
    (B : ConcreteState) (p t s v pm y ψ η : BitVec 64) (ra : Int64) (R : Mem 64 → Prop)
    (hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes) :
    (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize
        sp.optimistic).toExecutable.labels "acOnMessage") ra
      (fun d => SysV.Call 12144 (Eq (B.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
          (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d ∧
        AcOnMessageArgs p t s v pm y d ∧ InvNode sp.n B.bytes)
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 12144 (Eq (B'.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
          (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧
            (sp.n ≤ v.toNat ∨ sp.n ≤ y.toNat ∨
              ∃ (hv : v.toNat < sp.n) (hy : y.toNat < sp.n),
                acOnMessageExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                  (decide (pm ≠ 0#64)) t.toNat s.toNat ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ =
                    none)) ∨
         ∃ (hv : v.toNat < sp.n) (hy : y.toNat < sp.n) (e : Option (AC.Vote sp.n)),
            acOnMessageExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                (decide (pm ≠ 0#64)) t.toNat s.toNat ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ =
              some (absNodeValue sp.n B'.bytes, e) ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧ e = none) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                e = some ⟨⟨v.toNat, hv⟩, s.toNat, d'.regs.rdx.toBitVec.toNat⟩)))) := by
  rintro d ⟨⟨-, hdf, hmem⟩, ⟨⟨hdi, hsi, hdx⟩, hcx, h8, h9⟩, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  have hpass := slotPasses_iff hDl sp.k (absNodeValue sp.n B.bytes).m t.toNat s.toNat
  rw [lbl_acOnMessage]
  have hlab := labels_defined sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic
  refine acOnMessage_exec sp hDl hΔl hn hk hcm hcc (has_code _ _ _ _ _ _) (has_vote _ _ _ _ _ _)
    (pre := (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic).take 10)
    (rest := (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic).drop 37)
    rfl rfl hlab.1 hlab.2 d ra B.bytes p s t v pm y ψ η R B.size hI hF hdi hsi hdx hcx h8 h9 hmem
    fun d' B' hdf' hkeep hsp hB' hm' hout => ?_
  refine ⟨rfl, ⟨B', hB'⟩, ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ a : Reg64, a ∉ .rsp :: .rsi :: lockRegs → d'.regs.get64 a = d.regs.get64 a := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  rcases hout with ⟨hax, -, rfl, hno⟩ | ⟨hp, hv, hy, hleft⟩
  · -- The call is rejected by its checks.
    refine ⟨hI, .inl ⟨hax, rfl, ?_⟩⟩
    by_cases hv : v.toNat < sp.n
    · by_cases hy : y.toNat < sp.n
      · refine .inr (.inr ⟨hv, hy, ?_⟩)
        unfold acOnMessageExecutable
        rw [ite_eq_right fun h => hno ⟨hpass.2 h, hv, hy⟩]
      · exact .inr (.inl (Nat.le_of_not_lt hy))
    · exact .inl (Nat.le_of_not_lt hv)
  have hex := executable_of_step sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
    (decide (pm ≠ 0#64)) t.toNat s.toNat ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ (hpass.1 hp)
  obtain ⟨hpl, hpb⟩ := step_pools sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
    (decide (pm ≠ 0#64)) t.toNat s.toNat ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩
  rcases hleft with ⟨hax, -, rfl, hfull⟩ | ⟨B₄, L, x, hd, hI₄, hB₄, hstep, hend⟩
  · -- The vote should enter a full pool.
    refine ⟨hI, .inl ⟨hax, rfl, .inr (.inr ⟨hv, hy, ?_⟩)⟩⟩
    rw [hex]
    refine ite_eq_right fun h => ?_
    rcases hfull with hf | ⟨h0, hf⟩
    · exact absurd (Nat.le_trans hpl h.2.1) (Nat.not_le.2 hf)
    · rcases h.2.2 with hs0 | hle
      · omega
      · rw [hpb] at hle
        exact absurd hle (Nat.not_le.2 hf)
  clear hpl hpb
  generalize acOnMessageStep sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
    t.toNat s.toNat ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ = w at hstep hex
  rcases hend with ⟨hax, -, rfl, hfail⟩ | ⟨hx0, hfit, hst, hax, hdxv⟩
  · -- A vote or the locks do not fit.
    refine ⟨hI, .inl ⟨hax, rfl, .inr (.inr ⟨hv, hy, ?_⟩)⟩⟩
    rw [hex]
    refine ite_eq_right fun h => ?_
    rcases hstep with ⟨-, hpool⟩ | ⟨e, rfl, hxe⟩
    · exact absurd h.2.1 (Nat.not_le.2 hpool)
    · rcases hfail with hx | hlk
      · rcases hxe with ⟨h1, -⟩ | ⟨h2, -⟩
        · rw [hx] at h1; exact absurd h1 (by decide)
        · rw [hx] at h2; exact absurd h2 (by decide)
      · exact absurd h.1 (Nat.not_le.2 hlk)
  -- The call ran.
  rcases hstep with ⟨hx, -⟩ | ⟨e, rfl, hxe⟩
  · exact absurd hx hx0
  have hpool : (absNodeValue sp.n B₄).pool.length ≤ voteCapacity :=
    length_pool_le hI₄ 1 (by decide) _
  have hbefore : (absNodeValue sp.n B₄).poolBefore.length ≤ voteCapacity :=
    length_pool_le hI₄ 0 (by decide) _
  refine ⟨InvNode_locksStored hI₄ hfit hst, .inr ⟨hv, hy, e, ?_, ?_⟩⟩
  · rw [hex]
    refine (ite_eq_left ⟨hfit, hpool, .inr hbefore⟩).trans ?_
    show some _ = some (absNodeValue sp.n B', e)
    rw [absNodeValue_locksStored hn hI₄ hfit hst]
  · rcases hxe with ⟨hx1, he1⟩ | ⟨hx2, he2⟩
    · exact .inl ⟨hax.trans hx1, he1⟩
    · refine .inr ⟨hax.trans hx2, he2.trans ?_⟩
      have hdx' : d'.regs.rdx.toBitVec = hd := hdxv.trans (ite_eq_left hx2)
      rw [hdx']

/-- **The specification of the procedure of `ac_on_message`**, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ`, `c` and `committeeSize` fit
in 64 bits, for every contents `B` of a concrete state that satisfy the representation invariant,
every store `st` and every AC state `A` that `B` is in the abstraction relation with, and every
quadwords `t`, `s`, `v`, `pm`, `y`, `ψ` and `η`, where `pm` is not 0 exactly when `A` may vote in
the slot `s`: entered at the label `acOnMessage` under the System V AMD64 convention (`SysV.Call`:
the return address `ra` on top of the stack, and 12144 bytes of free stack below it) with the
pointer `p` to the concrete state, the time `t`, the slot `s`, the validator `v`, the vote
permission `pm` and the `val` `y` of the vote of the message as arguments in registers, and the slot
`ψ` and the head `η` of the vote in the two stack slots above the return address, in memory that
holds the concrete state at `p`, every execution in kraken's semantics reaches the return address
`ra`, and at that point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the two stack slots and the rest of the memory `R` are unchanged), and
  the memory holds `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `v` is a validator, the vote has an abstract value
  (`y` is a validator; the vote is that of `y` in the slot `ψ` for the head `η`), `B'` is in the
  abstraction relation with the same store `st` and with the state `AC.acOnMessage` returns for the
  validator, the frame of `st`, the time `t` and the vote, the record is as it was, and `rax` is 1
  when `AC.acOnMessage` emits no vote, and 2 when it emits one: the vote of the validator in the
  slot `s` for the root in `rdx`;
- it is rejected when `v` or `y` is not below `n`, an argument without an abstract value; and when
  both are validators, it is rejected exactly when `t` is not a time of the slot `s`, `s` is before
  `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, or the state `AC.acOnMessage`
  returns has more locks than the capacity of the locks, more votes of the slot `s` than the
  capacity of a pool or, in a slot after 0, more votes of the slot `s − 1` than the capacity of a
  pool.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state and of the two stack slots of the arguments, the representation invariant, the
abstraction relation, that the permission passed is the vote permission of the slot, the bounds on
the parameters, and kraken's assumption on the placement of the program (`WellFormedLayout`). -/
public theorem acOnMessage_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64)
    [WellFormedLayout
      (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic)]
    (B : ConcreteState) (st : Store sp.toParams (AC.Payload sp.n)) (A : AC.ACState sp.n)
    (p t s v pm y ψ η : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (acOnMessageProg sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize
        sp.optimistic).toExecutable.labels "acOnMessage") ra
      (fun d =>
        SysV.Call 12144 (Eq (B.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
          (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d ∧
        AcOnMessageArgs p t s v pm y d ∧
        InvNode sp.n B.bytes ∧ Abs B.bytes st ∧ AbsMeta (absNodeValue sp.n B.bytes) st ∧
        AbsAC (absNodeValue sp.n B.bytes) A ∧ A.mayVote s.toNat = decide (pm ≠ 0#64))
      (fun d d' => ∃ B' : ConcreteState,
        SysV.Ret 12144 (Eq (B'.bytes.At p) ⋆ (StackArg ψ d.regs.rsp.toBitVec ⋆
          (StackArg η (d.regs.rsp.toBitVec + 8#64) ⋆ R))) ra d d' ∧ InvNode sp.n B'.bytes ∧
        ((d'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         ∃ (hv : v.toNat < sp.n) (hy : y.toNat < sp.n),
            Abs B'.bytes st ∧ AbsMeta (absNodeValue sp.n B'.bytes) st ∧
            (absNodeValue sp.n B'.bytes).record = (absNodeValue sp.n B.bytes).record ∧
            AbsAC (absNodeValue sp.n B'.bytes)
              (AC.acOnMessage sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)
                ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1 ∧
            ((d'.regs.rax.toBitVec = 1#64 ∧
                (AC.acOnMessage sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)
                  ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).2.map (fun e => e.msg) = []) ∨
             (d'.regs.rax.toBitVec = 2#64 ∧
                (AC.acOnMessage sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)
                  ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).2.map (fun e => e.msg) =
                  [⟨⟨v.toNat, hv⟩, s.toNat, d'.regs.rdx.toBitVec.toNat⟩]))) ∧
        (sp.n ≤ v.toNat ∨ sp.n ≤ y.toNat → d'.regs.rax.toBitVec = 0#64) ∧
        ∀ (hv : v.toNat < sp.n) (hy : y.toNat < sp.n),
          (d'.regs.rax.toBitVec = 0#64 ↔
            (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
                (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
              s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
              (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2) ∨
              lockCapacity < (AC.acOnMessage sp ⟨v.toNat, hv⟩ A (Store.toFrame st) (t.toNat : Int)
                ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1.locks.ncard ∨
              voteCapacity < ((AC.acOnMessage sp ⟨v.toNat, hv⟩ A (Store.toFrame st)
                (t.toNat : Int) ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1.entries s.toNat).length ∨
              0 < s.toNat ∧ voteCapacity < ((AC.acOnMessage sp ⟨v.toNat, hv⟩ A (Store.toFrame st)
                (t.toNat : Int) ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩).1.entries
                  (s.toNat - 1)).length))) := by
  rintro d ⟨hcall, hargs, hI, hS, hM, hA, hmv⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
    (hS.roots (rootF B.bytes)).1 (by rw [hS.finalized.1, hS.finalized.2]; rfl)
  refine eventually_weaken _ _ _ _ ?_
    (acOnMessage_value sp hn hΔ hk hcm hcc B p t s v pm y ψ η ra R hF d ⟨hcall, hargs, hI⟩)
  rintro d' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨hv, hy, e, hval, hr⟩)⟩
  · -- Rejected.
    refine ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hax, fun hv' hy' => ?_⟩
    rcases hv with hv | hv | ⟨_, _, hv⟩
    · exact absurd hv' (Nat.not_lt.2 hv)
    · exact absurd hy' (Nat.not_lt.2 hv)
    · exact ⟨fun _ => (acOnMessageExecutable_spec sp B st A ⟨v.toNat, hv'⟩ _
        ⟨⟨y.toNat, hy'⟩, ψ.toNat, η.toNat⟩ t.toNat s.toNat hI hS hM hA hmv).1.1 hv, fun _ => hax⟩
  -- The call ran.
  have hne : d'.data.regs.rax.toBitVec ≠ 0#64 := by
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact h10
    · exact h20
  refine ⟨hpc, B', hret, hI', .inr ⟨hv, hy, ?_⟩, fun hge => ?_,
    fun hv' hy' => ⟨fun h => absurd h hne, fun h => ?_⟩⟩
  · obtain ⟨hσ, hrec, hmeta, -, hac, hmsg⟩ := (acOnMessageExecutable_spec sp B st A ⟨v.toNat, hv⟩ _
      ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ t.toNat s.toNat hI hS hM hA hmv).2 _ _ hval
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
  · rcases hge with hge | hge
    · exact absurd hv (Nat.not_lt.2 hge)
    · exact absurd hy (Nat.not_lt.2 hge)
  · exact absurd (((acOnMessageExecutable_spec sp B st A ⟨v.toNat, hv⟩ _
      ⟨⟨y.toNat, hy⟩, ψ.toNat, η.toNat⟩ t.toNat s.toNat hI hS hM hA hmv).1.2 h).symm.trans hval)
      (Option.some_ne_none _).symm

end GoldilocksAsm
