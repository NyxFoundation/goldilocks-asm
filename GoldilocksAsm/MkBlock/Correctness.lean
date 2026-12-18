module

public import GoldilocksAsm.MkBlock.Program
public import GoldilocksAsm.MkBlock.Executable
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.Common.Machine.StackFrame
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import GoldilocksAsm.MkBlock.Correctness.Symbolic
import GoldilocksAsm.MkBlock.ExecutableSpec
import Kraken.X64.Sep

/-! # The block of a proposal: the specification of the procedure

`mkBlock_spec` states what the program `mkBlockProg Δ k n` (`MkBlock/Program.lean`) does, as a
kraken procedure specification (`Kraken.Executable.ProcSpec`), in terms of `Node.mkBlock` of the
abstract specification and the abstraction relation.

The execution in kraken's semantics is `mkBlock_exec` (`MkBlock/Correctness/Symbolic.lean`).
`mkBlock_left_value` reads what it leaves as `mkBlockExecutable`, with the attestations and the
block read by `MkBlock/Correctness/Model.lean`, `mkBlock_value` is the two together, and
`mkBlockExecutable_spec` (`MkBlock/ExecutableSpec.lean`) turns the value into what the abstract
specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The arguments of the procedure of the block of a proposal that the System V AMD64 convention
passes in registers: the pointer `p` to the concrete state, the time `t`, its slot `s`, the proposer
`v`, the root `h` of the parent, and the digest `d`. The seventh, the pointer to the block to write,
is on the stack (`StackArg`). -/
@[expose] public def MkBlockArgs (p t s v h d : BitVec 64) (m : MachineData) : Prop :=
  TimeArgs p t s m ∧ m.regs.rcx.toBitVec = v ∧ m.regs.r8.toBitVec = h ∧ m.regs.r9.toBitVec = d

/-- The label `mkBlock` is the address of the first directive of the program. -/
private theorem lbl_mkBlock (Δ k n : Nat) [WellFormedLayout (mkBlockProg Δ k n)] :
    @Labels.label! (mkBlockProg Δ k n).toExecutable.labels "mkBlock" =
      (mkBlockProg Δ k n).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

private theorem has_code (Δ k n : Nat) : HasAt (mkBlockProg Δ k n) (mkBlockCode Δ k n) 0 := by
  have h : HasAt (mkBlockProg Δ k n) ([] ++ (mkBlockCode Δ k n ++
      (attCarried ++ (acSubroutines ++ quadwordCopy)))) 0 := by
    rw [List.nil_append, ← List.append_assoc, ← List.append_assoc]; exact HasAt.refl _
  exact h.part rfl

private theorem has_carried (Δ k n : Nat) : ∃ b, HasAt (mkBlockProg Δ k n) attCarried b := by
  have h : HasAt (mkBlockProg Δ k n) (mkBlockCode Δ k n ++
      (attCarried ++ (acSubroutines ++ quadwordCopy))) 0 := by
    rw [← List.append_assoc, ← List.append_assoc]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

private theorem has_parts (Δ k n : Nat) : AcParts (mkBlockProg Δ k n) := by
  have h : HasAt (mkBlockProg Δ k n) ((mkBlockCode Δ k n ++ attCarried) ++
      (acSubroutines ++ quadwordCopy)) 0 := by
    rw [← List.append_assoc]; exact HasAt.refl _
  exact (h.part rfl).acParts

private theorem has_copy (Δ k n : Nat) : ∃ b, HasAt (mkBlockProg Δ k n) quadwordCopy b := by
  have h : HasAt (mkBlockProg Δ k n) (((mkBlockCode Δ k n ++ attCarried) ++ acSubroutines) ++
      (quadwordCopy ++ [])) 0 := by
    rw [List.append_nil]; exact HasAt.refl _
  exact ⟨_, h.part rfl⟩

set_option maxHeartbeats 4000000 in
/-- The program from the checks on defines the labels it uses. -/
private theorem labels_defined (Δ k n : Nat) :
    ".LmkBlockRefuse" ∈ Kraken.Program.labels (slotCheck Δ k ".LmkBlockRefuse" ++
      (mkBlockProg Δ k n).drop 37 : Program) ∧
    (slotCheck Δ k ".LmkBlockRefuse" ++ (mkBlockProg Δ k n).drop 37 : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k ".LmkBlockRefuse" ++
        (mkBlockProg Δ k n).drop 37 : Program) :=
  ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩

/-- **What a call of the procedure of the block of a proposal leaves, read as
`mkBlockExecutable`.** For a concrete state `B` that satisfies the representation invariant, the
concrete state `B'`, the block `W'` and the quadword `rax` that `mkBlock_exec` says the procedure
leaves (`MkBlockOutcome`), for the time `τ`, the slot `σ`, the proposer `v`, the root `h` of the
parent, the digest `d` and the block `W`: `B'` satisfies the representation invariant, and either
`rax` is 0, `B'` is `B`, `W'` is `W`, and `v` is not below `n` or `mkBlockExecutable` rejects; or
`rax` is 1, the abstract value of `B'` is the one `mkBlockExecutable` returns, and the abstract
value of `W'`, which carries at most as many attestations as a block argument has room for, is the
block it returns. The node handler of a tick, which calls the procedure, reads what it leaves with
this. -/
public theorem mkBlock_left_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B B' W W' : List UInt8} {σ τ v h d rax : BitVec 64}
    (hI : InvNode sp.n B) (hout : MkBlockOutcome Δ sp.k sp.n B B' W W' τ σ v h d rax) :
    InvNode sp.n B' ∧
    ((rax = 0#64 ∧ B' = B ∧ W' = W ∧ ∀ hv : v.toNat < sp.n,
        mkBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ τ.toNat σ.toNat h.toNat
          d.toNat = none) ∨
     (rax = 1#64 ∧ ∃ (hv : v.toNat < sp.n) (a : BlockArg sp.n),
        mkBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ τ.toNat σ.toNat h.toNat
          d.toNat = some (absNodeValue sp.n B', a) ∧
        absArg sp.n W' = some a ∧ argCount W' ≤ blockAttCapacity)) := by
  have hpass := slotPasses_iff hDl sp.k (absNodeValue sp.n B).m τ.toNat σ.toNat
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  rcases hout with ⟨hax, eB, eW, hwhy⟩ | ⟨hax, hp, hv, he, hmv, x, hx, hl, hbo⟩
  · rw [eB, eW]
    refine ⟨hI, .inl ⟨hax, rfl, rfl, fun hv => ?_⟩⟩
    unfold mkBlockExecutable
    by_cases hp : SlotPasses Δ sp.k (absNodeValue sp.n B).m τ.toNat σ.toNat
    · rw [ite_eq_left (hpass.1 hp)]
      rcases hwhy with h1 | h1 | h1 | ⟨he, x, hx, h1⟩
      · exact absurd hp h1
      · exact absurd hv (Nat.not_lt.2 h1)
      · rw [proposal_none h1 hc]; rfl
      · obtain ⟨l, h2, h3, -⟩ := hx.value hI he
        rw [h2]
        exact ite_eq_right (by rw [h3]; exact Nat.not_le.2 h1)
    · rw [ite_eq_right fun h => hp (hpass.2 h)]
  · have hval := hmv.value hn hI hp.2.2.1
    obtain ⟨l, h2, h3, h4⟩ := hx.value hI he
    refine ⟨hval.2, .inr ⟨hax, hv, _, ?_, hbo.value hv hl h4, ?_⟩⟩
    rotate_left
    · exact Nat.le_trans (Nat.le_of_eq hbo.count) hl
    unfold mkBlockExecutable
    rw [ite_eq_left (hpass.1 hp), h2, hval.1]
    exact ite_eq_left (by rw [h3]; exact hl)

/-- **The procedure of the block of a proposal computes `mkBlockExecutable`.** Called on a concrete
state `B` that satisfies the representation invariant, with the time `t`, the slot `s`, the proposer
`v`, the root `h` of the parent and the digest `d`, it returns, and either `rax` is 0, the concrete
state and the block are as they were, and `v` is not below `n` or `mkBlockExecutable` rejects; or
`rax` is 1, the abstract value of the concrete state is the one `mkBlockExecutable` returns, and the
abstract value of the block written, which carries at most as many attestations as a block argument
has room for, is the block it returns. -/
public theorem mkBlock_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit)
    [WellFormedLayout (mkBlockProg sp.Δ.toNat sp.k sp.n)]
    (B : ConcreteState) (W : List UInt8) (p q t s v h d : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop) :
    (mkBlockProg sp.Δ.toNat sp.k sp.n).toExecutable.ProcSpec
      (@Labels.label! (mkBlockProg sp.Δ.toNat sp.k sp.n).toExecutable.labels "mkBlock") ra
      (fun m => SysV.Call 232
          (StackArg q m.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R))) ra m ∧
        MkBlockArgs p t s v h d m ∧ W.length = argBytes ∧ InvNode sp.n B.bytes)
      (fun m m' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = argBytes ∧
        SysV.Ret 232
          (StackArg q m.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R))) ra m m' ∧
        InvNode sp.n B'.bytes ∧
        ((m'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ W' = W ∧ ∀ hv : v.toNat < sp.n,
            mkBlockExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩ t.toNat s.toNat h.toNat
              d.toNat = none) ∨
         (m'.regs.rax.toBitVec = 1#64 ∧ ∃ (hv : v.toNat < sp.n) (a : BlockArg sp.n),
            mkBlockExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩ t.toNat s.toNat h.toNat
              d.toNat = some (absNodeValue sp.n B'.bytes, a) ∧
            absArg sp.n W' = some a ∧ argCount W' ≤ blockAttCapacity))) := by
  rintro m ⟨⟨-, hdf, hmem⟩, ⟨⟨hdi, hsi, hdx⟩, hcx, h8, h9⟩, hW, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  rw [lbl_mkBlock]
  have hlab := labels_defined sp.Δ.toNat sp.k sp.n
  refine mkBlock_exec hΔl hk (Nat.lt_of_le_of_lt hn (by decide)) (has_code _ _ _) (has_parts _ _ _)
    (has_carried _ _ _) (has_copy _ _ _)
    (pre := (mkBlockProg sp.Δ.toNat sp.k sp.n).take 10)
    (rest := (mkBlockProg sp.Δ.toNat sp.k sp.n).drop 37) rfl rfl hlab.1 hlab.2 m ra B.bytes W p q R
    B.size hW hI hdi hmem fun m' B' W' hdf' hkeep hsp hB' hW' hm' hout => ?_
  rw [hsi, hdx, hcx, h8, h9] at hout
  refine ⟨rfl, ⟨B', hB'⟩, W', hW', ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ a : Reg64, a ∉ .rsp :: .rsi :: lockRegs → m'.regs.get64 a = m.regs.get64 a := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  obtain ⟨hI', hres⟩ := mkBlock_left_value sp hn hDl hI hout
  rcases hres with ⟨hax, rfl, rfl, hno⟩ | hres
  · exact ⟨hI', .inl ⟨hax, rfl, rfl, hno⟩⟩
  · exact ⟨hI', .inr hres⟩

/-- **The specification of the procedure of the block of a proposal**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ` fits in 64 bits, for every
contents `B` of a concrete state that satisfy the representation invariant, every store `st` that
`B` is in the abstraction relation with, every contents `W` of the memory for the block, and every
five quadwords `t`, `s`, `v`, `h` and `d`: entered at the label `mkBlock` under the System V AMD64
convention (`SysV.Call`: the return address `ra` on top of the stack, and 232 bytes of free stack
below it) with the pointer `p` to the concrete state, the time `t`, the slot `s`, the proposer `v`,
the root `h` of the parent, the digest `d` and, on the stack, the pointer `q` to the memory for the
block as arguments, in memory that holds the concrete state at `p` and `W` at `q`, every execution
in kraken's semantics reaches the return address `ra`, and at that point, for some contents `B'` of
the concrete state and `W'` of the memory for the block:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the argument on the stack and the rest of the memory `R` are
  unchanged), and the memory holds `B'` at `p` and `W'` at `q`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected), `B' = B` and `W' = W`, or `rax` is 1, `B'` is in the abstraction
  relation with the same store `st` and with every AC state `B` is in it with, the record is as it
  was, and `W'` has the layout of a block argument, with at most `blockAttCapacity` attestations,
  and its abstract value has the `root`, `parent`, `slot`, `proposer` and attestations of the block
  `Node.mkBlock` returns, for the block `H` the store has at the root `h`, every input `x`, every AC
  payload `pl` and every digest function `dg` whose value for the content of that block is `d`;
- it is rejected exactly when `v` is not below `n`, `t` is not a time of the slot `s`, `s` is before
  `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, the concrete state has no block
  with the root `h`, or the attestations of the proposal are more than one block can carry.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state and of the memory for the block, the representation invariant, the abstraction
relation, the bounds on the parameters, that the digest the caller passed is the value of the digest
function, and kraken's assumption on the placement of the program (`WellFormedLayout`). -/
public theorem mkBlock_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit)
    [WellFormedLayout (mkBlockProg sp.Δ.toNat sp.k sp.n)]
    (B : ConcreteState) (W : List UInt8) (st : Store sp.toParams (AC.Payload sp.n))
    (p q t s v h d : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (mkBlockProg sp.Δ.toNat sp.k sp.n).toExecutable.ProcSpec
      (@Labels.label! (mkBlockProg sp.Δ.toNat sp.k sp.n).toExecutable.labels "mkBlock") ra
      (fun m =>
        SysV.Call 232
          (StackArg q m.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ (Eq (W.At q) ⋆ R))) ra m ∧
        MkBlockArgs p t s v h d m ∧ W.length = argBytes ∧ InvNode sp.n B.bytes ∧
        Abs B.bytes st ∧ AbsMeta (absNodeValue sp.n B.bytes) st)
      (fun m m' => ∃ (B' : ConcreteState) (W' : List UInt8), W'.length = argBytes ∧
        SysV.Ret 232
          (StackArg q m.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ (Eq (W'.At q) ⋆ R))) ra m m' ∧
        InvNode sp.n B'.bytes ∧
        ((m'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧ W' = W) ∨
         (m'.regs.rax.toBitVec = 1#64 ∧ Abs B'.bytes st ∧
            AbsMeta (absNodeValue sp.n B'.bytes) st ∧
            (absNodeValue sp.n B'.bytes).record = (absNodeValue sp.n B.bytes).record ∧
            (∀ A : AC.ACState sp.n, AbsAC (absNodeValue sp.n B.bytes) A →
              AbsAC (absNodeValue sp.n B'.bytes) A) ∧
            ∃ (hv : v.toNat < sp.n) (a : BlockArg sp.n), absArg sp.n W' = some a ∧
              argCount W' ≤ blockAttCapacity ∧ ∃ H, st.blocks h.toNat = some H ∧
                ∀ (x : Nat) (pl : AC.Payload sp.n)
                  (dg : Digest (List (FG.Att sp.n)) (AC.Payload sp.n)),
                  d.toNat = dg (some h.toNat) s.toNat x (st.proposalAttestations H) pl →
                  a.Of (Node.mkBlock (A := AC.goldilocksAC sp (List (FG.Att sp.n))) dg
                    ⟨v.toNat, hv⟩ st (t.toNat : Int) x H pl))) ∧
        (m'.regs.rax.toBitVec = 0#64 ↔
          (sp.n ≤ v.toNat ∨
            ¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
              (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
            s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
            (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2) ∨
            (∀ e ∈ (absNodeValue sp.n B.bytes).sigma.blocks, e.1 ≠ h.toNat) ∨
            ∃ l, proposalAttsValue (absNodeValue sp.n B.bytes) h.toNat = some l ∧
              blockAttCapacity < l.length))) := by
  rintro m ⟨hcall, hargs, hW, hI, hS, hM⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have spec := fun hv : v.toNat < sp.n =>
    mkBlockExecutable_spec sp B st ⟨v.toNat, hv⟩ t.toNat s.toNat h.toNat d.toNat hI.sigma hS hM
  refine eventually_weaken _ _ _ _ ?_
    (mkBlock_value sp hn hΔ hk B W p q t s v h d ra R m ⟨hcall, hargs, hW, hI⟩)
  rintro m' ⟨hpc, B', W', hW', hret, hI', (⟨hax, hB, hWW, hno⟩ | ⟨hax, hv, a, hval, ha, hcnt⟩)⟩
  · refine ⟨hpc, B', W', hW', hret, hI', .inl ⟨hax, hB, hWW⟩, fun _ => ?_, fun _ => hax⟩
    by_cases hv : v.toNat < sp.n
    · exact .inr ((spec hv).1.1 (hno hv))
    · exact .inl (Nat.not_lt.1 hv)
  obtain ⟨hrej, hacc⟩ := spec hv
  obtain ⟨hσ, hrec, hmeta, hac, hblk⟩ := hacc _ _ hval
  have hσ' : absValue sp.n B'.bytes = absValue sp.n B.bytes := hσ
  have hsome := Option.some_ne_none (absNodeValue sp.n B'.bytes, a)
  have hno : ¬ ∀ e ∈ (absNodeValue sp.n B.bytes).sigma.blocks, e.1 ≠ h.toNat := fun h' =>
    hsome (hval.symm.trans (hrej.2 (.inr (.inr (.inr (.inr (.inl h')))))))
  have hH : ∃ H, st.blocks h.toNat = some H := by
    refine Option.isSome_iff_exists.1 ((hS.roots h.toNat).2 ?_)
    refine Classical.byContradiction fun hn' => hno fun e he her => hn' ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact ⟨i, List.mem_range.1 hi, her⟩
  obtain ⟨H, hH⟩ := hH
  refine ⟨hpc, B', W', hW', hret, hI', .inr ⟨hax, Abs_iff.2 (by rw [hσ']; exact Abs_iff.1 hS), ?_,
    hrec, hac, hv, a, ha, hcnt, H, hH, fun x pl dg hd => hblk H x pl dg hH hd⟩,
    fun h' => absurd (hax.symm.trans h') h10, fun h' => ?_⟩
  · unfold AbsMeta at hM ⊢
    rw [hσ, hmeta]; exact hM
  · rcases h' with h' | h'
    · exact absurd hv (Nat.not_lt.2 h')
    · exact absurd (hval.symm.trans (hrej.2 h')) hsome

end GoldilocksAsm
