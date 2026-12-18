module

public import GoldilocksAsm.NodeOnBlock.Program
public import GoldilocksAsm.NodeOnBlock.Executable
public import GoldilocksAsm.NodeOnBlock.Correctness.Run
public import GoldilocksAsm.Common.Ac.SlotCheck
public import GoldilocksAsm.Common.BlockArgument
public import GoldilocksAsm.Common.PayloadArgument
public import GoldilocksAsm.Common.ConcreteState.NodeAbstraction
public import GoldilocksAsm.Common.Machine.StackFrame
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
import GoldilocksAsm.NodeOnBlock.ExecutableSpec
import GoldilocksAsm.NodeOnBlock.Correctness.ReadBack
import GoldilocksAsm.AcOnBlock.Correctness
import GoldilocksAsm.Common.Machine.KernelDecide
import Kraken.X64.Sep

/-! # The node handler of a block: the specification of the procedure

`nodeOnBlock_spec` states what the program `nodeOnBlockProg Δ k c n δt committee on`
(`NodeOnBlock/Program.lean`) does, as a kraken procedure specification
(`Kraken.Executable.ProcSpec`), in terms of the node handler `Node.onBlock` of the abstract
specification and the abstraction relation with the node state (`AbsNode`).

The execution in kraken's semantics is `nodeOnBlock_exec` (`NodeOnBlock/Correctness/Run.lean`),
which joins the parts of the procedure and the executions of the two procedures it calls.
`nodeOnBlock_left_value` reads what it leaves (`NodeOnBlockLeft`) as `nodeOnBlockExecutable`, with
the concrete state after the block is added read by `NodeOnBlock/Correctness/ReadBack.lean` and
what the procedure of `ac_on_block` leaves read by `acOnBlock_left_value`
(`AcOnBlock/Correctness.lean`). `nodeOnBlock_value` is the two together, and
`nodeOnBlockExecutable_spec` (`NodeOnBlock/ExecutableSpec.lean`) turns the value into what the
abstract specification returns. -/

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are compared directive by directive.
set_option maxRecDepth 100000

/-- The arguments of the procedure of the node handler of a block that the System V AMD64 convention
passes in registers: the pointer `p` to the concrete state, the time `t`, its slot `s`, the
validator `v`, its vote permission `pm` of the slot, and the pointer `a` to the block argument. The
seventh, the pointer to the AC payload argument, is on the stack (`StackArg`). -/
@[expose] public def NodeOnBlockArgs (p t s v pm a : BitVec 64) (m : MachineData) : Prop :=
  TimeArgs p t s m ∧ m.regs.rcx.toBitVec = v ∧ m.regs.r8.toBitVec = pm ∧ m.regs.r9.toBitVec = a

/-! ## The program and its parts -/

/-- The label `nodeOnBlock` is the address of the first directive of the program. -/
private theorem lbl_nodeOnBlock (Δ k c n δt cm : Nat) (on : Bool)
    [WellFormedLayout (nodeOnBlockProg Δ k c n δt cm on)] :
    @Labels.label! (nodeOnBlockProg Δ k c n δt cm on).toExecutable.labels "nodeOnBlock" =
      (nodeOnBlockProg Δ k c n δt cm on).toExecutable.addrOf 0 :=
  Labels.label!_of_label? (label?_eq_some_addrOf rfl)

/-- The program, part after part. -/
private theorem prog_eq (Δ k c n δt cm : Nat) (on : Bool) :
    nodeOnBlockProg Δ k c n δt cm on = nodeOnBlockCode n ++ (onBlockProg n δt ++
      (acOnBlockCode Δ k n ++ (blockCopySubroutines ++ voteSubroutines Δ k c n cm on))) := by
  simp only [nodeOnBlockProg, List.append_assoc]

private theorem has_code (Δ k c n δt cm : Nat) (on : Bool) :
    HasAt (nodeOnBlockProg Δ k c n δt cm on) (nodeOnBlockCode n) 0 := by
  have h : HasAt (nodeOnBlockProg Δ k c n δt cm on) ([] ++ (nodeOnBlockCode n ++
      (onBlockProg n δt ++ (acOnBlockCode Δ k n ++ (blockCopySubroutines ++
        voteSubroutines Δ k c n cm on))))) 0 := by
    rw [List.nil_append, ← prog_eq]; exact HasAt.refl _
  exact h.part rfl

/-- The procedure of the block handler of the FG is in the program, after the instructions of the
node handler. -/
private theorem has_block (Δ k c n δt cm : Nat) (on : Bool) :
    HasAt (nodeOnBlockProg Δ k c n δt cm on) (onBlockProg n δt)
      (0 + (nodeOnBlockCode n).length) := by
  have h : HasAt (nodeOnBlockProg Δ k c n δt cm on) (nodeOnBlockCode n ++
      (onBlockProg n δt ++ (acOnBlockCode Δ k n ++ (blockCopySubroutines ++
        voteSubroutines Δ k c n cm on)))) 0 := by
    rw [← prog_eq]; exact HasAt.refl _
  exact h.part (by kernel_decide)

/-- The instructions of the procedure of `ac_on_block` are in the program, after the procedure of
the block handler. -/
private theorem has_ac (Δ k c n δt cm : Nat) (on : Bool) :
    HasAt (nodeOnBlockProg Δ k c n δt cm on) (acOnBlockCode Δ k n)
      (0 + (nodeOnBlockCode n ++ onBlockProg n δt).length) := by
  have h : HasAt (nodeOnBlockProg Δ k c n δt cm on) ((nodeOnBlockCode n ++ onBlockProg n δt) ++
      (acOnBlockCode Δ k n ++ (blockCopySubroutines ++ voteSubroutines Δ k c n cm on))) 0 := by
    rw [List.append_assoc, ← prog_eq]; exact HasAt.refl _
  exact h.part (by kernel_decide)

private theorem has_blockCopy (Δ k c n δt cm : Nat) (on : Bool) :
    ∃ b, HasAt (nodeOnBlockProg Δ k c n δt cm on) blockCopySubroutines b := by
  have h : HasAt (nodeOnBlockProg Δ k c n δt cm on)
      ((nodeOnBlockCode n ++ onBlockProg n δt ++ acOnBlockCode Δ k n) ++
        (blockCopySubroutines ++ voteSubroutines Δ k c n cm on)) 0 := by
    rw [← List.append_assoc]; exact HasAt.refl _
  exact ⟨_, h.part (by kernel_decide)⟩

private theorem has_vote (Δ k c n δt cm : Nat) (on : Bool) :
    VoteParts (nodeOnBlockProg Δ k c n δt cm on) Δ k c n cm on := by
  have h : HasAt (nodeOnBlockProg Δ k c n δt cm on)
      ((nodeOnBlockCode n ++ onBlockProg n δt ++ acOnBlockCode Δ k n ++ blockCopySubroutines) ++
        (voteSubroutines Δ k c n cm on ++ [])) 0 := by
    rw [List.append_nil]; exact HasAt.refl _
  exact (h.part (by cases on <;> kernel_decide)).voteParts

/-- The instructions of the procedure of `ac_on_block`, cut at the checks of the time and the
slot. -/
private theorem ac_cut (Δ k n : Nat) :
    acOnBlockCode Δ k n = (acOnBlockCode Δ k n).take 10 ++
      (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++ (acOnBlockCode Δ k n).drop 37) := rfl

/-- The program, cut at the checks of the time and the slot of the procedure of `ac_on_block`. -/
private theorem prog_cut (Δ k c n δt cm : Nat) (on : Bool) :
    nodeOnBlockProg Δ k c n δt cm on =
      (nodeOnBlockCode n ++ onBlockProg n δt ++ (acOnBlockCode Δ k n).take 10) ++
        (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++ ((acOnBlockCode Δ k n).drop 37 ++
          (blockCopySubroutines ++ voteSubroutines Δ k c n cm on))) := by
  have e : nodeOnBlockProg Δ k c n δt cm on = nodeOnBlockCode n ++ (onBlockProg n δt ++
      (((acOnBlockCode Δ k n).take 10 ++ (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++
        (acOnBlockCode Δ k n).drop 37)) ++
          (blockCopySubroutines ++ voteSubroutines Δ k c n cm on))) := by
    rw [← ac_cut]; exact prog_eq Δ k c n δt cm on
  rw [e]
  simp only [List.append_assoc]

/-- The program from the checks of the procedure of `ac_on_block` on defines the labels it uses. -/
private theorem ac_labels (Δ k c n cm : Nat) (on : Bool) :
    (".LacOnBlock" ++ "Refuse") ∈ Kraken.Program.labels
      (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++ ((acOnBlockCode Δ k n).drop 37 ++
        (blockCopySubroutines ++ voteSubroutines Δ k c n cm on)) : Program) ∧
    (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++ ((acOnBlockCode Δ k n).drop 37 ++
        (blockCopySubroutines ++ voteSubroutines Δ k c n cm on)) : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ k (".LacOnBlock" ++ "Refuse") ++
        ((acOnBlockCode Δ k n).drop 37 ++
          (blockCopySubroutines ++ voteSubroutines Δ k c n cm on)) : Program) := by
  cases on <;> exact ⟨by kernel_decide, by kernel_decide⟩

/-- The procedure of the block handler defines the labels it uses, and so does the program from that
procedure on. -/
private theorem block_labels (Δ k c n δt cm : Nat) (on : Bool) :
    (onBlockProg n δt).usedLabels ⊆ Kraken.Program.labels (onBlockProg n δt) ∧
    (onBlockProg n δt ++ (acOnBlockCode Δ k n ++ (blockCopySubroutines ++
        voteSubroutines Δ k c n cm on)) : Program).usedLabels ⊆
      Kraken.Program.labels (onBlockProg n δt ++ (acOnBlockCode Δ k n ++
        (blockCopySubroutines ++ voteSubroutines Δ k c n cm on)) : Program) := by
  cases on <;> exact ⟨by kernel_decide, by kernel_decide⟩

/-! ## What the call leaves, as a value -/

/-- An AC payload argument that passes the checks of the procedure has an abstract value. -/
private theorem payload_of_checks {n : Nat} {B A D : List UInt8} {σ : BitVec 64}
    (h : NodeBlockChecks n B A D σ) : ∃ d, absPayloadArg n D = some d := by
  refine Option.ne_none_iff_exists'.1 fun hn => ?_
  rcases absPayloadArg_eq_none_iff.1 hn with x | ⟨k, hk, hle⟩
  · exact absurd h.2.1 (Nat.not_le.2 x)
  · exact absurd (h.2.2.1 k hk).1 (Nat.not_lt.2 hle)

/-- **What a call of the node handler of a block leaves, read as `nodeOnBlockExecutable`.** For a
concrete state `B` that satisfies the representation invariant, the concrete state `B'` and the two
quadwords `rax` and `rdx` that `nodeOnBlock_exec` says the procedure leaves (`NodeOnBlockLeft`), for
the block argument `A`, the AC payload argument `D`, the time `τ`, the slot `σ`, the validator `v`
and its vote permission `pm`: `B'` satisfies the representation invariant, and either `rax` is 0,
`B'` is `B`, and `v` is not below `n`, the block argument says it carries more attestations than
`blockAttCapacity`, or `nodeOnBlockExecutable` rejects the abstract values of the two arguments; or
`v` is below `n`, the block argument carries no more attestations than `blockAttCapacity`, the
abstract value of `B'` is the one `nodeOnBlockExecutable` returns, and `rax` is 1 when it returns no
vote and 2, with the root of the head in `rdx`, when it returns the vote of `v` in the slot `σ`. -/
public theorem nodeOnBlock_left_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit) {Δ : Nat}
    (hDl : sp.Δ = (Δ : Int)) {B A D B' : List UInt8} {σ τ v pm rax rdx : BitVec 64}
    (hB : B.length = stateBytes) (hI : InvNode sp.n B)
    (h : NodeOnBlockLeft sp Δ B A D B' σ τ v pm rax rdx) :
    InvNode sp.n B' ∧
    ((rax = 0#64 ∧ B' = B ∧
        (sp.n ≤ v.toNat ∨ blockAttCapacity < argCount A ∨ ∃ hv : v.toNat < sp.n,
          nodeOnBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
            τ.toNat σ.toNat (absArg sp.n A) (absPayloadArg sp.n D) = none)) ∨
     ∃ (hv : v.toNat < sp.n) (e : Option (AC.Vote sp.n)), argCount A ≤ blockAttCapacity ∧
        nodeOnBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
            τ.toNat σ.toNat (absArg sp.n A) (absPayloadArg sp.n D) =
          some (absNodeValue sp.n B', e) ∧
        ((rax = 1#64 ∧ e = none) ∨
         (rax = 2#64 ∧ e = some ⟨⟨v.toNat, hv⟩, σ.toNat, rdx.toNat⟩))) := by
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  rcases h with ⟨hax, -, hBB, hno⟩ | ⟨hck, i, B₂, hacc, hw, hac⟩
  · -- No block is added.
    rw [hBB]
    refine ⟨hI, .inl ⟨hax, rfl, ?_⟩⟩
    by_cases hv : v.toNat < sp.n
    swap
    · exact .inl (Nat.le_of_not_lt hv)
    by_cases hc : argCount A ≤ blockAttCapacity
    swap
    · exact .inr (.inl (Nat.lt_of_not_le hc))
    refine .inr (.inr ⟨hv, ?_⟩)
    rcases ha : absArg sp.n A with _ | x
    · rfl
    rcases hd : absPayloadArg sp.n D with _ | y
    · rfl
    rw [nodeOnBlockExecutable_some]
    by_cases hg : x.slot ≤ σ.toNat ∧ y.length ≤ declCapacity ∧ ∀ z ∈ y, z.1.slot + 1 = x.slot
    swap
    · exact ite_eq_right hg
    have hslot : x.slot = (qwordAt A 3).toNat := (absArg_eq_some ha).2.2.1
    have hrej : Rejects sp.n A B := by
      rcases hno with hnck | ⟨-, hrej⟩
      · refine .inl fun hch => hnck ⟨?_, (absPayloadArg_eq_some hd).1, fun j hj => ⟨?_, ?_⟩,
          hch.2.2.2.1⟩
        · rw [← hslot]
          exact hg.1
        · exact (absPayloadArg_eq_some hd).2.1 j hj
        · obtain ⟨z, hz, hzs⟩ := mem_absPayloadArg_of_lt hd hj
          have hz1 := hg.2.2 z hz
          rw [hzs, hslot] at hz1
          exact hz1
      · exact hrej
    have hob : onBlockExecutable sp.toParams (absNodeValue sp.n B).sigma (some x) = none :=
      onBlockExecutable_rejects sp.toParams hI.sigma ha hc hrej
    rw [ite_eq_left hg, hob]
  -- The block is added, and the procedure of `ac_on_block` runs.
  obtain ⟨x, hx⟩ := absArg_of_argChecked hacc.1
  obtain ⟨y, hy⟩ := payload_of_checks hck
  have hI₂ : InvNode sp.n B₂ := InvNode_blockAdded (P := sp.toParams) hn hB hI hacc hck hw
  have hslot : x.slot = (qwordAt A 3).toNat := (absArg_eq_some hx).2.2.1
  have hroot : x.root = (qwordAt A 0).toNat := (absArg_eq_some hx).1
  have hexec : ∀ hv : v.toNat < sp.n,
      nodeOnBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
          τ.toNat σ.toNat (absArg sp.n A) (absPayloadArg sp.n D) =
        acOnBlockExecutable sp (absNodeValue sp.n B₂) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
          τ.toNat σ.toNat (qwordAt A 0).toNat := by
    intro hv
    have hg : x.slot ≤ σ.toNat ∧ y.length ≤ declCapacity ∧ ∀ z ∈ y, z.1.slot + 1 = x.slot := by
      refine ⟨by rw [hslot]; exact hck.1, length_absPayloadArg_le hy, fun z hz => ?_⟩
      obtain ⟨j, hj, hj2⟩ := slot_of_mem_absPayloadArg hy hz
      rw [hj2, hslot]
      exact (hck.2.2.1 j hj).2
    have hob : onBlockExecutable sp.toParams (absNodeValue sp.n B).sigma (some x) =
        some (absValue sp.n (acceptedState sp.n sp.toParams.δt A B i)) :=
      onBlockExecutable_acceptedState sp.toParams hn hB hI.sigma hacc hx
    rw [hx, hy, nodeOnBlockExecutable_some, ite_eq_left hg, hob,
      absNodeValue_blockAdded (P := sp.toParams) hn hB hI hacc hx hy hw, hroot]
  -- What the procedure of `ac_on_block` leaves, for the two quadwords `x'` and `y'` of its result.
  have key : ∀ (B₃ : List UInt8) (x' y' : BitVec 64),
      ((x' = 0#64 ∧ y' = 0#64 ∧ B₃ = B₂ ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B₂ acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B₂ acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
          AcOnBlockLeft sp B₂ B₃ σ τ pm (qwordAt A 0) ⟨v.toNat, hv⟩ x' y')) →
      InvNode sp.n B₃ ∧
      ((x' = 0#64 ∧ (sp.n ≤ v.toNat ∨ ∃ hv : v.toNat < sp.n,
          nodeOnBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
            τ.toNat σ.toNat (absArg sp.n A) (absPayloadArg sp.n D) = none)) ∨
       ∃ (hv : v.toNat < sp.n) (e : Option (AC.Vote sp.n)),
          nodeOnBlockExecutable sp (absNodeValue sp.n B) ⟨v.toNat, hv⟩ (decide (pm ≠ 0#64))
              τ.toNat σ.toNat (absArg sp.n A) (absPayloadArg sp.n D) =
            some (absNodeValue sp.n B₃, e) ∧
          ((x' = 1#64 ∧ e = none) ∨
           (x' = 2#64 ∧ e = some ⟨⟨v.toNat, hv⟩, σ.toNat, y'.toNat⟩))) := by
    intro B₃ x' y' hout
    obtain ⟨hI₃, hres⟩ := acOnBlock_left_value sp hn hDl hI₂ hout
    refine ⟨hI₃, ?_⟩
    rcases hres with ⟨hx0, -, hv⟩ | ⟨hv, e, hval, hr⟩
    · refine .inl ⟨hx0, ?_⟩
      rcases hv with hv | ⟨hv, hnone⟩
      · exact .inl hv
      · exact .inr ⟨hv, (hexec hv).trans hnone⟩
    · exact .inr ⟨hv, e, (hexec hv).trans hval, hr⟩
  rcases hac with ⟨hax, hdx, hBB, hnp⟩ | ⟨hpass, hv, B₃, x', y', hleft, hfin⟩
  · -- The checks of the procedure of `ac_on_block` reject the call.
    rw [hBB]
    refine ⟨hI, .inl ⟨hax, rfl, ?_⟩⟩
    rcases (key B₂ rax rdx (.inl ⟨hax, hdx, rfl, hnp⟩)).2 with ⟨-, hv⟩ | ⟨_, _, _, hr⟩
    · rcases hv with hv | hv
      · exact .inl hv
      · exact .inr (.inr hv)
    · rcases hr with ⟨h1, -⟩ | ⟨h2, -⟩
      · rw [hax] at h1
        exact absurd h1.symm h10
      · rw [hax] at h2
        exact absurd h2.symm h20
  obtain ⟨hI₃, hres⟩ := key B₃ x' y' (.inr ⟨hpass, hv, hleft⟩)
  rcases hfin with ⟨hx0, hax, -, hBB⟩ | ⟨hxne, e1, e2, e3⟩
  · -- The procedure of `ac_on_block` rejects the call.
    rw [hBB]
    refine ⟨hI, .inl ⟨hax, rfl, ?_⟩⟩
    rcases hres with ⟨-, hv⟩ | ⟨_, _, _, hr⟩
    · rcases hv with hv | hv
      · exact .inl hv
      · exact .inr (.inr hv)
    · rcases hr with ⟨h1, -⟩ | ⟨h2, -⟩
      · rw [hx0] at h1
        exact absurd h1.symm h10
      · rw [hx0] at h2
        exact absurd h2.symm h20
  · -- The call ran.
    rw [e1, e2, e3]
    refine ⟨hI₃, .inr ?_⟩
    rcases hres with ⟨hx0, -⟩ | ⟨hv', e, hval, hr⟩
    · exact absurd hx0 hxne
    · exact ⟨hv', e, hacc.1.1, hval, hr⟩

/-- **The procedure of the node handler of a block computes `nodeOnBlockExecutable`.** Called on a
concrete state `B` that satisfies the representation invariant and has a block with the root of `F`,
with the time `t`, the slot `s`, the validator `v`, its vote permission `pm`, the pointer to the
block argument `A` and, on the stack, the pointer to the AC payload argument `D`, it returns, the
two arguments are as they were, and either `rax` is 0, the concrete state is as it was, and `v` is
not below `n`, the block argument says it carries more attestations than `blockAttCapacity`, or
`nodeOnBlockExecutable` rejects the abstract values of the two arguments; or `v` is below `n`, the
abstract value of the concrete state is the one `nodeOnBlockExecutable` returns, and `rax` is 1 when
it returns no vote and 2, with the root of the head in `rdx`, when it returns the vote of `v` in the
slot `s`. -/
public theorem nodeOnBlock_value (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    [WellFormedLayout (nodeOnBlockProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
      sp.optimistic)]
    (B : ConcreteState) (A D : List UInt8) (p t s v pm a d : BitVec 64) (ra : Int64)
    (R : Mem 64 → Prop)
    (hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes) :
    (nodeOnBlockProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
        sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (nodeOnBlockProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
        sp.optimistic).toExecutable.labels "nodeOnBlock") ra
      (fun m => SysV.Call 407296 (Eq (B.bytes.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
          (StackArg d m.regs.rsp.toBitVec ⋆ R)))) ra m ∧
        NodeOnBlockArgs p t s v pm a m ∧ A.length = argBytes ∧
        D.length = 8 * payloadQwords ∧ InvNode sp.n B.bytes)
      (fun m m' => ∃ B' : ConcreteState,
        SysV.Ret 407296 (Eq (B'.bytes.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
          (StackArg d m.regs.rsp.toBitVec ⋆ R)))) ra m m' ∧ InvNode sp.n B'.bytes ∧
        ((m'.regs.rax.toBitVec = 0#64 ∧ B' = B ∧
            (sp.n ≤ v.toNat ∨ blockAttCapacity < argCount A ∨ ∃ hv : v.toNat < sp.n,
              nodeOnBlockExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                (decide (pm ≠ 0#64)) t.toNat s.toNat (absArg sp.n A) (absPayloadArg sp.n D) =
                  none)) ∨
         ∃ (hv : v.toNat < sp.n) (e : Option (AC.Vote sp.n)),
            argCount A ≤ blockAttCapacity ∧
            nodeOnBlockExecutable sp (absNodeValue sp.n B.bytes) ⟨v.toNat, hv⟩
                (decide (pm ≠ 0#64)) t.toNat s.toNat (absArg sp.n A) (absPayloadArg sp.n D) =
              some (absNodeValue sp.n B'.bytes, e) ∧
            ((m'.regs.rax.toBitVec = 1#64 ∧ e = none) ∨
             (m'.regs.rax.toBitVec = 2#64 ∧
                e = some ⟨⟨v.toNat, hv⟩, s.toNat, m'.regs.rdx.toBitVec.toNat⟩)))) := by
  rintro m ⟨⟨-, hdf, hmem⟩, ⟨⟨hdi, hsi, hdx⟩, hcx, h8, h9⟩, hA, hD, hI⟩
  have hpos : (0 : Int) ≤ sp.Δ := Int.le_of_lt sp.toParams.hΔ
  have hDl : sp.Δ = ((sp.Δ.toNat : Nat) : Int) := (Int.toNat_of_nonneg hpos).symm
  have hΔl : sp.Δ.toNat < 2 ^ 64 := (Int.toNat_lt hpos).2 hΔ
  rw [lbl_nodeOnBlock]
  have hvp := has_vote sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize sp.optimistic
  obtain ⟨bcs, hBCopy⟩ := hvp.copy
  obtain ⟨⟨bcp, hCP⟩, -, -⟩ := hBCopy.acCopy
  obtain ⟨⟨bs, hBS⟩, ⟨br, hBR⟩⟩ :=
    (has_blockCopy sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
      sp.optimistic).choose_spec.blockCopy
  have hbl := block_labels sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize sp.optimistic
  have hal := ac_labels sp.Δ.toNat sp.k sp.c sp.n sp.committeeSize sp.optimistic
  have hblk := has_block sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize sp.optimistic
  refine nodeOnBlock_exec sp hDl hΔl hn hk hcm hcc hδ (has_code _ _ _ _ _ _ _)
    (has_ac _ _ _ _ _ _ _) hBS hBR hCP hvp
    (pre₁ := nodeOnBlockCode sp.n) (prog_eq _ _ _ _ _ _ _) hbl.1 hbl.2 (hblk.label "onBlock" 0 rfl)
    (pre₂ := nodeOnBlockCode sp.n ++ onBlockProg sp.n sp.toParams.δt ++
      (acOnBlockCode sp.Δ.toNat sp.k sp.n).take 10)
    (by
      have e : ((acOnBlockCode sp.Δ.toNat sp.k sp.n).take 10).length = 10 := rfl
      rw [List.length_append, e, Nat.zero_add])
    (prog_cut _ _ _ _ _ _ _) hal.1 hal.2 m ra B.bytes A D p a d s t v pm R B.size hA hD hI hF hdi
    hsi hdx hcx h8 h9 hmem fun m' B' hdf' hkeep hsp hB' hm' hout => ?_
  refine ⟨rfl, ⟨B', hB'⟩, ⟨hsp, hdf'.trans hdf, ?_, hm'⟩, ?_⟩
  · have e : ∀ x : Reg64, x ∉ .rsp :: nodeBlockRegs → m'.regs.get64 x = m.regs.get64 x := hkeep
    have u : ∀ x y : UInt64, x.toBitVec = y.toBitVec → x = y := fun _ _ h => UInt64.toBitVec_inj.1 h
    exact ⟨u _ _ (e .rbx (by decide)), u _ _ (e .rbp (by decide)), u _ _ (e .r12 (by decide)),
      u _ _ (e .r13 (by decide)), u _ _ (e .r14 (by decide)), u _ _ (e .r15 (by decide))⟩
  obtain ⟨hI', hres⟩ := nodeOnBlock_left_value sp hn hDl B.size hI hout
  rcases hres with ⟨hax, rfl, hno⟩ | hres
  · exact ⟨hI', .inl ⟨hax, rfl, hno⟩⟩
  · exact ⟨hI', .inr hres⟩

/-- **The specification of the procedure of the node handler of a block**, as a kraken procedure
specification (`Kraken.Executable.ProcSpec`).

For parameters `sp` of the abstract specification whose number of validators `n` is at most
`validatorLimit`, whose `k` is at most `lockWindowLimit`, and whose `Δ`, `c`, `committeeSize` and
`δt` fit in 64 bits, for every contents `B` of a concrete state that satisfy the representation
invariant, every contents `A` of a block argument and `D` of an AC payload argument, every node
state `st` with the Goldilocks AC that `B` is in the abstraction relation with, and every quadwords
`t`, `s`, `v` and `pm`, where `pm` is not 0 exactly when the AC state of `st` may vote in the slot
`s`: entered at the label `nodeOnBlock` under the System V AMD64 convention (`SysV.Call`: the return
address `ra` on top of the stack, and 407296 bytes of free stack below it) with the pointer `p` to
the concrete state, the time `t`, the slot `s`, the validator `v`, the vote permission `pm` and the
pointer `a` to the block argument as arguments in registers, and the pointer `d` to the AC payload
argument in the stack slot above the return address, in memory that holds the concrete state at `p`,
the block argument at `a` and the AC payload argument at `d`, every execution in kraken's semantics
reaches the return address `ra`, and at that point, for some contents `B'` of the concrete state:

- the convention's guarantees hold (`SysV.Ret`: the stack pointer is past the return address, and
  the callee-saved registers, the two arguments, the stack slot and the rest of the memory `R` are
  unchanged), and the memory holds `B'` at `p`;
- `B'` satisfies the representation invariant;
- either `rax` is 0 (rejected) and `B' = B`, or `v` is a validator, the two arguments have abstract
  values `x` and `y`, and for every block `blk` of the abstract specification with the fields of `x`
  whose declared head votes are those of `y` and whose votes of the support that are also declared
  are those `y` flags as support: `B'` is in the abstraction relation with the node state
  `Node.onBlock` returns for the validator, the time `t` and `blk`, `Store.onBlock` is some store,
  the cuts of `Node.onBlock` are the accepted call of `fg_on_block` and the call of `ac_on_block`
  with the block and the frame of that store, and `rax` is 1 when that call emits no vote, and 2
  when it emits one: the vote of the validator in the slot `s` for the root in `rdx`;
- it is rejected when `v` is not below `n` or one of the two arguments does not have an abstract
  value; and when `v` is a validator and the arguments have the abstract values `x` and `y`, for
  every such block `blk`, it is rejected exactly when `t` is not a time of the slot `s`, `s` is
  before `m`, `t` or `4Δ·(s + k + 2)` reaches the upper bound on times, the block is of a slot after
  `s`, the declared head votes are more than `declCapacity`, one of them is not of the slot before
  that of the block, `Store.onBlock` is none, the concrete state is full of blocks, the block
  argument says it carries more attestations than `blockAttCapacity`, the attestations of the store
  with those of the block added are more than `attCapacity`, or the AC state of the node state
  `Node.onBlock` returns has more locks than the capacity of the locks or more votes of the slot `s`
  than the capacity of a pool.

The only hypotheses are the calling convention with the stack the procedure uses, the ownership of
the concrete state, of the two arguments and of the stack slot of the seventh argument, the
representation invariant, the abstraction relation, that the permission passed is the vote
permission of the slot, the bounds on the parameters, and kraken's assumption on the placement of
the program (`WellFormedLayout`). -/
public theorem nodeOnBlock_spec (sp : AC.ACParams) (hn : sp.n ≤ validatorLimit)
    (hΔ : sp.Δ < 2 ^ 64) (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64)
    (hcc : sp.c < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    [WellFormedLayout (nodeOnBlockProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
      sp.optimistic)]
    (B : ConcreteState) (A D : List UInt8)
    (st : NodeState (AC.goldilocksAC sp (List (FG.Att sp.n))))
    (p t s v pm a d : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (nodeOnBlockProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
        sp.optimistic).toExecutable.ProcSpec
      (@Labels.label! (nodeOnBlockProg sp.Δ.toNat sp.k sp.c sp.n sp.toParams.δt sp.committeeSize
        sp.optimistic).toExecutable.labels "nodeOnBlock") ra
      (fun m =>
        SysV.Call 407296 (Eq (B.bytes.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
          (StackArg d m.regs.rsp.toBitVec ⋆ R)))) ra m ∧
        NodeOnBlockArgs p t s v pm a m ∧ A.length = argBytes ∧
        D.length = 8 * payloadQwords ∧ InvNode sp.n B.bytes ∧ AbsNode sp B.bytes st ∧
        st.ac.mayVote s.toNat = decide (pm ≠ 0#64))
      (fun m m' => ∃ B' : ConcreteState,
        SysV.Ret 407296 (Eq (B'.bytes.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
          (StackArg d m.regs.rsp.toBitVec ⋆ R)))) ra m m' ∧ InvNode sp.n B'.bytes ∧
        ((m'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         ∃ (hv : v.toNat < sp.n) (x : BlockArg sp.n) (y : List (AC.Vote sp.n × Bool)),
            absArg sp.n A = some x ∧ absPayloadArg sp.n D = some y ∧
            ∀ blk : NodeBlock sp.toParams (AC.Payload sp.n), x.Of blk →
              (∀ z, z ∈ blk.acPayload.1 ↔ ∃ b, (z, b) ∈ y) →
              (∀ z, z ∈ blk.acPayload.2 ∧ z ∈ blk.acPayload.1 ↔ (z, true) ∈ y) →
              AbsNode sp B'.bytes (Node.onBlock ⟨v.toNat, hv⟩ st (t.toNat : Int) blk).1 ∧
              ∃ st' es, Store.onBlock st.fg blk = some st' ∧
                (Node.onBlock ⟨v.toNat, hv⟩ st (t.toNat : Int) blk).2 =
                  [.fg (.block blk true), .ac ⟨.block blk, Store.toFrame st', es⟩] ∧
                ((m'.regs.rax.toBitVec = 1#64 ∧ es.map (fun e => e.msg) = []) ∨
                 (m'.regs.rax.toBitVec = 2#64 ∧ es.map (fun e => e.msg) =
                    [⟨⟨v.toNat, hv⟩, s.toNat, m'.regs.rdx.toBitVec.toNat⟩]))) ∧
        (sp.n ≤ v.toNat ∨ absArg sp.n A = none ∨ absPayloadArg sp.n D = none →
          m'.regs.rax.toBitVec = 0#64) ∧
        ∀ (hv : v.toNat < sp.n) (x : BlockArg sp.n) (y : List (AC.Vote sp.n × Bool)),
          absArg sp.n A = some x → absPayloadArg sp.n D = some y →
          ∀ blk : NodeBlock sp.toParams (AC.Payload sp.n), x.Of blk →
            (∀ z, z ∈ blk.acPayload.1 ↔ ∃ b, (z, b) ∈ y) →
            (∀ z, z ∈ blk.acPayload.2 ∧ z ∈ blk.acPayload.1 ↔ (z, true) ∈ y) →
            (m'.regs.rax.toBitVec = 0#64 ↔
              (¬ (4 * sp.Δ * (s.toNat : Int) ≤ (t.toNat : Int) ∧
                  (t.toNat : Int) < 4 * sp.Δ * ((s.toNat : Int) + 1)) ∨
                s.toNat < (absNodeValue sp.n B.bytes).m ∨ timeLimit ≤ t.toNat ∨
                (timeLimit : Int) ≤ 4 * sp.Δ * ((s.toNat : Int) + (sp.k : Int) + 2) ∨
                s.toNat < blk.slot ∨ declCapacity < y.length ∨
                (∃ z ∈ y, z.1.slot + 1 ≠ blk.slot) ∨
                Store.onBlock st.fg blk = none ∨ blockCount B.bytes = blockCapacity ∨
                blockAttCapacity < argCount A ∨
                attCapacity < (st.fg.addAtts blk.fgPayload).atts.length ∨
                lockCapacity < (Node.onBlock ⟨v.toNat, hv⟩ st (t.toNat : Int)
                  blk).1.ac.locks.ncard ∨
                voteCapacity < ((Node.onBlock ⟨v.toNat, hv⟩ st (t.toNat : Int)
                  blk).1.ac.entries s.toNat).length))) := by
  rintro m ⟨hcall, hargs, hA, hD, hI, hS, hmv⟩
  have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
  have h20 : (2#64 : BitVec 64) ≠ 0#64 := by decide
  have hF : ∃ i, i < blockCount B.bytes ∧ blockRoot B.bytes i = rootF B.bytes :=
    (hS.store.roots (rootF B.bytes)).1
      (by rw [hS.store.finalized.1, hS.store.finalized.2]; rfl)
  refine eventually_weaken _ _ _ _ ?_
    (nodeOnBlock_value sp hn hΔ hk hcm hcc hδ B A D p t s v pm a d ra R hF m
      ⟨hcall, hargs, hA, hD, hI⟩)
  rintro m' ⟨hpc, B', hret, hI', (⟨hax, hB, hv⟩ | ⟨hv, e, hc, hval, hr⟩)⟩
  · -- Rejected.
    refine ⟨hpc, B', hret, hI', .inl ⟨hax, hB⟩, fun _ => hax,
      fun hv' x y hx hy blk hb hp1 hp2 => ⟨fun _ => ?_, fun _ => hax⟩⟩
    rcases hv with hv | hv | ⟨_, hv⟩
    · exact absurd hv' (Nat.not_lt.2 hv)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hv)))))))))
    · rw [hx, hy] at hv
      have hrej := ((nodeOnBlockExecutable_spec sp B st ⟨v.toNat, hv'⟩ _ t.toNat s.toNat hI hS
        hmv).2.2 x y blk hb hp1 hp2).1.1 hv
      rcases hrej with h | h | h | h | h | h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
      · have hlen := length_atts_of_absArg hx
        rw [hb.2.2.2.2, hlen] at h
        omega
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))
  -- The call ran.
  have hne : m'.data.regs.rax.toBitVec ≠ 0#64 := by
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact h10
    · exact h20
  obtain ⟨x, hx⟩ : ∃ x, absArg sp.n A = some x := by
    rcases hx : absArg sp.n A with _ | x
    · rw [hx] at hval
      exact nomatch hval
    · exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, absPayloadArg sp.n D = some y := by
    rcases hy : absPayloadArg sp.n D with _ | y
    · rw [hx, hy] at hval
      exact nomatch hval
    · exact ⟨y, rfl⟩
  rw [hx, hy] at hval
  refine ⟨hpc, B', hret, hI', .inr ⟨hv, x, y, hx, hy, fun blk hb hp1 hp2 => ?_⟩, fun hge => ?_,
    fun hv' x' y' hx' hy' blk hb hp1 hp2 => ⟨fun h => absurd h hne, fun h => ?_⟩⟩
  · obtain ⟨-, hst, st', es, hon, hcut, hmsg⟩ := ((nodeOnBlockExecutable_spec sp B st
      ⟨v.toNat, hv⟩ _ t.toNat s.toNat hI hS hmv).2.2 x y blk hb hp1 hp2).2 _ _ hval
    refine ⟨hst B' rfl, st', es, hon, hcut, ?_⟩
    rcases hr with ⟨hax, he⟩ | ⟨hax, he⟩
    · rw [he] at hmsg
      exact .inl ⟨hax, hmsg⟩
    · rw [he] at hmsg
      exact .inr ⟨hax, hmsg⟩
  · rcases hge with hge | hge | hge
    · exact absurd hv (Nat.not_lt.2 hge)
    · rw [hx] at hge
      exact nomatch hge
    · rw [hy] at hge
      exact nomatch hge
  · have ex : x' = x := Option.some.inj (hx'.symm.trans hx)
    have ey : y' = y := Option.some.inj (hy'.symm.trans hy)
    subst ex ey
    refine absurd ((((nodeOnBlockExecutable_spec sp B st ⟨v.toNat, hv⟩ _ t.toNat s.toNat hI hS
      hmv).2.2 x' y' blk hb hp1 hp2).1.2 ?_).symm.trans hval) (Option.some_ne_none _).symm
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact absurd h (Nat.not_lt.2 hc)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))

end GoldilocksAsm
