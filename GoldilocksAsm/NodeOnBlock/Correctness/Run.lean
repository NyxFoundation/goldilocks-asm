module

public import GoldilocksAsm.NodeOnBlock.Correctness.Symbolic
public import GoldilocksAsm.NodeOnBlock.Correctness.ReadBack
import Kraken.X64.Sep

/-! # The execution of the node handler of a block, from its entry to the return

`nodeOnBlock_exec` runs the instructions of the procedure of the node handler of a block
(`nodeOnBlockCode`, `NodeOnBlock/Program.lean`) in kraken's x86-64 semantics (`step1`), from its
entry to the return address, in any program that has them, the two procedures they call and the
subroutines. It joins the parts of `NodeOnBlock/Correctness/Symbolic.lean` in the order of the
program: the checks, the frame with the copy of what adding a block can write, the procedure of the
block handler of the FG, the metadata of the new block, the procedure of `ac_on_block`, the way back
from the copy when that procedure rejects, and the end of the call. Between the parts, the concrete
state is read back with `NodeOnBlock/Correctness/ReadBack.lean`: after the metadata it satisfies the
representation invariant and has a block with the root of `F`, which the procedure of `ac_on_block`
asks for, and it differs from the concrete state before the call only in what the copy holds, so the
way back gives that concrete state (`BlockRestored.undo`).

What the call leaves is `NodeOnBlockLeft`. Nothing in this file defines how an instruction
executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-! ## The memory of the call

The memory of the call is the callee-saved registers with the return address `U`, the stack `S` of
what the call calls, its frame `T`, the concrete state `B`, the block argument `A`, the AC payload
argument `D`, and the stack slot `Y` of the pointer to `D`. Each part of the procedure takes them in
its own order. -/

/-- The parts of the stack, from the order in which `cut_stack` gives them. -/
private theorem order_cut (S T U X : Mem 64 → Prop) :
    (S ⋆ (T ⋆ (U ⋆ X))) = U ⋆ (S ⋆ (T ⋆ X)) := by ac_rfl

/-- The memory of the checks. -/
private theorem order_checks (U S T B A D Y X : Mem 64 → Prop) :
    (U ⋆ (S ⋆ (T ⋆ (B ⋆ (A ⋆ (D ⋆ (Y ⋆ X))))))) =
      U ⋆ (B ⋆ (A ⋆ (D ⋆ (Y ⋆ (S ⋆ (T ⋆ X)))))) := by ac_rfl

/-- The memory of the frame, from that of the checks. -/
private theorem order_frame (U S T B A D Y X : Mem 64 → Prop) :
    (U ⋆ (B ⋆ (A ⋆ (D ⋆ (Y ⋆ (S ⋆ (T ⋆ X))))))) =
      B ⋆ (T ⋆ (S ⋆ (U ⋆ (A ⋆ (D ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- The memory of the call of the block handler, from that of the frame. -/
private theorem order_call (U S T B A D Y X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (U ⋆ (A ⋆ (D ⋆ (Y ⋆ X))))))) =
      S ⋆ (B ⋆ (A ⋆ (T ⋆ (U ⋆ (D ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- The memory of the writing of the metadata, from that of the call of the block handler. -/
private theorem order_metadata (U S T B A D Y X : Mem 64 → Prop) :
    (S ⋆ (B ⋆ (A ⋆ (T ⋆ (U ⋆ (D ⋆ (Y ⋆ X))))))) =
      B ⋆ (A ⋆ (D ⋆ (T ⋆ (S ⋆ (U ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- The memory of the call of `ac_on_block`, from that of the writing of the metadata. -/
private theorem order_ac (U S T B A D Y X : Mem 64 → Prop) :
    (B ⋆ (A ⋆ (D ⋆ (T ⋆ (S ⋆ (U ⋆ (Y ⋆ X))))))) =
      B ⋆ (A ⋆ (T ⋆ (S ⋆ (D ⋆ (U ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- The memory of the way back, from that of the call of `ac_on_block`. -/
private theorem order_back (U S T B A D Y X : Mem 64 → Prop) :
    (B ⋆ (A ⋆ (T ⋆ (S ⋆ (D ⋆ (U ⋆ (Y ⋆ X))))))) =
      B ⋆ (T ⋆ (S ⋆ (A ⋆ (D ⋆ (U ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- The memory of the end of the call, from that of the writing of the metadata. -/
private theorem order_none (U S T B A D Y X : Mem 64 → Prop) :
    (B ⋆ (A ⋆ (D ⋆ (T ⋆ (S ⋆ (U ⋆ (Y ⋆ X))))))) =
      U ⋆ (S ⋆ (T ⋆ (B ⋆ (A ⋆ (D ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- The memory of the end of the call, from that of the way back. -/
private theorem order_out (U S T B A D Y X : Mem 64 → Prop) :
    (B ⋆ (T ⋆ (S ⋆ (A ⋆ (D ⋆ (U ⋆ (Y ⋆ X))))))) =
      U ⋆ (S ⋆ (T ⋆ (B ⋆ (A ⋆ (D ⋆ (Y ⋆ X)))))) := by ac_rfl

/-- **The stack of the node handler of a block**, cut into its parts: the reserved stack and the
return address are the stack of what the call calls (`S`, of 1519 quadwords, at `w`), the frame of
the call (`T`, at `q`), and the callee-saved registers with the return address after them (`U`, at
`u`). The parts, whatever they hold by then, are the reserved stack again. -/
private theorem cut_block {m : Mem 64} {ra : Int64} {r : BitVec 64} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve (8 * 1519 + (395096 + 8 * 6)) r ⋆ X)) :
    ∃ (S T U : List UInt8) (w q u : BitVec 64), S.length = 8 * 1519 ∧ T.length = 395096 ∧
      U.length = 56 ∧ qwordAt U 6 = ra.toBitVec ∧ q = w + BitVec.ofNat 64 (8 * 1519) ∧
      u = q + BitVec.ofNat 64 395096 ∧ r = u + BitVec.ofNat 64 (8 * 6) ∧
      (m =⋆ Eq (U.At u) ⋆ (Eq (S.At w) ⋆ (Eq (T.At q) ⋆ X))) ∧
      ∀ (m' : Mem 64) (X' : Mem 64 → Prop) (S' T' U' : List UInt8), S'.length = 8 * 1519 →
        T'.length = 395096 → U'.length = 56 →
        (m' =⋆ Eq (U'.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ X'))) →
        m' =⋆ Owned 8 r ⋆ (Reserve (8 * 1519 + (395096 + 8 * 6)) r ⋆ X') := by
  have hK : 8 * 1519 + (395096 + (8 * 6 + 8)) ≤ 2 ^ 64 := by decide
  obtain ⟨S, T, U, hS, hT, hU, hUra, hm⟩ := cut_stack (8 * 1519) 395096 6 hK h
  have hjoin := fun (m' : Mem 64) (X' : Mem 64 → Prop) (S' T' U' : List UInt8) =>
    join_stack (m := m') (r := r) (X := X') (lo := 8 * 1519) (t := 395096) (j := 6) (S := S')
      (T := T') (U := U') hK
  generalize hw : r - BitVec.ofNat 64 (8 * 1519 + (395096 + 8 * 6)) = w at hm hjoin
  generalize hu : r - BitVec.ofNat 64 (8 * 6) = u at hm hjoin
  have hr : r = w + BitVec.ofNat 64 (8 * 1519 + (395096 + 8 * 6)) := by
    rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
  have hru : r = u + BitVec.ofNat 64 (8 * 6) := by
    rw [← hu]; exact (BitVec.sub_add_cancel _ _).symm
  have huq : u = w + BitVec.ofNat 64 (8 * 1519) + BitVec.ofNat 64 395096 := by
    rw [← hu, hr, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  generalize hq : w + BitVec.ofNat 64 (8 * 1519) = q at hm hjoin huq
  rw [order_cut] at hm
  refine ⟨S, T, U, w, q, u, hS, hT, hU, hUra, hq.symm, huq, hru, hm,
    fun m' X' S' T' U' hS' hT' hU' hm' => hjoin m' X' S' T' U' hS' hT' hU' ?_⟩
  rw [order_cut]
  exact hm'

/-! ## What the call leaves -/

/-- The registers the procedure of the node handler of a block writes, but the stack pointer: those
the calling convention lets a procedure write. -/
@[expose] def nodeBlockRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- Every register is a callee-saved one, the stack pointer, or one a procedure may write. -/
private theorem keeps_all (g g' : Reg64s) : Keeps (savedRegs ++ .rsp :: nodeBlockRegs) g g' :=
  fun a ha => absurd (show a ∈ savedRegs ++ .rsp :: nodeBlockRegs by cases a <;> decide) ha

/-- **What a call of the node handler of a block leaves**, for the parameters `sp` of the abstract
specification and the quadword `Δ` of its `Δ`, from the concrete state `B`, with the block argument
`A` and the AC payload argument `D`, at the time `τ` of the slot `σ`, for the validator `v` with the
vote permission `pm`: the concrete state `B'`, and `rax` and `rdx`.

Either the call returns 0 in both registers and leaves `B`, because its checks do not pass
(`NodeBlockChecks`) or the procedure of the block handler rejects the block (`Rejects`). Or the
checks pass and that procedure accepts the block at some index `i` (`Accepts`), which leaves
`acceptedState`, and the metadata of the new block is written, which gives `B₂`
(`MetadataWritten`). Then the procedure of `ac_on_block` runs on `B₂` with the root of the block:
when the time and the slot do not pass its checks or `v` is not below `n`, the call returns 0 in
both registers and leaves `B`; else that procedure leaves `B₃` and the two quadwords `x` and `y` of
its result (`AcOnBlockLeft`), and the call returns 0 in both registers and leaves `B` when `x` is 0,
and returns `x` and `y` and leaves `B₃` when it is not. -/
@[expose] def NodeOnBlockLeft (sp : AC.ACParams) (Δ : Nat) (B A D B' : List UInt8)
    (σ τ v pm rax rdx : BitVec 64) : Prop :=
  (rax = 0#64 ∧ rdx = 0#64 ∧ B' = B ∧
    (¬ NodeBlockChecks sp.n B A D σ ∨ (NodeBlockChecks sp.n B A D σ ∧ Rejects sp.n A B))) ∨
  (NodeBlockChecks sp.n B A D σ ∧ ∃ (i : Nat) (B₂ : List UInt8), Accepts sp.n A B i ∧
    MetadataWritten A D (acceptedState sp.n sp.toParams.δt A B i) B₂ (blockCount B) ∧
    ((rax = 0#64 ∧ rdx = 0#64 ∧ B' = B ∧
        ¬ (SlotPasses Δ sp.k (qwordAt B₂ acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
      (SlotPasses Δ sp.k (qwordAt B₂ acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
        ∃ (B₃ : List UInt8) (x y : BitVec 64),
          AcOnBlockLeft sp B₂ B₃ σ τ pm (qwordAt A 0) ⟨v.toNat, hv⟩ x y ∧
          ((x = 0#64 ∧ rax = 0#64 ∧ rdx = 0#64 ∧ B' = B) ∨
            (x ≠ 0#64 ∧ rax = x ∧ rdx = y ∧ B' = B₃)))))

/-! ## The execution -/

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The execution of the node handler of a block**: entered with the pointer to the concrete
state `B` in `rdi`, the time `τ` in `rsi`, the slot `σ` in `rdx`, the validator `v` in `rcx`, its
vote permission `pm` in `r8`, the pointer to the block argument `A` in `r9` and the pointer to the
AC payload argument `D` on the stack above the return address, on a concrete state that satisfies
the representation invariant and has a block with the root of `F`, it returns. The stack pointer is
past the return address, the registers the calling convention does not let a procedure write are as
they were, the two arguments and the memory outside the concrete state and the stack of the call
are as they were, and the concrete state and the two registers of the result are what
`NodeOnBlockLeft` says. -/
theorem nodeOnBlock_exec (sp : AC.ACParams) {Δ ba bs br bc : Nat} (hD : sp.Δ = (Δ : Int))
    (hΔl : Δ < 2 ^ 64) (hn : sp.n ≤ validatorLimit) (hk : sp.k ≤ lockWindowLimit)
    (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64) (hδ : sp.toParams.δt < 2 ^ 64)
    (hQ : HasAt P (nodeOnBlockCode sp.n) b) (hAC : HasAt P (acOnBlockCode Δ sp.k sp.n) ba)
    (hBS : HasAt P blockSave bs) (hBR : HasAt P blockRestore br)
    (hCP : HasAt P quadwordCopy bc)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic)
    {pre₁ rest₁ : Program} (hP₁ : P = pre₁ ++ (onBlockProg sp.n sp.toParams.δt ++ rest₁))
    (hown : (onBlockProg sp.n sp.toParams.δt).usedLabels ⊆
      Kraken.Program.labels (onBlockProg sp.n sp.toParams.δt))
    (hbound₁ : (onBlockProg sp.n sp.toParams.δt ++ rest₁ : Program).usedLabels ⊆
      Kraken.Program.labels (onBlockProg sp.n sp.toParams.δt ++ rest₁ : Program))
    (hl : P.findIdx? (·.isLabel "onBlock") = some pre₁.length)
    {pre₂ rest₂ : Program} (hpre : pre₂.length = ba + 1 + 9)
    (hP₂ : P = pre₂ ++ (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂))
    (hreject : (".LacOnBlock" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂ : Program))
    (hbound₂ : (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂ : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest₂ : Program))
    (s : MachineData) (ra : Int64) (B A D : List UInt8) (p a d σ τ v pm : BitVec 64)
    (R : Mem 64 → Prop) (hB : B.length = 6310912) (hA : A.length = argBytes)
    (hDl : D.length = 8 * payloadQwords) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    (hdi : s.regs.get64 .rdi = p) (hsi : s.regs.get64 .rsi = τ) (hdx : s.regs.get64 .rdx = σ)
    (hcx : s.regs.get64 .rcx = v) (h8 : s.regs.get64 .r8 = pm) (h9 : s.regs.get64 .r9 = a)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve 407296 s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
        (StackArg d s.regs.rsp.toBitVec ⋆ R))))))
    (done : ∀ (st : MachineData) (B' : List UInt8), st.df = s.df →
      Keeps (.rsp :: nodeBlockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆
        (Reserve 407296 s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
          (StackArg d s.regs.rsp.toBitVec ⋆ R)))))) →
      NodeOnBlockLeft sp Δ B A D B' σ τ v pm st.regs.rax.toBitVec st.regs.rdx.toBitVec →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  have hn64 : sp.n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  have hmem' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve (8 * 1519 + (395096 + 8 * 6)) s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆
        (Eq (A.At a) ⋆ (Eq (D.At d) ⋆ (StackArg d s.regs.rsp.toBitVec ⋆ R))))) := hmem
  obtain ⟨S, T, U, w, q, u, hS, hT, hU, hUra, hq, hu, hr, hm, join⟩ := cut_block hmem'
  -- The return, from the memory of the call.
  have fin_ : ∀ (s1 : MachineData) (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64)
      (B' T' S' U' : List UInt8), s1.df = s.df → Keeps (.rsp :: nodeBlockRegs) s.regs g' →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → B'.length = 6310912 →
      S'.length = 8 * 1519 → T'.length = 395096 → U'.length = 56 →
      (m' =⋆ Eq (U'.At u) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (B'.At p) ⋆ (Eq (A.At a) ⋆
        (Eq (D.At d) ⋆ (StackArg d s.regs.rsp.toBitVec ⋆ R))))))) →
      NodeOnBlockLeft sp Δ B A D B' σ τ v pm (g'.get64 .rax) (g'.get64 .rdx) →
      post ⟨stateOf s1 g' f' m', ra⟩ := by
    intro s1 g' f' m' B' T' S' U' hdf hg' hsp' hB' hS' hT' hU' hm' hcase
    refine done _ B' hdf hg' ?_ hB' ?_ hcase
    · show g'.get64 .rsp = _
      rw [hsp', hr]
      exact (add_qwords u 6 1).symm
    · exact join m' _ S' T' U' hS' hT' hU' hm'
  rw [order_checks] at hm
  -- The checks.
  refine nodeOnBlock_checks (s := s) (g := s.regs) (f := s.status) (m := s.dmem) (ra := ra) hn64
    hQ hm hU hUra hB hA hDl hr rfl hdi hdx h9 ?_ ?_
  rotate_left
  · -- The call is rejected by its checks.
    intro g' f' m' U' hk' hax hdx' hsp' hU' hm' hno
    rw [← order_checks] at hm'
    exact Eventually.done _ (fin_ s g' f' m' B T S U' rfl (hk'.mono (by decide)) hsp' hB hS hT
      hU' hm' (.inl ⟨hax, hdx', rfl, .inl hno⟩))
  intro g1 f1 m1 U1 hk1 hsp1 hU1 hra1 hm1 hbx1 hbp1 h121 h131 h141 h151 hck
  rw [hsi] at hbp1
  rw [hcx] at h121
  rw [h8] at h131
  have hN16 : blockCount B < 16 := hck.2.2.2
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans hdi
  have hdx1 : g1.get64 .rdx = σ := (hk1 .rdx (by decide)).trans hdx
  -- The frame of the call, with the copy of what adding a block can write.
  rw [order_frame] at hm1
  refine nodeOnBlock_frame hQ hBS hCP hm1 hB hT hS hq hu (hsp1.trans (BitVec.add_zero u)) hdi1
    hdx1 ?_
  intro g2 f2 m2 T2 S2 hk2 hsp2 hm2 hS2 hT2 hT0 hsv
  have hbx2 : g2.get64 .rbx = p := (hk2 .rbx (by decide)).trans hbx1
  have hbp2 : g2.get64 .rbp = τ := (hk2 .rbp (by decide)).trans hbp1
  have h122 : g2.get64 .r12 = v := (hk2 .r12 (by decide)).trans h121
  have h132 : g2.get64 .r13 = pm := (hk2 .r13 (by decide)).trans h131
  have h142 : g2.get64 .r14 = a := (hk2 .r14 (by decide)).trans h141
  have h152 : g2.get64 .r15 = d := (hk2 .r15 (by decide)).trans h151
  -- The procedure of the block handler of the FG.
  show Runs ⟨_, (exe).addrOf (b + 41)⟩
  refine mov_step (hQ.code 41 _ rfl) (reads_reg hbx2) ?_
  refine mov_step (hQ.code 42 _ rfl)
    (reads_reg (v := a) ((get64_set64_ne _ _ (by decide)).trans h142)) ?_
  rw [order_call] at hm2
  have hS3 : ∀ x : BitVec 64, (setQword S2 1518 x).length = 8 * 1519 := fun x =>
    (length_setQword x (by rw [hS2])).trans hS2
  refine call_onBlock (k := 1518) hn hδ hP₁ hown hbound₁ (hQ.code 43 _ rfl) hl hm2 hS2
    (by rw [hS2]; decide) hA hB hI.sigma.attCount_le hI.sigma.blockCount_le
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (hsp2.trans hq)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    ?_
  intro s1 g3 f3 m3 B₁ hdf1 hsv3 hsp3 hm3 hcase
  obtain ⟨S3, hS3l, hm3⟩ : ∃ S3 : List UInt8, S3.length = 8 * 1519 ∧
      (m3 =⋆ Eq (S3.At w) ⋆ (Eq (B₁.At p) ⋆ (Eq (A.At a) ⋆ (Eq (T2.At q) ⋆ (Eq (U1.At u) ⋆
        (Eq (D.At d) ⋆ (StackArg d s.regs.rsp.toBitVec ⋆ R))))))) := ⟨_, hS3 _, hm3⟩
  have hsp3' : g3.get64 .rsp = q := hsp3.trans hq.symm
  have hbx3 : g3.get64 .rbx = p := hsv3.1.trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans hbx2))
  have hbp3 : g3.get64 .rbp = τ := hsv3.2.1.trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans hbp2))
  have h123 : g3.get64 .r12 = v := hsv3.2.2.1.trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans h122))
  have h133 : g3.get64 .r13 = pm := hsv3.2.2.2.1.trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans h132))
  have h143 : g3.get64 .r14 = a := hsv3.2.2.2.2.1.trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans h142))
  have h153 : g3.get64 .r15 = d := hsv3.2.2.2.2.2.trans ((get64_set64_ne _ _ (by decide)).trans
    ((get64_set64_ne _ _ (by decide)).trans h152))
  have hB₁ : B₁.length = 6310912 := by
    rcases hcase with ⟨-, j, hacc, rfl⟩ | ⟨-, -, rfl⟩
    · exact length_acceptedState hn hB hI.sigma.attCount_le hacc
    · exact hB
  -- The metadata of the new block.
  rw [order_metadata] at hm3
  refine nodeOnBlock_metadata (N := blockCount B) hQ hCP hm3 hB₁ hA hDl hT2 hS3l hq hsp3' hbx3
    h143 h153 (congrArg BitVec.toNat (hsv.head 97 (by decide))) hN16 ?_ ?_
  · -- The procedure of the block handler rejected the block.
    intro hax0 f4
    have hrej : Rejects sp.n A B ∧ B₁ = B := by
      rcases hcase with ⟨hax1, -⟩ | ⟨-, hrej, e⟩
      · rw [hax1] at hax0
        exact absurd hax0 (by decide)
      · exact ⟨hrej, e⟩
    obtain ⟨hrej, e₁⟩ := hrej
    rw [e₁] at hm3
    refine nodeOnBlock_none hQ fun g4 f5 hk4 hax4 hdx4 => ?_
    rw [order_none] at hm3
    refine nodeOnBlock_out hQ hm3 hU1 (hra1.trans hUra) hu ((hk4 .rsp (by decide)).trans hsp3')
      (keeps_all _ _) fun g' f' hg' hax' hdx' hsp' => Eventually.done _ ?_
    exact fin_ s1 g' f' m3 B T2 S3 U1 hdf1 hg' hsp' hB hS3l hT2 hU1.length hm3
      (.inl ⟨hax'.trans hax4, hdx'.trans hdx4, rfl, .inr ⟨hck, hrej⟩⟩)
  intro hax1 g5 f5 m5 B₂ S5 hk5 hm5 hS5 hw
  obtain ⟨j, hacc, e₁⟩ :
      ∃ j, Accepts sp.n A B j ∧ B₁ = acceptedState sp.n sp.toParams.δt A B j := by
    rcases hcase with ⟨-, h⟩ | ⟨h0, -⟩
    · exact h
    · exact absurd h0 hax1
  rw [e₁] at hw
  -- The concrete state with the new block, read back.
  have hB₂ : B₂.length = 6310912 := hw.length.trans (e₁ ▸ hB₁)
  have hI₂ : InvNode sp.n B₂ := InvNode_blockAdded (P := sp.toParams) hn hB hI hacc hck hw
  have hF₂ : ∃ i, i < blockCount B₂ ∧ blockRoot B₂ i = rootF B₂ :=
    rootF_blockAdded (P := sp.toParams) hn hB hI.sigma hacc hw hF
  obtain ⟨hl₂, hun₂⟩ := unwritten_blockAdded (P := sp.toParams) hn hB hI.sigma hacc hw
  have hsp5 : g5.get64 .rsp = q := (hk5 .rsp (by decide)).trans hsp3'
  have hbx5 : g5.get64 .rbx = p := (hk5 .rbx (by decide)).trans hbx3
  -- The procedure of `ac_on_block`.
  rw [order_ac] at hm5
  refine nodeOnBlock_ac sp hD hΔl hn hk hcm hcc hQ hAC vp hpre hP₂ hreject hbound₂ hm5 hB₂ hI₂
    hF₂ hA hT2 hS5 hq hsp5 hbx5 ((hk5 .rbp (by decide)).trans hbp3)
    ((hk5 .r12 (by decide)).trans h123) ((hk5 .r13 (by decide)).trans h133)
    ((hk5 .r14 (by decide)).trans h143) ?_
  intro s2 g6 f6 m6 B₃ S6 hdf2 hk6 hB₃ hS6 hm6 hcase6
  rw [hT0] at hcase6
  have hsp6 : g6.get64 .rsp = q := (hk6 .rsp (by decide)).trans hsp5
  have hbx6 : g6.get64 .rbx = p := (hk6 .rbx (by decide)).trans hbx5
  -- The way back when that procedure rejected, and the end of the call.
  rw [order_back] at hm6
  refine nodeOnBlock_back hQ hBR hCP hm6 hB₃ hT2 hS6 hq hsp6 hbx6 ?_ ?_
  · -- The block is added.
    intro hne f7
    rw [order_out] at hm6
    refine nodeOnBlock_out hQ hm6 hU1 (hra1.trans hUra) hu hsp6 (keeps_all _ _)
      fun g' f' hg' hax' hdx' hsp' => Eventually.done _ ?_
    refine fin_ s2 g' f' m6 B₃ T2 S6 U1 (hdf2.trans hdf1) hg' hsp' hB₃ hS6 hT2 hU1.length hm6
      (.inr ⟨hck, j, B₂, hacc, hw, ?_⟩)
    rcases hcase6 with ⟨h0, -⟩ | ⟨hpass, hv, hleft⟩
    · exact absurd h0 hne
    · exact .inr ⟨hpass, hv, B₃, g6.get64 .rax, g6.get64 .rdx, hleft, .inr ⟨hne, hax', hdx', rfl⟩⟩
  · -- The procedure of `ac_on_block` rejected: the concrete state before the call comes back.
    intro h0 g7 f7 m7 B₄ S7 hk7 hax7 hdx7 hm7 hS7 hrs
    have e₃ : B₃ = B₂ := by
      rcases hcase6 with ⟨-, -, e, -⟩ | ⟨-, -, B₅, L, x, hd, -, -, -, hend⟩
      · exact e
      · rcases hend with ⟨-, -, e, -⟩ | ⟨hx0, -, -, hax, -⟩
        · exact e
        · exact absurd (hax.symm.trans h0) hx0
    have hrs' : BlockRestored T2 B₂ B₄ 1 := e₃ ▸ hrs
    have e₄ : B₄ = B :=
      BlockRestored.undo (n := blockCount B) hsv (fun _ _ _ => rfl) hl₂ rfl hun₂ hrs' hB
    rw [e₄, order_out] at hm7
    refine nodeOnBlock_out hQ hm7 hU1 (hra1.trans hUra) hu ((hk7 .rsp (by decide)).trans hsp6)
      (keeps_all _ _) fun g' f' hg' hax' hdx' hsp' => Eventually.done _ ?_
    refine fin_ s2 g' f' m7 B T2 S7 U1 (hdf2.trans hdf1) hg' hsp' hB hS7 hT2 hU1.length hm7
      (.inr ⟨hck, j, B₂, hacc, hw, ?_⟩)
    rcases hcase6 with ⟨-, -, -, hno⟩ | ⟨hpass, hv, hleft⟩
    · exact .inl ⟨hax'.trans hax7, hdx'.trans hdx7, rfl, hno⟩
    · exact .inr ⟨hpass, hv, B₃, g6.get64 .rax, g6.get64 .rdx, hleft,
        .inl ⟨h0, hax'.trans hax7, hdx'.trans hdx7, rfl⟩⟩

end

end GoldilocksAsm
