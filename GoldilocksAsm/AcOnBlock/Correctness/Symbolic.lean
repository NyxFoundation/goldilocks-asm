module

public import GoldilocksAsm.AcOnBlock.Program
public import GoldilocksAsm.AcOnBlock.Executable
public import GoldilocksAsm.Common.Ac.Subroutines.CallFrame
public import GoldilocksAsm.Common.Ac.Subroutines.VoteParts
public import GoldilocksAsm.Common.Ac.Subroutines.Receipt
public import GoldilocksAsm.Common.Ac.Subroutines.StampReadBack
public import GoldilocksAsm.Common.Ac.Subroutines.OptimisticSpec
public import GoldilocksAsm.Common.Ac.Subroutines.TryVoteSpec
import Kraken.X64.Sep

/-! # The execution of `ac_on_block`

`acOnBlock_exec` runs the instructions of the procedure of `ac_on_block` (`acOnBlockCode`,
`AcOnBlock/Program.lean`) in kraken's x86-64 semantics (`step1`), from its entry to the return
address, in any program that has them and the subroutines they call. The proof follows the program:
the start of a call that can vote (`Common/Ac/Subroutines/CallFrame.lean`), the receipt of the
block, the optimistic confirmation and the voting transition (`Common/Ac/Subroutines/`), and the
end of the call. After each subroutine, what it leaves is read as a value (`MovedTo.value`,
`absNodeValue_receipt`, `optimistic_value`, `tryVote_value`), so that what the call leaves is stated
with `acOnBlockStep` (`AcOnBlockLeft`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The receipt of a block writes the kind and the time of the receipt of a block alone. -/
theorem qwordAt_receiptBytes {B : List UInt8} (hB : B.length = 6310912)
    (hc : blockCount B ≤ 16) (r t : BitVec 64) {j : Nat}
    (hj : ∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) :
    qwordAt (receiptBytes B r t) j = qwordAt B j := by
  have hd := indexOf_le hc r
  unfold receiptBytes
  by_cases h16 : indexOf B r = 16
  · rw [ite_eq_left h16]
  · rw [ite_eq_right h16]
    have hd' : indexOf B r < 16 := by omega
    generalize indexOf B r = d at hd' ⊢
    have l1 := length_setQword (B := B) (j := 786889 + 117 * d) 1#64 (by omega)
    unfold receivedBytes
    rw [qwordAt_setQword_ne _ (by rw [l1]; omega) (hj d hd').2,
      qwordAt_setQword_ne _ (by omega) (hj d hd').1]

/-- **What a call of `ac_on_block` that passes its checks leaves**, for the parameters `sp` of the
abstract specification, from the concrete state `B`, at the time `τ` of the slot `σ`, for the
validator `self` with the vote permission `pm` and the root `r` of the block: the concrete state
`B'`, and `rax` and `rdx`. The voting transition gave `x`, and `hd` with it, and left the concrete
state `B₄` and the locks `L` in the lock table. When `x` is 0, the pool of the slot of
`acOnBlockStep` is above its capacity; else `acOnBlockStep` gives the value of `B₄` with the locks
`L`, and a vote, for the root `hd`, exactly when `x` is 2. The call returns 0 in both registers, and
leaves `B`, when `x` is 0 or the locks, each listed once, are more than sixteen; else it stores
these locks in `B₄`, which gives `B'`, and returns `x`, with `hd` in `rdx` after 2 and 0 there after
1. `B₄` differs from `B` only in quadwords a call of the AC can write (`AcWritten`). -/
@[expose] def AcOnBlockLeft (sp : AC.ACParams) (B B' : List UInt8) (σ τ pm r : BitVec 64)
    (self : Fin sp.n) (rax rdx : BitVec 64) : Prop :=
  ∃ (B₄ : List UInt8) (L : List AC.Lock) (x hd : BitVec 64),
    InvNode sp.n B₄ ∧
    (B₄.length = 6310912 ∧ ∀ z, ¬ AcWritten z → qwordAt B₄ z = qwordAt B z) ∧
    ((x = 0#64 ∧ voteCapacity <
        (acOnBlockStep sp (absNodeValue sp.n B) self (decide (pm ≠ 0#64)) τ.toNat σ.toNat
          r.toNat).1.pool.length) ∨
      ∃ e, acOnBlockStep sp (absNodeValue sp.n B) self (decide (pm ≠ 0#64)) τ.toNat σ.toNat
            r.toNat = (({ absNodeValue sp.n B₄ with locks := L } : AbsNodeValue sp.n), e) ∧
        ((x = 1#64 ∧ e = none) ∨ (x = 2#64 ∧ e = some ⟨self, σ.toNat, hd.toNat⟩))) ∧
    ((rax = 0#64 ∧ rdx = 0#64 ∧ B' = B ∧ (x = 0#64 ∨ 16 < L.dedup.length)) ∨
      (x ≠ 0#64 ∧ L.dedup.length ≤ 16 ∧ LocksStored B₄ B' L.dedup ∧ rax = x ∧
        rdx = if x = 2#64 then hd else 0#64))

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The execution of `ac_on_block`**: entered with the time `τ` in `rsi`, the slot `σ` in `rdx`,
the validator `v` in `rcx`, its vote permission `pm` in `r8` and the root `r` of the block in `r9`,
on a concrete state `B` that satisfies the representation invariant and has a block with the root
of `F`, it returns. When the time and the slot do not pass the checks or `v` is not below `n`, it
returns 0 in `rax` and in `rdx` and leaves the concrete state as it was; else it leaves what
`AcOnBlockLeft` says. -/
theorem acOnBlock_exec (sp : AC.ACParams) {Δ : Nat} (hD : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64)
    (hn : sp.n ≤ validatorLimit) (hk : sp.k ≤ lockWindowLimit)
    (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64)
    (hQ : HasAt P (acOnBlockCode Δ sp.k sp.n) b)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic)
    {pre rest : Program} (hpre : pre.length = b + 1 + 9)
    (hP : P = pre ++ (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest))
    (hreject : (".LacOnBlock" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest : Program))
    (hbound : (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest : Program))
    (s : MachineData) (ra : Int64) (B : List UInt8) (p σ τ v pm r : BitVec 64)
    (R : Mem 64 → Prop) (hB : B.length = 6310912) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B)
    (hdi : s.regs.get64 .rdi = p) (hsi : s.regs.get64 .rsi = τ) (hdx : s.regs.get64 .rdx = σ)
    (hcx : s.regs.get64 .rcx = v) (h8 : s.regs.get64 .r8 = pm) (h9 : s.regs.get64 .r9 = r)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve 12144 s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ R)))
    (done : ∀ (st : MachineData) (B' : List UInt8), st.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆
        (Reserve 12144 s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ R))) →
      ((st.regs.rax.toBitVec = 0#64 ∧ st.regs.rdx.toBitVec = 0#64 ∧ B' = B ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
          AcOnBlockLeft sp B B' σ τ pm r ⟨v.toNat, hv⟩ st.regs.rax.toBitVec
            st.regs.rdx.toBitVec)) →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  have parts := vp.shared
  obtain ⟨bi, hBI⟩ := parts.blockIndex
  obtain ⟨bva, hVA⟩ := parts.viableAncestor
  obtain ⟨bde, hDe⟩ := parts.deepest
  obtain ⟨bls, hLSet⟩ := parts.lockSet
  obtain ⟨ban, hAn⟩ := parts.anchor
  obtain ⟨bvd, hVAdd⟩ := parts.viewAdd
  obtain ⟨bvs, hVSeal⟩ := parts.viewSeal
  obtain ⟨bvt, hVT⟩ := parts.viewTally
  obtain ⟨bsu, hVSu⟩ := parts.viewSupporters
  obtain ⟨bvo, hVO⟩ := parts.viewOpponents
  obtain ⟨blt, hLSt⟩ := parts.lockStore
  obtain ⟨bla, hLA⟩ := parts.lockAdd
  obtain ⟨bpc, hPC⟩ := parts.poolCounted
  obtain ⟨bad, hAd⟩ := parts.admitVote
  obtain ⟨bbr, hBR⟩ := parts.blockReceipt
  obtain ⟨buv, hUV⟩ := parts.unvetoed
  obtain ⟨bup, hUp⟩ := parts.updateLatest
  obtain ⟨bj, hBJ⟩ := vp.joined
  obtain ⟨bpv, hBPV⟩ := vp.poolView
  obtain ⟨bdc, hBVD⟩ := vp.viewDeclared
  obtain ⟨bul, hBUL⟩ := vp.unlock
  obtain ⟨bh, hBH⟩ := vp.head
  obtain ⟨bdm, hBDm⟩ := vp.voteDomain
  obtain ⟨bfl, hBFL⟩ := vp.fastLock
  obtain ⟨bop, hBOp⟩ := vp.optimistic
  obtain ⟨btv, hBTV⟩ := vp.tryVote
  obtain ⟨bcs, hBCopy⟩ := vp.copy
  obtain ⟨⟨bcp, hCP⟩, ⟨bas, hAS⟩, ⟨bar, hAR⟩⟩ := hBCopy.acCopy
  have hn64 : sp.n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  have hmem' : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆
      (Reserve (8 * 112 + (11200 + 8 * 6)) s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ R)) := hmem
  obtain ⟨S, T, C, U, w, q, c, u, hS, hT, hC, hU, hUra, hq, hc, hu, hr, hm, join⟩ :=
    cut_frame 112 (by decide) hmem'
  rw [frame_order] at hm
  -- The code of the end of the call, and its labels.
  have hE : ∀ k d, (callEnd ".LacOnBlock")[k]? = some d → P[b + 61 + k]? = some d :=
    hQ.code_of (pre := (acOnBlockCode Δ sp.k sp.n).take 61) (post := []) rfl
  have hOut : P.findIdx? (·.isLabel (".LacOnBlock" ++ "Out")) = some (b + 61 + 13) :=
    hQ.label _ (61 + 13) rfl
  have hLeave : P.findIdx? (·.isLabel (".LacOnBlock" ++ "Leave")) = some (b + 61 + 15) :=
    hQ.label _ (61 + 15) rfl
  have hBack : P.findIdx? (·.isLabel (".LacOnBlock" ++ "Back")) = some (b + 61 + 23) :=
    hQ.label _ (61 + 23) rfl
  -- The return, from the memory of the call.
  have fin_ : ∀ (s1 : MachineData) (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64)
      (B' T' S' C' U' : List UInt8), s1.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs g' →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → B'.length = 6310912 →
      S'.length = 8 * 112 → T'.length = 9464 → C'.length = 1736 → U'.length = 56 →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ (Eq (C'.At c) ⋆
        (Eq (U'.At u) ⋆ R))))) →
      ((g'.get64 .rax = 0#64 ∧ g'.get64 .rdx = 0#64 ∧ B' = B ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat σ.toNat ∧ ∃ hv : v.toNat < sp.n,
          AcOnBlockLeft sp B B' σ τ pm r ⟨v.toNat, hv⟩ (g'.get64 .rax) (g'.get64 .rdx))) →
      post ⟨stateOf s1 g' f' m', ra⟩ := by
    intro s1 g' f' m' B' T' S' C' U' hdf hg' hsp' hB' hS' hT' hC' hU' hm' hcase
    refine done _ B' hdf hg' ?_ hB' ?_ hcase
    · show g'.get64 .rsp = _
      rw [hsp', hr]
      exact (add_qwords u 6 1).symm
    · rw [← frame_order] at hm'
      exact join m' (Eq (B'.At p) ⋆ R) S' T' C' U' hS' hT' hC' hU' hm'
  refine label_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) (hQ.code 0 _ rfl) ?_
  refine callStart_checks (l := ".LacOnBlock") hΔl hk hn64
    (hQ.code_of (pre := [.label "acOnBlock"]) (post := (acOnBlockCode Δ sp.k sp.n).drop 40) rfl)
    hpre hP hreject hbound (hQ.label _ 88 rfl) hm hU hB hr hdi ?_ ?_
  rotate_left
  · -- The call is rejected by its checks.
    intro s1 g1 f1 m1 U1 hdf hk1 hsp1 hU1 hra1 hm1 hno
    show Runs ⟨_, (exe).addrOf (b + 61 + 27)⟩
    refine callEnd_refuse hE hLeave hm1 hU1 (hra1.trans hUra) hsp1 (hk1.mono (by decide))
      fun g' f' hg' hax hdx' hsp' => Eventually.done _ ?_
    refine fin_ s1 g' f' m1 B T S C U1 hdf hg' hsp' hB hS hT hC hU1.length hm1
      (.inl ⟨hax, hdx', rfl, fun h => ?_⟩)
    rcases hno with h1 | h1
    · exact h1 (by rw [hsi, hdx]; exact h.1)
    · rw [hcx] at h1
      exact Nat.not_lt.2 h1 h.2
  intro s1 g1 f1 m1 U1 hdf hk1 hsp1 hU1 hra1 hm1 h12 h13 h14 hdx1 hpass hvn _
  rw [hsi, hdx] at hpass
  rw [hcx] at hvn h12
  rw [h8] at h13
  rw [h9] at h14
  rw [hdx] at hdx1
  have hpass' := hpass
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hpass'
  have hΔ0 : 0 < Δ := Nat.pos_of_ne_zero fun e => by
    rw [e] at hp1 hp2
    omega
  have hmle : (qwordAt B 788679).toNat ≤ σ.toNat := hp3
  have hlim : timeLimit = 2 ^ 62 := rfl
  rw [hlim] at hp4
  have hmul : Δ * (σ.toNat + sp.k + 2) = Δ * σ.toNat + Δ * sp.k + Δ * 2 := by
    rw [Nat.mul_add, Nat.mul_add]
  have hge : σ.toNat + sp.k + 2 ≤ Δ * (σ.toNat + sp.k + 2) := Nat.le_mul_of_pos_left _ hΔ0
  have hbnd : 4 * (Δ * σ.toNat) + 2 * Δ < 2 ^ 64 := by omega
  have hκb : σ.toNat + sp.k < 2 ^ 64 := by omega
  have hs : sigmaQwords = 786774 := rfl
  -- The frame of the call.
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans hdi
  have hsi1 : g1.get64 .rsi = τ := (hk1 .rsi (by decide)).trans hsi
  show Runs ⟨_, (exe).addrOf (b + 40)⟩
  refine callStart_frame (n := sp.n) (K := 110) (u := u)
    (hQ.code_of (pre := (acOnBlockCode Δ sp.k sp.n).take 40)
      (post := (acOnBlockCode Δ sp.k sp.n).drop 50) rfl)
    parts hAS hCP hm1 hB hI hT hC (by rw [hS]) (by rw [hS]; decide) hq hc hu hdi1
    (hsp1.trans (BitVec.add_zero u)) hdx1 hsi1 hmle ?_
  intro g2 f2 m2 B₁ T₁ S₁ C₁ hk2 hbx2 hbp2 h2 hS₁ hT₁ hC₁ hsv hmv hI₁ hTb₁ hLT₁
  have hB₁ := h2.stateLength
  obtain ⟨hv1, -⟩ := hmv.value hn hI hmle
  have hc₁ : blockCount B₁ ≤ 16 := hI₁.sigma.blockCount_le
  have hLl₁ : (lockItems B₁).length ≤ 16 := by
    rw [length_lockItems]
    exact hI₁.lockCount_le
  have hk02 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g2 :=
    (hk1.mono (by decide)).trans (hk2.mono (by decide))
  have h122 : g2.get64 .r12 = v := (hk2 .r12 (by decide)).trans h12
  have h132 : g2.get64 .r13 = pm := (hk2 .r13 (by decide)).trans h13
  have h142 : g2.get64 .r14 = r := (hk2 .r14 (by decide)).trans h14
  -- The receipt of the block.
  show Runs ⟨_, (exe).addrOf (b + 50)⟩
  refine mov_step (hQ.code 50 _ rfl) (reads_reg h142) (mov_step (hQ.code 51 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp2)) ?_)
  refine regs_named fun g3 e3 => ?_
  have hk3 : Keeps [.rdx, .rcx] g2 g3 := by rw [e3]; keeps_set
  have hdx3 : g3.get64 .rdx = r := by rw [e3]; reg_read
  have hcx3 : g3.get64 .rcx = τ := by rw [e3]; reg_read
  clear e3
  refine call_blockReceipt (hQ.code 52 _ rfl) hBR hBI (k := 110) (h2.keeps hk3 (by decide)) hdx3
    hcx3 hc₁ (by rw [hS₁, hS]) fun g4 f4 m4 S4 hk4 h4 hS4 => ?_
  have hS4l : S4.length = 8 * 112 := by rw [hS4.1, hS₁, hS]
  have hI₂ : InvNode sp.n (receiptBytes B₁ r τ) := InvNode_receipt hI₁ hB₁ r τ
  have hv2 := absNodeValue_receipt hn hI₁ hB₁ r τ
  have hq₂ : ∀ j, (∀ i, i < 16 → j ≠ 786889 + 117 * i ∧ j ≠ 786890 + 117 * i) →
      qwordAt (receiptBytes B₁ r τ) j = qwordAt B₁ j :=
    fun j hj => qwordAt_receiptBytes hB₁ hc₁ r τ hj
  generalize receiptBytes B₁ r τ = B₂ at h4 hI₂ hv2 hq₂
  have hB₂ := h4.stateLength
  have hσ₂ : ∀ j, j < sigmaQwords → qwordAt B₂ j = qwordAt B₁ j :=
    fun j hj => hq₂ j fun i hi => by omega
  have hTb₂ : IsTable B₂ T₁ := hTb₁.of_sigma hc₁ hσ₂
  have hc₂ : blockCount B₂ ≤ 16 := hI₂.sigma.blockCount_le
  have hk04 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g4 :=
    hk02.trans ((hk3.mono (by decide)).trans (hk4.mono (by decide)))
  have hk24 : Keeps lockRegs g2 g4 := (hk3.mono (by decide)).trans (hk4.mono (by decide))
  have hbx4 : g4.get64 .rbx = σ := (hk24 .rbx (by decide)).trans hbx2
  have hbp4 : g4.get64 .rbp = τ := (hk24 .rbp (by decide)).trans hbp2
  -- The optimistic confirmation.
  refine mov_step (hQ.code 53 _ rfl) (reads_reg hbx4) (mov_step (hQ.code 54 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp4)) ?_)
  refine regs_named fun g5 e5 => ?_
  have hk5 : Keeps [.rdx, .rcx] g4 g5 := by rw [e5]; keeps_set
  have hdx5 : g5.get64 .rdx = σ := by rw [e5]; reg_read
  have hcx5 : g5.get64 .rcx = τ := by rw [e5]; reg_read
  clear e5
  refine call_optimistic Δ sp.n sp.committeeSize sp.k sp.c sp.optimistic hΔl hn64 hcm hcc
    (hQ.code 55 _ rfl) hBOp hBJ hBI hUV hVA hDe hLSet hBUL hVO hVT hBFL hLA hUp (k := 80)
    (h4.keeps hk5 (by decide)) hTb₂ hI₂.sigma.parentsFirst hc₂ (hI₂.pools 1 (by decide)).1
    hLT₁ (by omega) hdx5 hcx5 hbnd hκb (by rw [hS4l])
    fun g6 f6 m6 B₃ T₃ S6 hk6 h6 hS6 hleft => ?_
  have hS6l : S6.length = 8 * 112 := by rw [hS6.1, hS4l]
  obtain ⟨L₃, hLT₃, hL₃l, hv3⟩ := optimistic_value sp hD hn hI₂ hB₂ hLT₁ hleft
  have hI₃ : InvNode sp.n B₃ := hleft.inv hI₂ hB₂
  obtain ⟨-, hq₃⟩ := hleft.state hB₂
  obtain ⟨hT₃l, hqT₃⟩ := hleft.tables
  have hB₃ := h6.stateLength
  have hσ₃ : ∀ j, j < sigmaQwords → qwordAt B₃ j = qwordAt B₂ j :=
    fun j hj => hq₃ j (by omega)
  have hTb₃ : IsTable B₃ T₃ := (hTb₂.of_sigma hc₂ hσ₃).of_same fun j hj => hqT₃ j (by omega)
  have hc₃ : blockCount B₃ ≤ 16 := hI₃.sigma.blockCount_le
  have hσall : ∀ j, j < sigmaQwords → qwordAt B₃ j = qwordAt B j := fun j hj =>
    (hσ₃ j hj).trans ((hσ₂ j hj).trans (hmv.before j (by omega)))
  have hF₃ : ∃ i, i < blockCount B₃ ∧ blockRoot B₃ i = rootF B₃ := by
    obtain ⟨i, hi, hroot⟩ := hF
    refine ⟨i, by rw [blockCount_of_sigma hσall]; exact hi, ?_⟩
    rw [blockRoot_of_sigma hσall (Nat.lt_of_lt_of_le hi hI.sigma.blockCount_le), hroot]
    unfold rootF
    rw [hσall (attQwords + 1) (by decide)]
  have hσ' : σ.toNat = currentSlot B₃ := by
    show σ.toNat = (qwordAt B₃ 788679).toNat
    rw [hq₃ 788679 (by decide), hq₂ 788679 (fun i hi => by omega), hmv.current]
  have hdecl₃ : ∀ a, a < blockCount B₃ → (qwordAt B₃ (786824 + 117 * a)).toNat ≤ 16 :=
    fun a ha => by
      have h := (hI₃.declared a ha).1
      have e : metaAt a + metaDeclAt = 786824 + 117 * a := by
        show 786774 + 117 * a + 50 = _
        omega
      rw [e] at h
      exact h
  have hk06 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g6 :=
    hk04.trans ((hk5.mono (by decide)).trans (hk6.mono (by decide)))
  have hk46 : Keeps lockRegs g4 g6 := (hk5.mono (by decide)).trans hk6
  have hbx6 : g6.get64 .rbx = σ := (hk46 .rbx (by decide)).trans hbx4
  have hbp6 : g6.get64 .rbp = τ := (hk46 .rbp (by decide)).trans hbp4
  have h126 : g6.get64 .r12 = v :=
    (hk46 .r12 (by decide)).trans ((hk24 .r12 (by decide)).trans h122)
  have h136 : g6.get64 .r13 = pm :=
    (hk46 .r13 (by decide)).trans ((hk24 .r13 (by decide)).trans h132)
  -- The voting transition.
  refine mov_step (hQ.code 56 _ rfl) (reads_reg hbx6) (mov_step (hQ.code 57 _ rfl)
    (reads_reg (v := τ) ((get64_set64_ne _ _ (by decide)).trans hbp6))
    (mov_step (hQ.code 58 _ rfl) (reads_reg (v := v) ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans h126)))
      (mov_step (hQ.code 59 _ rfl) (reads_reg (v := pm) ((get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h136))))
        ?_)))
  refine regs_named fun g7 e7 => ?_
  have hk7 : Keeps [.rdx, .rcx, .r8, .r9] g6 g7 := by rw [e7]; keeps_set
  have hdx7 : g7.get64 .rdx = σ := by rw [e7]; reg_read
  have hcx7 : g7.get64 .rcx = τ := by rw [e7]; reg_read
  have h87 : g7.get64 .r8 = v := by rw [e7]; reg_read
  have h97 : g7.get64 .r9 = pm := by rw [e7]; reg_read
  clear e7
  refine call_tryVote Δ sp.n sp.committeeSize sp.k sp.c sp.optimistic hΔl hn64 hcm hcc
    (hQ.code 60 _ rfl) hBTV hBJ hBPV hBI hVAdd hBVD hPC hVSeal hBUL hVA hVO hVT hAn hDe hLSet
    hBDm hBH hVSu hAd hBOp hUV hBFL hLA hUp (k := 0) (h6.keeps hk7 (by decide)) hTb₃
    hI₃.sigma.parentsFirst hc₃ (hI₃.pools 0 (by decide)).1 (hI₃.pools 1 (by decide)).1 hdecl₃
    hLT₃ (by omega) hdx7 hcx7 h87 h97 hbnd hκb (by rw [hS6l])
    fun g8 f8 m8 B₄ T₄ S8 hk8 h8' hS8 hleft₄ => ?_
  have hS8l : S8.length = 8 * 112 := by rw [hS8.1, hS6l]
  obtain ⟨hI₄, hB₄l, hq₄, L₄, hLT₄, hL₄l, hcase⟩ :=
    tryVote_value sp hD hn hI₃ hB₃ hF₃ hσ' hbnd hvn hleft₄
  have hB₄ := h8'.stateLength
  -- What the subroutines left, as the value of `acOnBlockStep`.
  have e2 : ({ absNodeValue sp.n B₂ with locks := lockItems B₁ } : AbsNodeValue sp.n) =
      absNodeValue sp.n B₂ := by
    rw [hv2]
    rfl
  have hstep : acOnBlockStep sp (absNodeValue sp.n B) ⟨v.toNat, hvn⟩ (decide (pm ≠ 0#64))
      τ.toNat σ.toNat r.toNat =
      tryVoteValue sp ({ absNodeValue sp.n B₃ with locks := L₃ } : AbsNodeValue sp.n)
        ⟨v.toNat, hvn⟩ (decide (pm ≠ 0#64)) τ.toNat σ.toNat := by
    unfold acOnBlockStep
    rw [hv3, e2, hv2, hv1]
  rw [← hstep] at hcase
  -- The call wrote only what a call of the AC can write.
  have hW : ∀ x, ¬ AcWritten x → qwordAt B₄ x = qwordAt B x :=
    unwritten_of_before (hB₄.trans hB.symm) hB fun x hx hst =>
      (hq₄ x (by omega)).trans ((hq₃ x (by omega)).trans ((hq₂ x hst).trans (hmv.before x hx)))
  have hk08 : Keeps (savedRegs ++ .rsp :: .rsi :: lockRegs) s.regs g8 :=
    hk06.trans ((hk7.mono (by decide)).trans (hk8.mono (by decide)))
  -- The end of the call.
  show Runs ⟨_, (exe).addrOf (b + 61)⟩
  refine callEnd_exec (K := 110) hE hOut hLeave hBack hLSt hAR hCP h8' (by rw [hS8l]) hC₁
    hq hc hu hB hsv hW hLT₄ (by omega) hU1 (hra1.trans hUra) hk08 rfl rfl
    fun g' f' m' B' T' S' hg' hsp' hm' hT' hS' hres => Eventually.done _ ?_
  have hB' : B'.length = 6310912 := by
    rcases hres with ⟨-, -, e, -⟩ | ⟨-, -, hst, -⟩
    · rw [e]; exact hB
    · exact hst.length.trans hB₄
  refine fin_ s1 g' f' m' B' T' S' C₁ U1 hdf hg' hsp' hB' (hS'.trans hS8l)
    (hT'.trans (hleft₄.1.trans (hT₃l.trans hT₁))) hC₁ hU1.length hm'
    (.inr ⟨hpass, hvn, B₄, L₄, g8.get64 .rax, g8.get64 .rdx, hI₄, ⟨hB₄, hW⟩, hcase, hres⟩)

end

end GoldilocksAsm
