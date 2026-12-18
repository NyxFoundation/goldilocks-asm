module

public import GoldilocksAsm.MkBlock.Correctness.Parts
public import GoldilocksAsm.Common.Ac.Subroutines.Parts
public import GoldilocksAsm.Common.Ac.Subroutines.SlotStart
public import GoldilocksAsm.Common.Machine.SavedRegisters
public import GoldilocksAsm.Common.Machine.StackFrame
import Kraken.X64.Sep

/-! # The execution of the procedure of the block of a proposal

`mkBlock_exec` runs the instructions of the procedure (`mkBlockCode`, `MkBlock/Program.lean`) in
kraken's x86-64 semantics (`step1`), from its entry to the return address, in any program that has
them and the subroutines they call. The proof follows the program: the checks, the search for the
parent, and the loops of `MkBlock/Correctness/Parts.lean`. Nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

-- The labels of the program are looked up directive by directive.
set_option maxRecDepth 100000
-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-- The concrete state first, then the stack, the table, the block and the argument on the stack,
from the order with the saved registers first. -/
private theorem to_state (S T U V B W X : Mem 64 → Prop) :
    (U ⋆ (S ⋆ (T ⋆ (V ⋆ (B ⋆ (W ⋆ X)))))) = B ⋆ (S ⋆ (T ⋆ (W ⋆ (V ⋆ (U ⋆ X))))) := by ac_rfl

/-- The argument on the stack first. -/
private theorem to_arg (S T V B W X : Mem 64 → Prop) :
    (B ⋆ (S ⋆ (W ⋆ (T ⋆ (V ⋆ X))))) = V ⋆ (B ⋆ (S ⋆ (W ⋆ (T ⋆ X)))) := by ac_rfl

/-- **What a call returns**, for the time `t`, the slot `σ`, the proposer `v`, the root `h` of the
parent and the digest `d`: 0, with the concrete state and the block as they were, when the call is
rejected, and else 1, with the current slot moved and the block written. -/
@[expose] def MkBlockOutcome (Δ κ n : Nat) (B B' W W' : List UInt8) (t σ v h d rax : BitVec 64) :
    Prop :=
  (rax = 0#64 ∧ B' = B ∧ W' = W ∧
    (¬ SlotPasses Δ κ (qwordAt B acAt).toNat t.toNat σ.toNat ∨ n ≤ v.toNat ∨ indexOf B h = 16 ∨
      (indexOf B h < blockCount B ∧
        ∃ x, TakenSet B (indexOf B h) x ∧ 8 < (pick x (attCount B)).length))) ∨
  (rax = 1#64 ∧ SlotPasses Δ κ (qwordAt B acAt).toNat t.toNat σ.toNat ∧ v.toNat < n ∧
    indexOf B h < blockCount B ∧ MovedTo B B' σ ∧
      ∃ x, TakenSet B (indexOf B h) x ∧ (pick x (attCount B)).length ≤ 8 ∧
        BlockOut B W' d h σ v x)

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- The end of the procedure, from `.LmkBlockChosen` on when the block can carry the attestations:
the current slot moves and the block is written. -/
private theorem write_run {Δ κ n : Nat} (hQ : HasAt P (mkBlockCode Δ κ n) b) {bs bc : Nat}
    (hA : HasAt P advanceSlotSubroutine bs) (hC : HasAt P quadwordCopy bc) {s : MachineData}
    {g : Reg64s} {f : StatusFlags} {m : Mem 64} {B S T V W : List UInt8} {p w q o va : BitVec 64}
    {X : Mem 64 → Prop}
    (h0 : StateSetup p w (Eq (T.At q) ⋆ (Eq (W.At o) ⋆ (Eq (V.At va) ⋆ X))) g m B S 2)
    (hS : S.length = 16) (hW : W.length = 432) (hV : V.length = 8) (hVo : qwordAt V 0 = o)
    (hva : w + BitVec.ofNat 64 (8 * 2) + 224#64 = va) (hac : attCount B ≤ 16)
    {d h σ v x : BitVec 64} {φ : Nat → Prop} (hx : Bits x fun a => a < attCount B ∧ φ a)
    (hcp : x.cpop.toNat = (pick x (attCount B)).length) (hl : (pick x (attCount B)).length ≤ 8)
    (hle : (qwordAt B 788679).toNat ≤ σ.toNat) (hbx : g.get64 .rbx = σ) (h12 : g.get64 .r12 = v)
    (h13 : g.get64 .r13 = h) (h14 : g.get64 .r14 = d) (h15 : g.get64 .r15 = x)
    (done : ∀ g' f' m' B' S' W', Keeps lockRegs g g' →
      StateSetup p w (Eq (T.At q) ⋆ (Eq (W'.At o) ⋆ (Eq (V.At va) ⋆ X))) g' m' B' S' 2 →
      S'.length = 16 → W'.length = 432 → MovedTo B B' σ → BlockOut B W' d h σ v x →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 133)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 97)⟩ := by
  refine mov_step (hQ.code 97 _ rfl) (reads_reg hbx) (call_state _ (hQ.code 98 _ rfl)
    (hA.label _ 0 rfl) (h0.keeps (l := [.rdx]) (by keeps_set) (by decide)) (k := 1) (by omega)
    fun m1 S1 h1 hS1 hra1 => ?_)
  have hS1l : S1.length = 16 := hS1.1.trans hS
  refine advanceSlot_state hA h1 (σ := σ) ((get64_set64_ne _ _ (by decide)).trans
    (get64_set64_self _ _ _)) hle (by omega) hra1 fun g2 f2 m2 B' hg2 h2 hmv => ?_
  have hmv' : MovedTo B B' σ := hmv
  have hB := h0.stateLength
  have hB' := h2.stateLength
  have hq : ∀ j, j < 788679 → qwordAt B' j = qwordAt B j := hmv'.before
  have hacount : attCount B = (qwordAt B 0).toNat := rfl
  have hatt : ∀ i, i < 16 → attItem B' i = attItem B i := fun i hi =>
    itemAt_congr fun t ht => hq _ (by omega)
  have hg02 : Keeps lockRegs g g2 :=
    ((((Keeps.refl (.rsp :: lockRegs) g).set (r := .rdx) (by decide) _).set (r := .rsp)
      (by decide) _).trans (hg2.mono (by decide))).restore (h2.rsp.trans h0.rsp.symm)
  have hm2 := h2.mem
  rw [sep_comm_l (Eq (T.At q))] at hm2
  -- From here on the block comes right after the stack.
  have h3 : StateSetup p w (Eq (W.At o) ⋆ (Eq (T.At q) ⋆ (Eq (V.At va) ⋆ X))) g2 m2 B' S1 2 :=
    { h2 with mem := hm2 }
  have rdArg : ∀ {g' : Reg64s} {m' : Mem 64} {B'' S' W' : List UInt8},
      (m' =⋆ Eq (B''.At p) ⋆ (Eq (S'.At w) ⋆ (Eq (W'.At o) ⋆ (Eq (T.At q) ⋆
        (Eq (V.At va) ⋆ X))))) → g'.get64 .rsp = w + BitVec.ofNat 64 (8 * 2) →
      Reads g' m' (.regOrMem (.mem (at_ .rsp 224))) o := fun hm' hsp => by
    rw [to_arg] at hm'
    exact reads_mem 0 hm' (by omega) (by omega)
      (by
        rw [hsp, show (224 : Int64).toBitVec = 224#64 from rfl, hva]
        exact (BitVec.add_zero va).symm)
      hVo
  refine mov_step (hQ.code 99 _ rfl) (rdArg hm2 h2.rsp) ?_
  have hg03 := hg02.set (r := .r9) (by decide) o
  have h4 := h3.keeps (l := [.r9]) (g' := g2.set64 .r9 o) (by keeps_set) (by decide)
  have h94 := get64_set64_self g2 .r9 o
  generalize g2.set64 .r9 o = g4 at hg03 h4 h94 ⊢
  have hmW := h4.mem
  rw [third_first] at hmW
  have hbx4 := (hg03 .rbx (by decide)).trans hbx
  have h124 := (hg03 .r12 (by decide)).trans h12
  have h134 := (hg03 .r13 (by decide)).trans h13
  have h144 := (hg03 .r14 (by decide)).trans h14
  have h154 := (hg03 .r15 (by decide)).trans h15
  have ad : ∀ {g' : Reg64s} {d : Int64} (j : Nat), g'.get64 .r9 = o →
      d.toBitVec = BitVec.ofNat 64 (8 * j) →
      g'.get64 .r9 + d.toBitVec = o + BitVec.ofNat 64 (8 * j) := fun j h hd => addr_of h hd
  have l1 := (length_setQword (B := W) (j := 0) d (by omega)).trans hW
  refine store_step 0 (hQ.code 100 _ rfl) hmW (by omega) (by omega) (ad 0 h94 rfl) h144
    fun m5 hm5 => ?_
  have ne : ∀ {r a : Reg64} (v : BitVec 64), a ≠ r → (g4.set64 r v).get64 a = g4.get64 a :=
    fun v h => get64_set64_ne _ _ h
  have l2 := (length_setQword (j := 1) 1#64 (by omega)).trans l1
  refine const_step (hQ.code 101 _ rfl) (c := 1#64) rfl (store_step 1 (hQ.code 102 _ rfl) hm5
    (by omega) (by omega) (ad 1 ((ne _ (by decide)).trans h94) rfl) (get64_set64_self _ _ _)
    fun m6 hm6 => ?_)
  have l3 := (length_setQword (j := 2) h (by omega)).trans l2
  refine store_step 2 (hQ.code 103 _ rfl) hm6 (by omega) (by omega)
    (ad 2 ((ne _ (by decide)).trans h94) rfl) ((ne _ (by decide)).trans h134) fun m7 hm7 => ?_
  have l4 := (length_setQword (j := 3) σ (by omega)).trans l3
  refine store_step 3 (hQ.code 104 _ rfl) hm7 (by omega) (by omega)
    (ad 3 ((ne _ (by decide)).trans h94) rfl) ((ne _ (by decide)).trans hbx4) fun m8 hm8 => ?_
  have l5 := (length_setQword (j := 4) v (by omega)).trans l4
  refine store_step 4 (hQ.code 105 _ rfl) hm8 (by omega) (by omega)
    (ad 4 ((ne _ (by decide)).trans h94) rfl) ((ne _ (by decide)).trans h124) fun m9 hm9 => ?_
  have l6 := (length_setQword (j := 5) x.cpop (by omega)).trans l5
  refine popcnt_step (hQ.code 106 _ rfl) (x := x) ((ne _ (by decide)).trans h154) fun f =>
    store_step 5 (hQ.code 107 _ rfl) hm9 (by omega) (by omega)
    (ad 5 ((get64_set64_ne _ _ (by decide)).trans ((ne _ (by decide)).trans h94)) rfl)
    (get64_set64_self _ _ _) fun m10 hm10 => ?_
  generalize hW1 : setQword (setQword (setQword (setQword (setQword (setQword W 0 d) 1 1#64) 2 h) 3
    σ) 4 v) 5 x.cpop = W1 at hm10 l6
  have hh : qwordAt W1 0 = d ∧ qwordAt W1 1 = 1#64 ∧ qwordAt W1 2 = h ∧ qwordAt W1 3 = σ ∧
      qwordAt W1 4 = v ∧ qwordAt W1 5 = x.cpop := by
    rw [← hW1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      repeat first
        | rw [qwordAt_setQword_self _ (by omega)]
        | rw [qwordAt_setQword_ne _ (by omega) (by omega)]
  have hg5 : Keeps [.rax] g4 ((g4.set64 .rax 1#64).set64 .rax x.cpop) := by keeps_set
  rw [← third_first] at hm10
  have h5 : StateSetup p w (Eq (W1.At o) ⋆ (Eq (T.At q) ⋆ (Eq (V.At va) ⋆ X)))
      ((g4.set64 .rax 1#64).set64 .rax x.cpop) m10 B' S1 2 :=
    StateSetup.keeps { h4 with mem := hm10 } hg5 (by decide)
  have hg05 := hg03.trans (hg5.mono (by decide))
  generalize (g4.set64 .rax 1#64).set64 .rax x.cpop = g5 at hg5 h5 hg05 ⊢
  have h95 := (hg5 .r9 (by decide)).trans h94
  refine add_const_step (hQ.code 108 _ rfl) (w := o + BitVec.ofNat 64 (8 * (6 + 6 * 0)))
    (by rw [h95]; rfl) fun f => lea_step (hQ.code 109 _ rfl)
    (v := p + BitVec.ofNat 64 (8 * (1 + 6 * 0)))
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h5.rdi) rfl)
    (const_step (hQ.code 110 _ rfl) (c := 1#64 <<< 0) rfl ?_)
  refine items_run hQ hC (h5.keeps (l := [.r9, .r8, .rdx]) (by keeps_set) (by decide)) l6 hac hx hl
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hg05 .r15 (by decide)).trans h15))))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))) (get64_set64_self _ _ _) (by omega)
    fun g6 f6 m11 S2 W2 hg6 h6 hS2 h96 hM => ?_
  have hg06 : Keeps lockRegs g g6 := (((hg05.set (by decide) _).set (by decide) _).set (by decide)
    _).trans (hg6.mono (by decide))
  refine label_step (hQ.code 123 _ rfl) (mov_step (hQ.code 124 _ rfl) (rdArg h6.mem h6.rsp)
    (add_const_step (hQ.code 125 _ rfl) (w := o + BitVec.ofNat 64 (8 * 54))
      (by rw [get64_set64_self]; rfl) fun f => clear_step (hQ.code 126 _ rfl) fun f => ?_))
  refine zero_run hQ (h6.keeps (l := [.rcx, .rax]) (by keeps_set) (by decide)) hM.length
    (i := 6 + 6 * (pick x (attCount B)).length) (by omega) (get64_set64_self _ _ _)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans h96))) fun g7 f7 m12 W3 hg7 h7 hW3 hsame => ?_
  have hm7 := h7.mem
  rw [sep_comm_l (Eq (W3.At o))] at hm7
  refine done _ _ _ B' S2 W3 ((((hg06.set (by decide) _).set (by decide) _).set (by decide)
    _).trans (hg7.mono (by decide))) { h7 with mem := hm7 } (hS2.trans hS1l) hW3 hmv'
    ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hsame _ (by omega), hM.head _ (by omega)]; exact hh.1
  · rw [hsame _ (by omega), hM.head _ (by omega)]; exact hh.2.1
  · rw [hsame _ (by omega), hM.head _ (by omega)]; exact hh.2.2.1
  · rw [hsame _ (by omega), hM.head _ (by omega)]; exact hh.2.2.2.1
  · rw [hsame _ (by omega), hM.head _ (by omega)]; exact hh.2.2.2.2.1
  · rw [hsame _ (by omega), hM.head _ (by omega), hh.2.2.2.2.2]; exact hcp
  · have hi : (pick x (attCount B))[j] < attCount B :=
      List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hj)).1
    rw [← hatt _ (by omega), ← hM.items j hj]
    exact itemAt_congr fun t ht => hsame _ (by omega)

set_option maxHeartbeats 1000000 in
/-- **The execution of the procedure of the block of a proposal**: entered with the arguments in
`rsi`, `rdx`, `rcx`, `r8` and `r9` and the pointer `o` to the block on the stack, it returns what
`MkBlockOutcome` says. -/
theorem mkBlock_exec {Δ κ n : Nat} (hΔl : Δ < 2 ^ 64) (hκ : κ ≤ lockWindowLimit) (hn : n < 2 ^ 64)
    (hQ : HasAt P (mkBlockCode Δ κ n) b) (parts : AcParts P) (hC : ∃ b, HasAt P attCarried b)
    (hY : ∃ b, HasAt P quadwordCopy b) {pre rest : Program} (hpre : pre.length = b + 10)
    (hP : P = pre ++ (slotCheck Δ κ ".LmkBlockRefuse" ++ rest))
    (hreject : ".LmkBlockRefuse" ∈
      Kraken.Program.labels (slotCheck Δ κ ".LmkBlockRefuse" ++ rest : Program))
    (hbound : (slotCheck Δ κ ".LmkBlockRefuse" ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ κ ".LmkBlockRefuse" ++ rest : Program))
    (s : MachineData) (ra : Int64) (B W : List UInt8) (p o : BitVec 64) (R : Mem 64 → Prop)
    (hB : B.length = 6310912) (hW : W.length = 432) (hI : InvNode n B)
    (hdi : s.regs.rdi.toBitVec = p)
    (hmem : s.dmem =⋆ RetCell ra s.regs.rsp.toBitVec ⋆ (Reserve 232 s.regs.rsp.toBitVec ⋆
      (StackArg o s.regs.rsp.toBitVec ⋆ (Eq (B.At p) ⋆ (Eq (W.At o) ⋆ R)))))
    (done : ∀ (st : MachineData) (B' W' : List UInt8), st.df = s.df →
      Keeps (.rsp :: .rsi :: lockRegs) s.regs st.regs →
      st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8 → B'.length = 6310912 → W'.length = 432 →
      (st.dmem =⋆ Owned 8 s.regs.rsp.toBitVec ⋆ (Reserve 232 s.regs.rsp.toBitVec ⋆
        (StackArg o s.regs.rsp.toBitVec ⋆ (Eq (B'.At p) ⋆ (Eq (W'.At o) ⋆ R))))) →
      MkBlockOutcome Δ κ n B B' W W' s.regs.rsi.toBitVec s.regs.rdx.toBitVec s.regs.rcx.toBitVec
        s.regs.r8.toBitVec s.regs.r9.toBitVec st.regs.rax.toBitVec →
      post ⟨st, ra⟩) :
    Runs ⟨s, (exe).addrOf b⟩ := by
  obtain ⟨⟨bi, hBI⟩, ⟨bt, hBT⟩, -, -, ⟨bs, hBS⟩, -, -, -⟩ := parts
  obtain ⟨bc, hBC⟩ := hC
  obtain ⟨by_, hBY⟩ := hY
  obtain ⟨S, T, U, hS, hT, hU, hUra, hm⟩ := cut_stack 16 168 6 (by decide) hmem
  generalize hsp : s.regs.rsp.toBitVec = r at hmem hm done
  generalize hw : r - BitVec.ofNat 64 (16 + (168 + 8 * 6)) = w at hm
  generalize hu : r - BitVec.ofNat 64 (8 * 6) = u at hm
  generalize hq : w + BitVec.ofNat 64 16 = q at hm
  have hru : r = u + BitVec.ofNat 64 (8 * 6) := by rw [← hu]; exact (BitVec.sub_add_cancel _ _).symm
  have huq : u = q + BitVec.ofNat 64 168 := by
    have hrw : r = w + BitVec.ofNat 64 (16 + (168 + 8 * 6)) := by
      rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
    rw [← hu, ← hq, hrw, show 16 + (168 + 8 * 6) = 16 + 168 + 8 * 6 from rfl, BitVec.ofNat_add,
      BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have hva : w + BitVec.ofNat 64 (8 * 2) + 224#64 = r + 8#64 := by
    rw [show w + BitVec.ofNat 64 (8 * 2) = q from hq, hru, huq, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have hVl : (Int.toBytes 8 o.toInt).length = 8 := Int.toBytes_length _ _
  have hVo := qwordAt_toBytes o
  unfold StackArg at hm done
  generalize Int.toBytes 8 o.toInt = V at hm done hVl hVo
  rw [saved_first] at hm
  generalize hσ : s.regs.rdx.toBitVec = σ at done
  generalize hτ : s.regs.rsi.toBitVec = τ at done
  generalize hv : s.regs.rcx.toBitVec = v at done
  generalize hh : s.regs.r8.toBitVec = h at done
  generalize hd : s.regs.r9.toBitVec = d at done
  let l' : List Reg64 := savedRegs ++ .rsp :: .rsi :: lockRegs
  refine label_step (s := s) (g := s.regs) (f := s.status) (m := s.dmem) (hQ.code 0 _ rfl)
    (push_saved (hQ.code 1 _ rfl) (hQ.code 2 _ rfl) (hQ.code 3 _ rfl) (hQ.code 4 _ rfl)
      (hQ.code 5 _ rfl) (hQ.code 6 _ rfl) hm hU (hsp.trans hru)
      fun g0 m0 U0 hg0 hsp0 hU0 hra0 hm0 => ?_)
  rw [hUra] at hra0
  -- From `.LmkBlockLeave` on: the saved registers are back, and the call returns.
  have leave_ : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' T' W' : List UInt8), s1.df = s.df → Keeps l' s.regs g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → B'.length = 6310912 → S'.length = 16 →
      T'.length = 168 → W'.length = 432 →
      (m1 =⋆ Eq (B'.At p) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (W'.At o) ⋆
        (Eq (V.At (r + 8#64)) ⋆ (Eq (U0.At u) ⋆ R)))))) →
      MkBlockOutcome Δ κ n B B' W W' τ σ v h d (g1.get64 .rax) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 136)⟩ := by
    intro s1 g1 f1 m1 B' S' T' W' hdf hg1 hsp1 hB' hS' hT' hW' hm1 hout
    rw [← to_state] at hm1
    refine label_step (hQ.code 136 _ rfl) (pop_saved (hQ.code 137 _ rfl) (hQ.code 138 _ rfl)
      (hQ.code 139 _ rfl) (hQ.code 140 _ rfl) (hQ.code 141 _ rfl) (hQ.code 142 _ rfl)
      (hQ.code 143 _ rfl) hm1 hU0 hra0 hsp1 hg1 fun g2 hg2 hsame hsp2 => Eventually.done _ ?_)
    refine done _ B' W' hdf hg2 ?_ hB' hW' ?_ ?_
    · refine hsp2.trans ?_
      rw [hru]; exact (add_qwords u 6 1).symm
    · rw [← saved_first] at hm1
      rw [← hq, ← hw, ← hu] at hm1
      exact join_stack (lo := 16) (t := 168) (j := 6) (by decide) hS' hT' hU0.length hm1
    · have e : g2.rax.toBitVec = g1.get64 .rax := hsame .rax (by decide)
      show MkBlockOutcome _ _ _ _ _ _ _ _ _ _ _ _ g2.rax.toBitVec
      rw [e]; exact hout
  -- From `.LmkBlockRefuse` on.
  have refuse : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (S' T' : List UInt8), s1.df = s.df → Keeps l' s.regs g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → S'.length = 16 → T'.length = 168 →
      (m1 =⋆ Eq (B.At p) ⋆ (Eq (S'.At w) ⋆ (Eq (T'.At q) ⋆ (Eq (W.At o) ⋆
        (Eq (V.At (r + 8#64)) ⋆ (Eq (U0.At u) ⋆ R)))))) →
      (¬ SlotPasses Δ κ (qwordAt B acAt).toNat τ.toNat σ.toNat ∨ n ≤ v.toNat ∨ indexOf B h = 16 ∨
        (indexOf B h < blockCount B ∧
          ∃ x, TakenSet B (indexOf B h) x ∧ 8 < (pick x (attCount B)).length)) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 146)⟩ := by
    intro s1 g1 f1 m1 S' T' hdf hg1 hsp1 hS' hT' hm1 hwhy
    refine label_step (hQ.code 146 _ rfl) (clear_step (hQ.code 147 _ rfl) fun f =>
      jump_step _ (hQ.code 148 _ rfl) (hQ.label _ 136 rfl) ?_)
    exact leave_ s1 _ _ _ B S' T' W hdf (hg1.set (by decide) _)
      ((get64_set64_ne _ _ (by decide)).trans hsp1) hB hS' hT' hW hm1
      (.inl ⟨get64_set64_self _ _ _, rfl, rfl, hwhy⟩)
  have hmB := hm0
  rw [to_state] at hmB
  refine mov_step (hQ.code 7 _ rfl) (reads_reg (v := v) ((hg0 .rcx (by decide)).trans hv))
    (mov_step (hQ.code 8 _ rfl) (reads_reg (v := h) ((get64_set64_ne _ _ (by decide)).trans
      ((hg0 .r8 (by decide)).trans hh))) (mov_step (hQ.code 9 _ rfl) (reads_reg (v := d)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hg0 .r9 (by decide)).trans hd)))) ?_))
  have hg1 : Keeps [.r12, .r13, .r14] g0 (((g0.set64 .r12 v).set64 .r13 h).set64 .r14 d) := by
    keeps_set
  have h121 : (((g0.set64 .r12 v).set64 .r13 h).set64 .r14 d).get64 .r12 = v :=
    (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))
  have h131 : (((g0.set64 .r12 v).set64 .r13 h).set64 .r14 d).get64 .r13 = h :=
    (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
  have h141 := get64_set64_self ((g0.set64 .r12 v).set64 .r13 h) .r14 d
  generalize ((g0.set64 .r12 v).set64 .r13 h).set64 .r14 d = g1 at hg1 h121 h131 h141 ⊢
  have hg01 : Keeps l' s.regs g1 := (hg0.mono (by decide)).trans (hg1.mono (by decide))
  have hsp1 := (hg1 .rsp (by decide)).trans hsp0
  have hdi1 : g1.get64 .rdi = p := (hg1 .rdi (by decide)).trans ((hg0 .rdi (by decide)).trans hdi)
  have hsi1 : g1.get64 .rsi = τ := (hg1 .rsi (by decide)).trans ((hg0 .rsi (by decide)).trans hτ)
  have hdx1 : g1.get64 .rdx = σ := (hg1 .rdx (by decide)).trans ((hg0 .rdx (by decide)).trans hσ)
  have hacAt : acAt = 788679 := rfl
  show Runs ⟨_, (exe).addrOf (b + 10)⟩
  rw [← hpre]
  refine slot_run hP hreject hbound (hQ.label _ 146 rfl) hΔl hκ (stateOf s g1 s.status m0) B p _
    (by omega) (by omega) hdi1 hmB (fun s2 hk2 hdx2 hpass => ?_) fun s2 hk2 hno => ?_
  rotate_left
  · have hg2 : Keeps [.rax, .rcx, .rdx, .r8] g1 s2.regs := slot_keeps hk2
    have hno' : ¬ SlotPasses Δ κ (qwordAt B acAt).toNat τ.toNat σ.toNat := by
      rw [← hsi1, ← hdx1]; exact hno
    exact refuse s2 s2.regs s2.status s2.dmem S T hk2.2.2.1 (hg01.trans (hg2.mono (by decide)))
      ((hg2 .rsp (by decide)).trans hsp1) hS hT (by rw [hk2.2.2.2.1]; exact hmB) (.inl hno')
  have hg2 : Keeps [.rax, .rcx, .rdx, .r8] g1 s2.regs := slot_keeps hk2
  have hpass' : SlotPasses Δ κ (qwordAt B acAt).toNat τ.toNat σ.toNat := by
    rw [← hsi1, ← hdx1]; exact hpass
  have hdx2' : s2.regs.get64 .rdx = σ := by
    rw [← hdx1]; exact congrArg UInt64.toBitVec hdx2
  have hdf2 : s2.df = s.df := hk2.2.2.1
  have hm2 : s2.dmem =⋆ Eq (B.At p) ⋆ (Eq (S.At w) ⋆ (Eq (T.At q) ⋆ (Eq (W.At o) ⋆
      (Eq (V.At (r + 8#64)) ⋆ (Eq (U0.At u) ⋆ R))))) := by rw [hk2.2.2.2.1]; exact hmB
  show Runs ⟨stateOf s2 s2.regs s2.status s2.dmem, _⟩
  rw [hpre, show b + 10 + 27 = b + 37 from rfl]
  generalize s2.regs = g2 at *
  generalize s2.dmem = m2 at *
  have hg02 : Keeps l' s.regs g2 := hg01.trans (hg2.mono (by decide))
  have hsp2 := (hg2 .rsp (by decide)).trans hsp1
  have hle : (qwordAt B 788679).toNat ≤ σ.toNat := hpass'.2.2.1
  refine const_step (hQ.code 37 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat' (compare_step
    (hQ.code 38 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans
      ((hg2 .r12 (by decide)).trans h121))) (reads_reg (get64_set64_self _ _ _)) fun f _ hcf =>
    jae_step _ (hQ.code 39 _ rfl) (hQ.label _ 146 rfl) hcf (fun hge => ?_) fun hvn => ?_)
  · rw [toNat_small hn] at hge
    exact refuse s2 _ _ _ S T hdf2 (hg02.set (by decide) _)
      ((get64_set64_ne _ _ (by decide)).trans hsp2) hS hT hm2 (.inr (.inl (Nat.not_lt.1 hge)))
  rw [toNat_small hn] at hvn
  refine mov_step (hQ.code 40 _ rfl) (reads_reg ((get64_set64_ne _ _ (by decide)).trans hdx2'))
    (sub_step (hQ.code 41 _ rfl) (reads_const (v := BitVec.ofNat 64 168) rfl) (x := u) (w := q)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (hsp2.trans (BitVec.add_zero u)))) (by rw [huq]; exact BitVec.add_sub_cancel _ _)
      fun f _ _ => mov_step (hQ.code 42 _ rfl) (reads_reg (v := q) (get64_set64_self _ _ _)) ?_)
  have hg3 : Keeps [.rax, .rbx, .rsp, .rsi] g2 ((((g2.set64 .rax (BitVec.ofNat 64 n)).set64 .rbx
      σ).set64 .rsp q).set64 .rsi q) := by keeps_set
  have hbx3 : ((((g2.set64 .rax (BitVec.ofNat 64 n)).set64 .rbx σ).set64 .rsp q).set64 .rsi
      q).get64 .rbx = σ := (get64_set64_ne _ _ (by decide)).trans
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
  have hst : StateSetup p w (Eq (T.At q) ⋆ (Eq (W.At o) ⋆ (Eq (V.At (r + 8#64)) ⋆
      (Eq (U0.At u) ⋆ R)))) ((((g2.set64 .rax (BitVec.ofNat 64 n)).set64 .rbx σ).set64 .rsp q).set64
      .rsi q) m2 B S 2 :=
    ⟨hm2, (hg3 .rdi (by decide)).trans ((hg2 .rdi (by decide)).trans hdi1),
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)).trans hq.symm, hB,
      by rw [hS]; decide⟩
  have h3 := hst.tables (get64_set64_self _ _ _) (by omega) (by rw [hT]; decide)
  clear hst
  have hg03 : Keeps l' s.regs _ := hg02.trans (hg3.mono (by decide))
  generalize (((g2.set64 .rax (BitVec.ofNat 64 n)).set64 .rbx σ).set64 .rsp q).set64 .rsi q = g3
    at hg3 hbx3 h3 hg03 ⊢
  have h123 := (hg3 .r12 (by decide)).trans ((hg2 .r12 (by decide)).trans h121)
  have h133 := (hg3 .r13 (by decide)).trans ((hg2 .r13 (by decide)).trans h131)
  have h143 := (hg3 .r14 (by decide)).trans ((hg2 .r14 (by decide)).trans h141)
  -- From `.LmkBlockBack` on.
  have back : ∀ g' f' m' S' (T' : List UInt8), Keeps l' s.regs g' →
      StateSetup p w (Eq (T'.At q) ⋆ (Eq (W.At o) ⋆ (Eq (V.At (r + 8#64)) ⋆ (Eq (U0.At u) ⋆ R))))
        g' m' B S' 2 → S'.length = 16 → T'.length = 168 →
      (indexOf B h = 16 ∨ (indexOf B h < blockCount B ∧
          ∃ x, TakenSet B (indexOf B h) x ∧ 8 < (pick x (attCount B)).length)) →
      Runs ⟨stateOf s2 g' f' m', (exe).addrOf (b + 144)⟩ := by
    intro g' f' m' S' T' hg' h' hS' hT' hwhy
    refine label_step (hQ.code 144 _ rfl) (add_const_step (hQ.code 145 _ rfl)
      (w := u + BitVec.ofNat 64 (8 * 0)) ?_ fun f => ?_)
    · rw [h'.rsp, show w + BitVec.ofNat 64 (8 * 2) = q from hq, huq,
        show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      rfl
    · exact refuse s2 _ _ _ S' T' hdf2 (hg'.set (by decide) _) (get64_set64_self _ _ _) hS' hT'
        h'.mem (.inr (.inr hwhy))
  have hpf : ParentsFirst (tree B) := hI.sigma.parentsFirst
  have hc : blockCount B ≤ 16 := hI.sigma.blockCount_le
  have hac : attCount B ≤ 16 := hI.sigma.attCount_le
  refine call_blockTable (hQ.code 43 _ rfl) hBT hBI (k := 0) h3 hpf hc (by omega)
    fun g4 f4 m4 T4 S4 hg4 h4 hS4 hT4 hT4' => ?_
  have hS4l : S4.length = 16 := hS4.1.trans hS
  have hT4l : T4.length = 168 := hT4'.1.trans hT
  refine mov_step (hQ.code 44 _ rfl) (reads_reg ((hg4 .r13 (by decide)).trans h133))
    (call_blockIndex (hQ.code 45 _ rfl) hBI (k := 1) (h4.keeps (l := [.rdx]) (by keeps_set)
      (by decide)) (get64_set64_self _ _ _) hc (by omega) fun g5 f5 m5 S5 hg5 h5 hS5 hax5 => ?_)
  have hS5l : S5.length = 16 := hS5.1.trans hS4l
  have hg35 : Keeps tableRegs g3 g5 := (hg4.set (by decide) _).trans (hg5.mono (by decide))
  have hg05 : Keeps l' s.regs g5 := hg03.trans (hg35.mono (by decide))
  have hile := indexOf_le hc h
  have hidx : indexOf B h = 16 ∨ indexOf B h < blockCount B := by
    rcases indexTo_spec B h (blockCount B) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact .inl h1
    · exact .inr h1
  generalize hie : indexOf B h = e at hax5 hile hidx back
  refine compare_step (hQ.code 46 _ rfl) (reads_reg hax5) (reads_const
    (v := BitVec.ofNat 64 16) rfl) fun f hz _ => jz_step _ (hQ.code 47 _ rfl)
    (hQ.label _ 144 rfl) hz (fun he => ?_) fun hne => ?_
  · have he16 : e = 16 := by
      have := congrArg BitVec.toNat he
      rwa [toNat_small (by omega), toNat_small (by decide)] at this
    exact back _ _ _ S5 T4 hg05 h5.state hS5l hT4l (.inl he16)
  have hec : e < blockCount B := hidx.resolve_left fun h => hne (by rw [h])
  have hat := blockAt_eq e
  -- The chain of the parent, the pointer to it, and the start of the loop.
  refine mov_step (hQ.code 48 _ rfl) (v := qwordAt T4 e) (reads_index e h5.table (by omega)
    h5.tableLe (entry_addr h5.rsi hax5) rfl) (mov_step (hQ.code 49 _ rfl)
    (reads_reg (v := BitVec.ofNat 64 e) ((get64_set64_ne _ _ (by decide)).trans hax5))
    (const_step (hQ.code 50 _ rfl) (c := BitVec.ofNat 64 49167) rfl (mulx_step (hQ.code 51 _ rfl)
      (x := BitVec.ofNat 64 e) (y := BitVec.ofNat 64 49167) (w := BitVec.ofNat 64 (49167 * e))
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (by rw [toNat_small (by omega), toNat_small (by decide), toNat_small (by omega)])
      fun z => ?_)))
  have hg6 : Keeps [.r10, .rdx, .rcx, .r8] g5 (((((g5.set64 .r10 (qwordAt T4 e)).set64 .rdx
      (BitVec.ofNat 64 e)).set64 .rcx (BitVec.ofNat 64 49167)).set64 .rcx
      (BitVec.ofNat 64 (49167 * e))).set64 .r8 z) := by keeps_set
  have h106 : (((((g5.set64 .r10 (qwordAt T4 e)).set64 .rdx
      (BitVec.ofNat 64 e)).set64 .rcx (BitVec.ofNat 64 49167)).set64 .rcx
      (BitVec.ofNat 64 (49167 * e))).set64 .r8 z).get64 .r10 = qwordAt T4 e :=
    (get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _))))
  have hcx6 : (((((g5.set64 .r10 (qwordAt T4 e)).set64 .rdx
      (BitVec.ofNat 64 e)).set64 .rcx (BitVec.ofNat 64 49167)).set64 .rcx
      (BitVec.ofNat 64 (49167 * e))).set64 .r8 z).get64 .rcx = BitVec.ofNat 64 (49167 * e) :=
    (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
  generalize ((((g5.set64 .r10 (qwordAt T4 e)).set64 .rdx (BitVec.ofNat 64 e)).set64 .rcx
    (BitVec.ofNat 64 49167)).set64 .rcx (BitVec.ofNat 64 (49167 * e))).set64 .r8 z = g6
    at hg6 h106 hcx6 ⊢
  have h6 := h5.state.keeps hg6 (by decide)
  refine lea_index_step (hQ.code 52 _ rfl) (v := p + BitVec.ofNat 64 (8 * blockAt e))
    (by rw [hat]; exact addr_index (b := 102) (i := 49167 * e) h6.rdi hcx6 rfl)
    (clear_step (hQ.code 53 _ rfl) fun f => clear_step (hQ.code 54 _ rfl) fun f =>
      lea_step (hQ.code 55 _ rfl) (v := p + BitVec.ofNat 64 (8 * (1 + 6 * 0)))
        (addr_of ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans h6.rdi))) rfl) ?_)
  have hg7 : Keeps [.rbp, .r15, .rsi, .rdx] g6 ((((g6.set64 .rbp (p + BitVec.ofNat 64
      (8 * blockAt e))).set64 .r15 0#64).set64 .rsi 0#64).set64 .rdx
      (p + BitVec.ofNat 64 (8 * (1 + 6 * 0)))) := by keeps_set
  refine choose_run hQ hBC (h6.keeps hg7 (by decide)) (k := 1) hac hc
    (fun j hj => (hI.carried j hj).1) hec
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))))
    (hT4.entry e (by omega)) ((hg7 .r10 (by decide)).trans h106)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))) ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    (get64_set64_self _ _ _) (by omega) fun g8 f8 m8 S8 x hg8 h8 hS8 h158 hx => ?_
  have hS8l : S8.length = 16 := hS8.trans hS5l
  let l2 : List Reg64 := .rsi :: .rbp :: .r15 :: lockRegs
  have hg38 : Keeps l2 g3 g8 := ((hg35.mono (by decide)).trans (hg6.mono (by decide))).trans
    ((hg7.mono (by decide)).trans (hg8.mono (by decide)))
  have hg08 : Keeps l' s.regs g8 := hg03.trans (hg38.mono (by decide))
  have hcp := hx.cpop hac
  have hcpl := x.cpop.isLt
  refine label_step (hQ.code 93 _ rfl) (popcnt_step (hQ.code 94 _ rfl) h158 fun f =>
    compare_step (hQ.code 95 _ rfl) (reads_reg (get64_set64_self _ _ _))
      (reads_const (v := BitVec.ofNat 64 9) rfl) fun f _ hcf =>
    jae_step _ (hQ.code 96 _ rfl) (hQ.label _ 144 rfl) hcf (fun hge => ?_) fun hlt => ?_)
  · rw [hcp, toNat_small (by decide)] at hge
    exact back _ _ _ S8 T4 (hg08.set (by decide) _) (h8.keeps (l := [.rax]) (by keeps_set)
      (by decide)) hS8l hT4l (.inr ⟨hec, x, hx, by omega⟩)
  rw [hcp, toNat_small (by decide)] at hlt
  have hg39 : Keeps l2 g3 (g8.set64 .rax x.cpop) := hg38.set (by decide) _
  refine write_run hQ hBS hBY (h8.keeps (l := [.rax]) (by keeps_set) (by decide)) hS8l hW hVl hVo
    hva hac hx hcp (by omega) hle ((hg39 .rbx (by decide)).trans hbx3)
    ((hg39 .r12 (by decide)).trans h123) ((hg39 .r13 (by decide)).trans h133)
    ((hg39 .r14 (by decide)).trans h143) ((get64_set64_ne _ _ (by decide)).trans h158)
    fun g9 f9 m9 B' S9 W' hg9 h9 hS9 hW' hmv hbo => ?_
  refine label_step (hQ.code 133 _ rfl) (const_step (hQ.code 134 _ rfl) (c := 1#64) rfl
    (add_const_step (hQ.code 135 _ rfl) (w := u + BitVec.ofNat 64 (8 * 0)) ?_ fun f => ?_))
  · rw [get64_set64_ne _ _ (by decide), h9.rsp, show w + BitVec.ofNat 64 (8 * 2) = q from hq, huq,
      show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    rfl
  · exact leave_ s2 _ _ _ B' S9 T4 W' hdf2 ((((hg08.set (by decide) _).trans
      (hg9.mono (by decide))).set (by decide) _).set (by decide) _) (get64_set64_self _ _ _)
      h9.stateLength hS9 hT4l hW' h9.mem (.inr ⟨(get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _), hpass', hvn, by rw [hie]; exact hec, hmv, x,
          by rw [hie]; exact hx, by omega, hbo⟩)

end

end GoldilocksAsm
