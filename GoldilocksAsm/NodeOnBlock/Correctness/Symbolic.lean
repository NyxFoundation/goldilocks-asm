module

public import GoldilocksAsm.NodeOnBlock.Program
public import GoldilocksAsm.Common.BlockArgument
public import GoldilocksAsm.OnBlock.Correctness.Symbolic.Run
public import GoldilocksAsm.AcOnBlock.Correctness.Symbolic
public import GoldilocksAsm.Common.Machine.Append
public import GoldilocksAsm.Common.Ac.Subroutines.BlockCopy
public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
public import GoldilocksAsm.Common.Ac.Subroutines.Copy
public import GoldilocksAsm.Common.Ac.Subroutines.Memory
public import GoldilocksAsm.Common.Machine.SavedRegisters
public import GoldilocksAsm.Common.Machine.Scan
public import GoldilocksAsm.Common.Machine.StackFrame
import Kraken.X64.Sep

/-! # The execution of the node handler of a block

The instructions of the procedure of the node handler of a block (`nodeOnBlockCode`,
`NodeOnBlock/Program.lean`), run in kraken's x86-64 semantics (`step1`) in any program that has
them. This file has the parts of the procedure:

* `nodeOnBlock_checks`: the callee-saved registers go to the stack, the arguments go to the
  registers that keep them, and the call goes on to take its stack when the block is not of a later
  slot, the declared head votes of the AC payload argument fit, each has a `val` below `n` and is of
  the slot before that of the block, and the concrete state has room for one more block
  (`NodeBlockChecks`); else it returns 0 in `rax` and in `rdx` and has written nothing but its
  stack;
* `nodeOnBlock_frame`: the call takes its frame below the callee-saved registers, keeps the slot
  of the call in it, and copies there what adding a block can write of the concrete state
  (`.LblockSave`);
* `call_onBlock`: the call of the procedure of the block handler of the FG, in a program that has
  that procedure after other directives. Its execution is the one of `onBlock_exec`
  (`OnBlock/Correctness/Symbolic/Run.lean`), which is also an execution of the longer program.

* `nodeOnBlock_metadata`: when the block handler rejected, the call goes to its way out; else it
  writes the metadata of the new block (`MetadataWritten`): its slot and the attestations it
  carries from the block argument, its declared head votes from the AC payload argument (`.Lcopy`),
  and −∞ as the time it was received.

* `nodeOnBlock_ac`: the call of the procedure of `ac_on_block` (`acOnBlock_exec`,
  `AcOnBlock/Correctness/Symbolic.lean`) with the slot the frame keeps and the root of the block;
* `nodeOnBlock_back`, `nodeOnBlock_none` and `nodeOnBlock_out`: when that procedure rejects, what
  adding the block wrote goes back from the copy (`.LblockRestore`); then the frame is left, the
  callee-saved registers come back, and the call returns.

`call_stack` and `return_stack` turn the stack below the frame, which the call keeps as bytes, into
the stack of a procedure it calls and back. `nodeOnBlock_exec`
(`NodeOnBlock/Correctness/Run.lean`) joins the parts into one execution of the procedure.

Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Consensus Consensus.Goldilocks
open Kraken (WellFormedLayout Labels label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Stack
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-- The fourth part of the memory first. -/
private theorem fourth_first (A B C D X : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ X)))) = D ⋆ (A ⋆ (B ⋆ (C ⋆ X))) := by ac_rfl

/-- The fifth part of the memory first. -/
private theorem fifth_first (A B C D E X : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ X))))) = E ⋆ (A ⋆ (B ⋆ (C ⋆ (D ⋆ X)))) := by ac_rfl

/-- The stack slot of the seventh argument, from the stack pointer after the six pushes. -/
private theorem arg_addr (u : BitVec 64) :
    u + BitVec.ofNat 64 (8 * 0) + (56 : Int64).toBitVec =
      u + BitVec.ofNat 64 (8 * 6) + 8#64 + BitVec.ofNat 64 (8 * 0) := by
  show u + 0#64 + 56#64 = u + 48#64 + 8#64 + 0#64
  bv_omega

/-- The slot after `x`, when the addition does not carry. -/
private theorem succ_slot {x y : BitVec 64} (h : ¬ 2 ^ 64 ≤ x.toNat + (1#64).toNat) :
    x + 1#64 = y ↔ x.toNat + 1 = y.toNat := by
  have h1 : (1#64).toNat = 1 := rfl
  rw [h1] at h
  have e : (x + 1#64).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hxy
    rw [← hxy, e]
  · intro hxy
    exact BitVec.eq_of_toNat_eq (e.trans hxy)

/-! ## The stack of a called procedure

The call keeps the stack below its frame as bytes. A procedure it calls takes that stack by the
calling convention: its return address in a cell, and the bytes below the cell reserved. -/

private theorem assoc_in (A C X : Mem 64 → Prop) : ((A ⋆ C) ⋆ X) = A ⋆ (C ⋆ X) := by ac_rfl

/-- The stack `S` of `k + 1` quadwords at `w`, with the return address `ra` written in its last
quadword, is the quadwords below it and the cell of the return address. -/
theorem top_cell {S : List UInt8} {k : Nat} (w : BitVec 64) (ra : Int64)
    (hS : S.length = 8 * (k + 1)) (hl : S.length ≤ 2 ^ 64) :
    Eq ((setQword S k ra.toBitVec).At w) =
      Eq ((S.take (8 * k)).At w) ⋆ RetCell ra (w + BitVec.ofNat 64 (8 * k)) := by
  have h1 : (S.take (8 * k)).length = 8 * k := by rw [List.length_take]; omega
  rw [setQword, List.drop_of_length_le (by omega), List.append_nil,
    Mem.At_append_sep _ _ _ (by rw [h1, Int.toBytes_length]; omega), h1]

/-- The stack of a called procedure, from the bytes of the stack after the call wrote the return
address `ra` in their last quadword: the cell of the return address, and the bytes below it
reserved. -/
theorem call_stack {S : List UInt8} {k : Nat} {w : BitVec 64} {ra : Int64} {m : Mem 64}
    {X : Mem 64 → Prop} (hS : S.length = 8 * (k + 1)) (hl : S.length ≤ 2 ^ 64)
    (h : m =⋆ Eq ((setQword S k ra.toBitVec).At w) ⋆ X) :
    m =⋆ RetCell ra (w + BitVec.ofNat 64 (8 * k)) ⋆
      (Reserve (8 * k) (w + BitVec.ofNat 64 (8 * k)) ⋆ X) := by
  have h1 : (S.take (8 * k)).length = 8 * k := by rw [List.length_take]; omega
  rw [top_cell w ra hS hl, assoc_in] at h
  have h3 := Owned.intro h h1
  show (RetCell ra _ ⋆
    (Owned (8 * k) (w + BitVec.ofNat 64 (8 * k) - BitVec.ofNat 64 (8 * k)) ⋆ X)) m
  rw [BitVec.add_sub_cancel]
  exact swap h3

/-- The bytes of the stack again, after a called procedure returned: it leaves the cell of its
return address and the bytes it reserved owned. -/
theorem return_stack {k : Nat} {w r : BitVec 64} {m : Mem 64} {X : Mem 64 → Prop}
    (hr : r = w + BitVec.ofNat 64 (8 * k)) (hk : 8 * (k + 1) ≤ 2 ^ 64)
    (h : m =⋆ Owned 8 r ⋆ (Reserve (8 * k) r ⋆ X)) :
    ∃ S : List UInt8, S.length = 8 * (k + 1) ∧ (m =⋆ Eq (S.At w) ⋆ X) := by
  have e : r - BitVec.ofNat 64 (8 * k) = w := by rw [hr]; exact BitVec.add_sub_cancel _ _
  have h1 : (Owned 8 r ⋆ (Owned (8 * k) (r - BitVec.ofNat 64 (8 * k)) ⋆ X)) m := h
  rw [e] at h1
  obtain ⟨c, hc, h2⟩ := Owned.elim h1
  obtain ⟨a, ha, h3⟩ := Owned.elim (swap h2)
  refine ⟨a ++ c, by rw [List.length_append, ha, hc]; omega, ?_⟩
  rw [Mem.At_append_sep a c w (by omega), ha, ← hr, assoc_in]
  exact h3

/-! ## The checks -/

/-- **The checks of the node handler of a block pass**, for the concrete state `B`, the block
argument `A`, the AC payload argument `D` and the slot `σ` of the call: the block is not of a slot
after `σ`; the declared head votes are sixteen at most, and each has a `val` below `n` and is of the
slot before that of the block; and `B` has room for one more block. -/
@[expose] def NodeBlockChecks (n : Nat) (B A D : List UInt8) (σ : BitVec 64) : Prop :=
  (qwordAt A 3).toNat ≤ σ.toNat ∧ (qwordAt D 0).toNat ≤ 16 ∧
    (∀ j, j < (qwordAt D 0).toNat → (qwordAt D (1 + 4 * j)).toNat < n ∧
      (qwordAt D (1 + 4 * j + 1)).toNat + 1 = (qwordAt A 3).toNat) ∧
    (qwordAt B 97).toNat < 16

-- The quadwords the checks read, tied to the constants of the layout.
example : declCapacity = 16 ∧ declQwords = 4 ∧ blockCapacity = 16 ∧ attQwords = 97 ∧
    argBytes = 432 ∧ 8 * payloadQwords = 520 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The concrete state `B'` is `B` with the metadata of its block `N` written: the slot of the block
and the attestations it carries from the block argument `A`, its declared head votes from the AC
payload argument `D`, and −∞ as the time it was received. -/
structure MetadataWritten (A D B B' : List UInt8) (N : Nat) : Prop where
  length : B'.length = B.length
  slot : qwordAt B' (786774 + 117 * N) = qwordAt A 3
  atts : ∀ j, j < 49 → qwordAt B' (786774 + 117 * N + 1 + j) = qwordAt A (5 + j)
  decls : ∀ j, j < 65 → qwordAt B' (786774 + 117 * N + 50 + j) = qwordAt D j
  stamp : qwordAt B' (786774 + 117 * N + 115) = 0#64 ∧
    qwordAt B' (786774 + 117 * N + 116) = 0#64
  rest : ∀ x, x < 786774 + 117 * N ∨ 786774 + 117 * N + 117 ≤ x → qwordAt B' x = qwordAt B x

-- The quadwords of the metadata of a block, tied to the constants of the layout.
example : metaAt 0 = 786774 ∧ metaQwords = 117 ∧ metaDeclAt = 50 ∧ metaStampAt = 115 ∧
    1 + itemQwords * blockAttCapacity = 49 ∧ payloadQwords = 65 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The registers the checks write when they pass. -/
@[expose] def nodeBlockCheckRegs : List Reg64 :=
  [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15, .rax, .rcx, .r8, .r9]

section
variable {P : Program} [layout : WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {g : Reg64s} {m : Mem 64} {B A D U : List UInt8}
  {p a d u r σ : BitVec 64} {R : Mem 64 → Prop}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The checks of the node handler of a block**: entered with the pointer to the concrete state
`B` in `rdi`, the slot `σ` in `rdx`, the pointer to the block argument `A` in `r9` and the pointer
to the AC payload argument `D` on the stack above the return address, the callee-saved registers go
to the stack `U`. When the checks pass (`NodeBlockChecks`), the call goes on with the concrete state
in `rbx`, the time in `rbp`, the validator in `r12`, its vote permission in `r13`, the block
argument in `r14` and the AC payload argument in `r15`; else it returns 0 in `rax` and in `rdx`,
and the memory but its stack is as it was. -/
theorem nodeOnBlock_checks {n : Nat} {ra : Int64} (hn : n < 2 ^ 64)
    (hQ : HasAt P (nodeOnBlockCode n) b)
    (hm : m =⋆ Eq (U.At u) ⋆ (Eq (B.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆ (StackArg d r ⋆ R)))))
    (hU : U.length = 56) (hra : qwordAt U 6 = ra.toBitVec) (hB : B.length = 6310912)
    (hA : A.length = argBytes) (hD : D.length = 8 * payloadQwords)
    (hr : r = u + BitVec.ofNat 64 (8 * 6)) (hsp : g.get64 .rsp = r) (hdi : g.get64 .rdi = p)
    (hdx : g.get64 .rdx = σ) (h9 : g.get64 .r9 = a)
    (pass : ∀ (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64) (U1 : List UInt8),
      Keeps nodeBlockCheckRegs g g1 → g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) →
      SavedOnStack U1 g → qwordAt U1 6 = qwordAt U 6 →
      (m1 =⋆ Eq (U1.At u) ⋆ (Eq (B.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
        (StackArg d r ⋆ R))))) →
      g1.get64 .rbx = p → g1.get64 .rbp = g.get64 .rsi → g1.get64 .r12 = g.get64 .rcx →
      g1.get64 .r13 = g.get64 .r8 → g1.get64 .r14 = a → g1.get64 .r15 = d →
      NodeBlockChecks n B A D σ → Runs ⟨stateOf s g1 f1 m1, (exe).addrOf (b + 37)⟩)
    (refuse : ∀ (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64) (U' : List UInt8),
      Keeps [.rsp, .rax, .rcx, .rdx, .r8, .r9] g g' → g'.get64 .rax = 0#64 →
      g'.get64 .rdx = 0#64 → g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → U'.length = 56 →
      (m' =⋆ Eq (U'.At u) ⋆ (Eq (B.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
        (StackArg d r ⋆ R))))) →
      ¬ NodeBlockChecks n B A D σ → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hAl : A.length = 432 := hA
  have hDl : D.length = 520 := hD
  have hVote : P.findIdx? (·.isLabel ".LnodeBlockVote") = some (b + 19) := hQ.label _ 19 rfl
  have hRoom : P.findIdx? (·.isLabel ".LnodeBlockRoom") = some (b + 34) := hQ.label _ 34 rfl
  have hLeave : P.findIdx? (·.isLabel ".LnodeBlockLeave") = some (b + 80) := hQ.label _ 80 rfl
  have hRefuse : P.findIdx? (·.isLabel ".LnodeBlockRefuse") = some (b + 88) :=
    hQ.label _ 88 rfl
  refine label_step (hQ.code 0 _ rfl) ?_
  refine push_saved (i := b + 1) (hQ.code 1 _ rfl) (hQ.code 2 _ rfl) (hQ.code 3 _ rfl)
    (hQ.code 4 _ rfl) (hQ.code 5 _ rfl) (hQ.code 6 _ rfl) hm hU (hsp.trans hr)
    fun g0 m0 U0 hg0 hsp0 hU0 hra0 hm0 => ?_
  have hmB : m0 =⋆ Eq (B.At p) ⋆ (Eq (U0.At u) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆
      (StackArg d r ⋆ R)))) := swap hm0
  have hmA := hm0
  rw [third_first] at hmA
  have hmD := hm0
  rw [fourth_first] at hmD
  have hmY := hm0
  rw [fifth_first] at hmY
  -- The way out of a call that the checks refuse.
  have out : ∀ (g1 : Reg64s) (f1 : StatusFlags), Keeps nodeBlockCheckRegs g g1 →
      g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) → ¬ NodeBlockChecks n B A D σ →
      Runs ⟨stateOf s g1 f1 m0, (exe).addrOf (b + 88)⟩ := by
    intro g1 f1 hk1 hsp1 hno
    refine label_step (hQ.code 88 _ rfl) (clear_step (hQ.code 89 _ rfl) fun f2 =>
      clear_step (hQ.code 90 _ rfl) fun f3 => jump_step _ (hQ.code 91 _ rfl) hLeave
        (label_step (hQ.code 80 _ rfl) ?_))
    refine pop_saved (i := b + 81) (l := [.rax, .rcx, .rdx, .r8, .r9]) (hQ.code 81 _ rfl)
      (hQ.code 82 _ rfl) (hQ.code 83 _ rfl) (hQ.code 84 _ rfl) (hQ.code 85 _ rfl)
      (hQ.code 86 _ rfl) (hQ.code 87 _ rfl) hm0 hU0 (hra0.trans hra)
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hsp1))
      (((hk1.mono (by decide)).set (by decide) _).set (by decide) _)
      fun g' hg' hsame hsp' => ?_
    exact refuse g' _ _ U0 hg'
      ((hsame .rax (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        (get64_set64_self _ _ _)))
      ((hsame .rdx (by decide)).trans (get64_set64_self _ _ _)) hsp' hU0.length hm0 hno
  -- The arguments go to the registers that keep them.
  show Runs ⟨_, (exe).addrOf (b + 7)⟩
  refine mov_step (hQ.code 7 _ rfl) (reads_reg (v := p) ((hg0 .rdi (by decide)).trans hdi)) ?_
  refine mov_step (hQ.code 8 _ rfl) (reads_reg (v := g.get64 .rsi)
    ((get64_set64_ne _ _ (by decide)).trans (hg0 .rsi (by decide)))) ?_
  refine mov_step (hQ.code 9 _ rfl) (reads_reg (v := g.get64 .rcx)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (hg0 .rcx (by decide))))) ?_
  refine mov_step (hQ.code 10 _ rfl) (reads_reg (v := g.get64 .r8)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (hg0 .r8 (by decide)))))) ?_
  refine mov_step (hQ.code 11 _ rfl) (reads_reg (v := a)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hg0 .r9 (by decide)).trans h9)))))) ?_
  refine mov_step (hQ.code 12 _ rfl)
    (reads_mem (X := Int.toBytes 8 d.toInt) (p := r + 8#64) (v := d) 0 hmY
      (by rw [Int.toBytes_length]) (by rw [Int.toBytes_length]; omega)
      (by
        rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide),
          get64_set64_ne _ _ (by decide), hsp0, hr]
        exact arg_addr u)
      (qwordAt_toBytes d)) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps [.rbx, .rbp, .r12, .r13, .r14, .r15] g0 g1 := by rw [e1]; keeps_set
  have hbx1 : g1.get64 .rbx = p := by rw [e1]; reg_read
  have hbp1 : g1.get64 .rbp = g.get64 .rsi := by rw [e1]; reg_read
  have h121 : g1.get64 .r12 = g.get64 .rcx := by rw [e1]; reg_read
  have h131 : g1.get64 .r13 = g.get64 .r8 := by rw [e1]; reg_read
  have h141 : g1.get64 .r14 = a := by rw [e1]; reg_read
  have h151 : g1.get64 .r15 = d := by rw [e1]; reg_read
  clear e1
  have hk01 : Keeps nodeBlockCheckRegs g g1 := (hg0.mono (by decide)).trans (hk1.mono (by decide))
  have hsp1 : g1.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) := (hk1 .rsp (by decide)).trans hsp0
  have hdx1 : g1.get64 .rdx = σ :=
    (hk1 .rdx (by decide)).trans ((hg0 .rdx (by decide)).trans hdx)
  -- The slot of the block.
  show Runs ⟨_, (exe).addrOf (b + 13)⟩
  refine compare_step (hQ.code 13 _ rfl) (reads_reg hdx1)
    (reads_mem (X := A) (p := a) 3 hmA (by omega) (by omega) (addr_of h141 rfl) rfl)
    fun f2 _ hcf2 => jb_step _ (hQ.code 14 _ rfl) hRefuse hcf2
      (fun hlt => out _ _ hk01 hsp1 fun hc => Nat.not_lt.2 hc.1 hlt) fun hslot => ?_
  have hslot' : (qwordAt A 3).toNat ≤ σ.toNat := Nat.not_lt.1 hslot
  -- The number of the declared head votes.
  refine mov_step (hQ.code 15 _ rfl)
    (reads_mem (X := D) (p := d) 0 hmD (by omega) (by omega) (addr_of h151 rfl) rfl) ?_
  refine compare_step (hQ.code 16 _ rfl) (reads_reg (get64_set64_self _ _ _))
    (reads_const (v := 17#64) rfl) fun f3 _ hcf3 => jae_step _ (hQ.code 17 _ rfl) hRefuse hcf3
      (fun hge => out _ _ (hk01.set (by decide) _)
        ((get64_set64_ne _ _ (by decide)).trans hsp1) fun hc => hge ?_) fun hcnt => ?_
  · show (qwordAt D 0).toNat < 17
    exact Nat.lt_succ_of_le hc.2.1
  have hcnt' : (qwordAt D 0).toNat < 17 := hcnt
  refine lea_step (hQ.code 18 _ rfl) (v := d + BitVec.ofNat 64 (8 * 1))
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h151) rfl) ?_
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps [.rcx, .r8] g1 g2 := by rw [e2]; keeps_set
  have hcx2 : g2.get64 .rcx = qwordAt D 0 := by rw [e2]; reg_read
  have h82 : g2.get64 .r8 = d + BitVec.ofNat 64 (8 * 1) := by rw [e2]; reg_read
  clear e2
  have hk02 : Keeps nodeBlockCheckRegs g g2 := hk01.trans (hk2.mono (by decide))
  have hsp2 : g2.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) := (hk2 .rsp (by decide)).trans hsp1
  -- The declared head votes, one by one: `j` of them are checked, `k` are left.
  have key : ∀ k j, j + k = (qwordAt D 0).toNat → ∀ (gj : Reg64s) (fj : StatusFlags) (x : Nat),
      Keeps [.rax, .rcx, .r8, .r9] g2 gj → (gj.get64 .rcx).toNat = k → x = 1 + 4 * j →
      gj.get64 .r8 = d + BitVec.ofNat 64 (8 * x) →
      (∀ i, i < j → (qwordAt D (1 + 4 * i)).toNat < n ∧
        (qwordAt D (1 + 4 * i + 1)).toNat + 1 = (qwordAt A 3).toNat) →
      Runs ⟨stateOf s gj fj m0, (exe).addrOf (b + 19)⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hj gj fj x hkj hcx hx h8 hall
      have hkg : Keeps nodeBlockCheckRegs g gj := hk02.trans (hkj.mono (by decide))
      have hspj : gj.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) :=
        (hkj .rsp (by decide)).trans hsp2
      have hdij : gj.get64 .rdi = p := (hkg .rdi (by decide)).trans hdi
      refine label_step (hQ.code 19 _ rfl) (test_step (hQ.code 20 _ rfl) rfl fun f1 hz =>
        jz_step _ (hQ.code 21 _ rfl) hRoom hz (fun _ => ?_)
          fun hne => absurd (BitVec.eq_of_toNat_eq (hcx.trans rfl)) hne)
      -- The room for one more block.
      refine label_step (hQ.code 34 _ rfl) (cmp_mem_const_step 97 (hQ.code 35 _ rfl) hmB
        (by rw [hB]; decide) (by rw [hB]; decide) (addr_of hdij rfl) (c := 16#64) rfl
        fun f2 _ hcf => jae_step _ (hQ.code 36 _ rfl) hRefuse hcf
          (fun hge => out _ _ hkg hspj fun hc => hge hc.2.2.2) fun hroom => ?_)
      exact pass gj f2 m0 U0 hkg hspj hU0 hra0 hm0
        ((hkj .rbx (by decide)).trans ((hk2 .rbx (by decide)).trans hbx1))
        ((hkj .rbp (by decide)).trans ((hk2 .rbp (by decide)).trans hbp1))
        ((hkj .r12 (by decide)).trans ((hk2 .r12 (by decide)).trans h121))
        ((hkj .r13 (by decide)).trans ((hk2 .r13 (by decide)).trans h131))
        ((hkj .r14 (by decide)).trans ((hk2 .r14 (by decide)).trans h141))
        ((hkj .r15 (by decide)).trans ((hk2 .r15 (by decide)).trans h151))
        ⟨hslot', Nat.le_of_lt_succ hcnt', fun i hi => hall i (by omega), hroom⟩
    | succ k ih =>
      intro j hj gj fj x hkj hcx hx h8 hall
      subst hx
      have hkg : Keeps nodeBlockCheckRegs g gj := hk02.trans (hkj.mono (by decide))
      have hspj : gj.get64 .rsp = u + BitVec.ofNat 64 (8 * 0) :=
        (hkj .rsp (by decide)).trans hsp2
      have h14j : gj.get64 .r14 = a :=
        (hkj .r14 (by decide)).trans ((hk2 .r14 (by decide)).trans h141)
      refine label_step (hQ.code 19 _ rfl) (test_step (hQ.code 20 _ rfl) rfl fun f1 hz =>
        jz_step _ (hQ.code 21 _ rfl) hRoom hz (fun h0 => ?_) fun _ => ?_)
      · have h00 : (gj.get64 .rcx).toNat = 0 := congrArg BitVec.toNat h0
        omega
      -- The `val` of the vote.
      refine mov_step (hQ.code 22 _ rfl) (reads_mem (X := D) (p := d) (1 + 4 * j) hmD
        (by omega) (by omega) (by rw [h8]; exact BitVec.add_zero _) rfl) ?_
      refine const_step (hQ.code 23 _ rfl) (c := BitVec.ofNat 64 n) Int64.toBitVec_ofNat' ?_
      refine compare_step (hQ.code 24 _ rfl)
        (reads_reg (v := qwordAt D (1 + 4 * j))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
        (reads_reg (v := BitVec.ofNat 64 n) (get64_set64_self _ _ _)) fun f2 _ hcf2 =>
        jae_step _ (hQ.code 25 _ rfl) hRefuse hcf2 (fun hge => ?_) fun hvn => ?_
      · rw [toNat_small hn] at hge
        exact out _ _ ((hkg.set (by decide) _).set (by decide) _)
          ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hspj))
          fun hc => hge (hc.2.2.1 j (by omega)).1
      rw [toNat_small hn] at hvn
      -- The slot of the vote.
      refine mov_step (hQ.code 26 _ rfl) (reads_mem (X := D) (p := d) (1 + 4 * j + 1) hmD
        (by omega) (by omega)
        (addr_add ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans h8)) rfl) rfl) ?_
      refine add_flags_step (hQ.code 27 _ rfl) (reads_const (v := 1#64) rfl)
        (x := qwordAt D (1 + 4 * j + 1)) (get64_set64_self _ _ _) rfl fun f3 hcf3 =>
        jb_step _ (hQ.code 28 _ rfl) hRefuse hcf3 (fun hov => ?_) fun hnov => ?_
      · refine out _ _ ((((hkg.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _) (by reg_read; exact hspj) fun hc => ?_
        have h1 : (1#64).toNat = 1 := rfl
        have h2 := (hc.2.2.1 j (by omega)).2
        have h3 := (qwordAt A 3).isLt
        rw [h1] at hov
        omega
      refine compare_step (hQ.code 29 _ rfl)
        (reads_reg (v := qwordAt D (1 + 4 * j + 1) + 1#64) (get64_set64_self _ _ _))
        (reads_mem (X := A) (p := a) 3 hmA (by omega) (by omega)
          (addr_of (by reg_read; exact h14j) rfl) rfl) fun f4 hz4 _ =>
        jnz_step _ (hQ.code 30 _ rfl) hRefuse hz4 (fun hne => ?_) fun heq => ?_
      · exact out _ _ ((((hkg.set (by decide) _).set (by decide) _).set (by decide) _).set
          (by decide) _) (by reg_read; exact hspj)
          fun hc => hne ((succ_slot hnov).2 (hc.2.2.1 j (by omega)).2)
      -- The next vote.
      refine add_const_step (hQ.code 31 _ rfl) (w := d + BitVec.ofNat 64 (8 * (1 + 4 * j + 4)))
        (addr_add (by reg_read; exact h8) rfl) fun f5 => ?_
      refine dec_step (hQ.code 32 _ rfl) (v := gj.get64 .rcx - 1#64)
        (by reg_read) fun f6 _ => ?_
      refine jump_step _ (hQ.code 33 _ rfl) hVote ?_
      refine ih (j + 1) (by omega) _ f6 (1 + 4 * j + 4)
        (hkj.trans (((((((Keeps.refl _ gj).set (by decide) _).set (by decide) _).set
          (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _))
        ((congrArg BitVec.toNat (get64_set64_self _ _ _)).trans (count_dec hcx).1) (by omega)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) fun i hi => ?_
      by_cases hij : i < j
      · exact hall i hij
      · rw [show i = j by omega]
        exact ⟨hvn, (succ_slot hnov).1 heq⟩
  exact key _ 0 (Nat.zero_add _) g2 _ 1 (Keeps.refl _ _) (congrArg BitVec.toNat hcx2) rfl h82
    fun i hi => absurd hi (Nat.not_lt_zero i)

/-! ## The frame -/

/-- The registers the frame of the call writes. -/
@[expose] def nodeBlockFrameRegs : List Reg64 := .rsp :: .r11 :: blockCopyRegs

/-- **The frame of the node handler of a block**: after the checks, with the slot `σ` in `rdx` and
the stack pointer at the callee-saved registers, the call takes its frame `T` below them, of
`1 + blockCopyQwords` quadwords: the first one gets `σ`, and the others the copy of what adding a
block can write of the concrete state (`BlockSaved`). The stack `S` below the frame is that of the
procedures and the subroutines the call calls. -/
theorem nodeOnBlock_frame {n bs bc : Nat} {T S : List UInt8} {q w : BitVec 64}
    (hQ : HasAt P (nodeOnBlockCode n) b) (hBS : HasAt P blockSave bs)
    (hCP : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length = 395096) (hS : S.length = 8 * 1519)
    (hq : q = w + BitVec.ofNat 64 (8 * 1519)) (hu : u = q + BitVec.ofNat 64 395096)
    (hsp : g.get64 .rsp = u) (hdi : g.get64 .rdi = p) (hdx : g.get64 .rdx = σ)
    (done : ∀ (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64) (T' S' : List UInt8),
      Keeps nodeBlockFrameRegs g g' → g'.get64 .rsp = q →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → S'.length = 8 * 1519 →
      T'.length = 395096 → qwordAt T' 0 = σ → BlockSaved B (setQword T 0 σ) T' 1 →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 41)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 37)⟩ := by
  have hmT : m =⋆ Eq (T.At q) ⋆ (Eq (B.At p) ⋆ (Eq (S.At w) ⋆ R)) := swap hm
  refine sub_step (hQ.code 37 _ rfl) (reads_const (v := BitVec.ofNat 64 395096) rfl) (x := u)
    (w := q) hsp (by rw [hu]; exact BitVec.add_sub_cancel _ _) fun f1 _ _ => ?_
  refine store_step 0 (hQ.code 38 _ rfl) hmT (by rw [hT]; decide) (by rw [hT]; decide)
    (addr_of (get64_set64_self _ _ _) rfl)
    ((get64_set64_ne _ _ (by decide)).trans hdx) fun m1 hm1 => ?_
  refine lea_step (hQ.code 39 _ rfl) (v := q + BitVec.ofNat 64 (8 * 1))
    (addr_of (get64_set64_self _ _ _) rfl) ?_
  have hT1 : (setQword T 0 σ).length = 395096 :=
    (length_setQword σ (by rw [hT]; decide)).trans hT
  refine call_blockSave (hQ.code 40 _ rfl) hBS hCP (k := 1517) (c := 1) (swap hm1) hB
    (by rw [hT1]; decide) (by rw [hS]; decide)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdi))
    (get64_set64_self _ _ _) (by rw [hT1])
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_self _ _ _).trans hq))
    (by rw [hS]) fun g2 f2 m2 T2 S2 hk2 hm2 hS2 hsv => ?_
  refine done g2 f2 m2 T2 S2
    ((((Keeps.refl _ g).set (by decide) _).set (by decide) _).trans (hk2.mono (by decide)))
    ((hk2 .rsp (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    hm2 (hS2.1.trans hS) (hsv.length.trans hT1) ?_ hsv
  rw [hsv.rest 0 (.inl (by decide))]
  exact qwordAt_setQword_self σ (by rw [hT]; decide)

/-! ## The call of the block handler of the FG -/

/-- The memory of the procedure of the block handler, from the memory of the call with the stack
cut at the cell of the return address. -/
private theorem call_order (T C X Y Z : Mem 64 → Prop) :
    (T ⋆ (C ⋆ (X ⋆ (Y ⋆ Z)))) = X ⋆ (Y ⋆ (C ⋆ (T ⋆ Z))) := by ac_rfl

/-- The first directive of the start `p₁` of a program has the address it has in the program. -/
private theorem start_take (p₁ p₂ : Program) [l : WellFormedLayout (p₁ ++ p₂)] :
    (letI := l.take p₁; p₁.toExecutable.addrOf 0) = (p₁ ++ p₂).toExecutable.addrOf 0 := by
  rw [Kraken.Executable.addrOf_zero, Kraken.Executable.addrOf_zero]
  rfl

/-- **A call of the procedure of the block handler of the FG**, in a program that has it after the
directives `pre`: with the concrete state `B` in `rdi` and the block argument `A` in `rsi`, the
procedure returns to the directive after the call with the callee-saved registers and the stack
pointer as they were. Either `rax` holds 1 and the concrete state is `acceptedState` at some index
that `Accepts`; or `rax` holds 0, one of the steps fails (`Rejects`), and the concrete state is as
it was. Of the stack `S` it writes the last quadword alone, which gets its return address. -/
theorem call_onBlock {n δt k i : Nat} {S : List UInt8} {w : BitVec 64} {pre rest : Program}
    (hN : n ≤ validatorLimit) (hδ : δt < 2 ^ 64) (hP : P = pre ++ (onBlockProg n δt ++ rest))
    (hown : (onBlockProg n δt).usedLabels ⊆ Kraken.Program.labels (onBlockProg n δt))
    (hbound : (onBlockProg n δt ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (onBlockProg n δt ++ rest : Program))
    (hd : P[i]? = some (callTo "onBlock"))
    (hl : P.findIdx? (·.isLabel "onBlock") = some pre.length)
    (hm : m =⋆ Eq (S.At w) ⋆ (Eq (B.At p) ⋆ (Eq (A.At a) ⋆ R)))
    (hS : S.length = 8 * (k + 1)) (hSl : S.length ≤ 2 ^ 64) (hA : A.length = argBytes)
    (hB : B.length = 6310912) (hac : attCount B ≤ attCapacity)
    (hbc : blockCount B ≤ blockCapacity)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hdi : g.get64 .rdi = p)
    (hsi : g.get64 .rsi = a)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' : List UInt8), s1.df = s.df →
      (g1.get64 .rbx = g.get64 .rbx ∧ g1.get64 .rbp = g.get64 .rbp ∧
        g1.get64 .r12 = g.get64 .r12 ∧ g1.get64 .r13 = g.get64 .r13 ∧
        g1.get64 .r14 = g.get64 .r14 ∧ g1.get64 .r15 = g.get64 .r15) →
      g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) →
      (m1 =⋆ Eq ((setQword S k ((exe).addrOf (i + 1)).toBitVec).At w) ⋆
        (Eq (B'.At p) ⋆ (Eq (A.At a) ⋆ R))) →
      ((g1.get64 .rax = 1#64 ∧ ∃ j, Accepts n A B j ∧ B' = acceptedState n δt A B j) ∨
        (g1.get64 .rax = 0#64 ∧ Rejects n A B ∧ B' = B)) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hab : argBytes = 432 := rfl
  refine call_step _ hd hl hm (by omega) hSl hsp fun m1 hm1 => ?_
  have hm2 := hm1
  rw [top_cell w _ hS hSl, assoc_in, call_order] at hm2
  subst hP
  let l1 : WellFormedLayout (onBlockProg n δt ++ rest) := layout.drop pre
  let l2 : WellFormedLayout (onBlockProg n δt) := l1.take (onBlockProg n δt)
  have haddr : (onBlockProg n δt).toExecutable.addrOf 0 =
      (pre ++ (onBlockProg n δt ++ rest)).toExecutable.addrOf pre.length := by
    have e1 := addrOf_append pre (onBlockProg n δt ++ rest) 0
    rw [Nat.add_zero] at e1
    rw [← e1]
    exact start_take (onBlockProg n δt) rest
  have h0 := onBlock_exec n hN hδ
    (stateOf s (g.set64 .rsp (w + BitVec.ofNat 64 (8 * k))) f m1)
    ((pre ++ (onBlockProg n δt ++ rest)).toExecutable.addrOf (i + 1)) A B p a
    (Eq ((S.take (8 * k)).At w) ⋆ R) (by omega) (by omega) hB hac hbc
    ((get64_set64_ne _ _ (by decide)).trans hdi) ((get64_set64_ne _ _ (by decide)).trans hsi)
    hm2
  have h1 := Eventually.append_left (onBlockProg n δt) rest hown _ _ h0
  have h2 := Eventually.append_right pre (onBlockProg n δt ++ rest) hbound _ _ h1
  rw [haddr] at h2
  refine eventually_trans _ _ _ _ h2 ?_
  rintro ⟨st, pc⟩ ⟨hpc, hsp', hdf, hsv, hcase⟩
  dsimp only at hpc hsp' hdf hsv hcase
  subst hpc
  have hreg : st.regs.get64 .rbx = g.get64 .rbx ∧ st.regs.get64 .rbp = g.get64 .rbp ∧
      st.regs.get64 .r12 = g.get64 .r12 ∧ st.regs.get64 .r13 = g.get64 .r13 ∧
      st.regs.get64 .r14 = g.get64 .r14 ∧ st.regs.get64 .r15 = g.get64 .r15 :=
    ⟨congrArg UInt64.toBitVec hsv.1, congrArg UInt64.toBitVec hsv.2.1,
      congrArg UInt64.toBitVec hsv.2.2.1, congrArg UInt64.toBitVec hsv.2.2.2.1,
      congrArg UInt64.toBitVec hsv.2.2.2.2.1, congrArg UInt64.toBitVec hsv.2.2.2.2.2⟩
  have hsp1 : st.regs.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) :=
    hsp'.trans (add_qwords w k 1)
  rcases hcase with ⟨hax, j, hacc, hmem⟩ | ⟨hax, hrej, hmem⟩
  · refine done st st.regs st.status st.dmem _ hdf hreg hsp1 ?_ (.inl ⟨hax, j, hacc, rfl⟩)
    rw [top_cell w _ hS hSl, assoc_in, call_order]
    exact hmem
  · refine done st st.regs st.status st.dmem B hdf hreg hsp1 ?_ (.inr ⟨hax, hrej, rfl⟩)
    rw [hmem]
    exact hm1

/-! ## The metadata of the new block -/

/-- The registers the writing of the metadata writes. -/
@[expose] def nodeBlockMetadataRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r10]

/-- The memory of the copy from the block argument. -/
private theorem copy_first (B A D T S X : Mem 64 → Prop) :
    (B ⋆ (A ⋆ (D ⋆ (T ⋆ (S ⋆ X))))) = A ⋆ (B ⋆ (S ⋆ (D ⋆ (T ⋆ X)))) := by ac_rfl

/-- The memory of the copy from the AC payload argument, from that of the copy before. -/
private theorem copy_second (A B S D X : Mem 64 → Prop) :
    (A ⋆ (B ⋆ (S ⋆ (D ⋆ X)))) = D ⋆ (B ⋆ (S ⋆ (A ⋆ X))) := by ac_rfl

/-- The memory of the call again, after the two copies. -/
private theorem copy_back (B D S A T X : Mem 64 → Prop) :
    (B ⋆ (D ⋆ (S ⋆ (A ⋆ (T ⋆ X))))) = B ⋆ (A ⋆ (D ⋆ (T ⋆ (S ⋆ X)))) := by ac_rfl

/-- The metadata of a block the concrete state has room for is inside the concrete state. -/
private theorem meta_fits {N M : Nat} (h : N < 16) (hM : M = 786774 + 117 * N) :
    8 * (M + 117) ≤ 6310912 := by omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The metadata of the new block**: after the call of the procedure of the block handler, with
the stack pointer at the frame `T`, whose quadword 98 holds the number `N` of the blocks before the
call. When `rax` holds 0 the call goes to its way out (`.LnodeBlockNone`). Else the metadata of the
block `N` of the concrete state is written (`MetadataWritten`); the two calls of `.Lcopy` write
their return address in the last quadword of the stack `S`. -/
theorem nodeOnBlock_metadata {n bc N : Nat} {T S : List UInt8} {q w : BitVec 64}
    (hQ : HasAt P (nodeOnBlockCode n) b) (hCP : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))))
    (hB : B.length = 6310912) (hA : A.length = argBytes) (hD : D.length = 8 * payloadQwords)
    (hT : T.length = 395096) (hS : S.length = 8 * 1519)
    (hq : q = w + BitVec.ofNat 64 (8 * 1519)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (h14 : g.get64 .r14 = a) (h15 : g.get64 .r15 = d)
    (hN : (qwordAt T 98).toNat = N) (hN16 : N < 16)
    (out : g.get64 .rax = 0#64 → ∀ f' : StatusFlags,
      Runs ⟨stateOf s g f' m, (exe).addrOf (b + 75)⟩)
    (done : g.get64 .rax ≠ 0#64 → ∀ (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64)
      (B' S' : List UInt8), Keeps nodeBlockMetadataRegs g g' →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (A.At a) ⋆ (Eq (D.At d) ⋆ (Eq (T.At q) ⋆
        (Eq (S'.At w) ⋆ R))))) →
      S'.length = 8 * 1519 → MetadataWritten A D B B' N →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 63)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 44)⟩ := by
  have hAl : A.length = 432 := hA
  have hDl : D.length = 520 := hD
  have hNone : P.findIdx? (·.isLabel ".LnodeBlockNone") = some (b + 75) := hQ.label _ 75 rfl
  refine test_step (hQ.code 44 _ rfl) rfl fun f1 hz =>
    jz_step _ (hQ.code 45 _ rfl) hNone hz (fun h0 => out h0 f1) fun hne => ?_
  obtain ⟨M, hM⟩ : ∃ M, M = 786774 + 117 * N := ⟨_, rfl⟩
  have hMb : 8 * (M + 117) ≤ 6310912 := meta_fits hN16 hM
  have hmT := hm
  rw [fourth_first] at hmT
  have hmA := swap hm
  -- The index of the new block, and the address of its metadata.
  refine mov_step (hQ.code 46 _ rfl) (reads_mem (X := T) (p := q) 98 hmT (by rw [hT]; decide)
    (by rw [hT]; decide) (addr_of hsp rfl) rfl) ?_
  refine const_step (hQ.code 47 _ rfl) (c := 117#64) rfl ?_
  refine mulx_step (hQ.code 48 _ rfl) (x := qwordAt T 98) (y := 117#64)
    (w := BitVec.ofNat 64 (117 * N))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [toNat_small (by omega), hN, show (117#64 : BitVec 64).toNat = 117 from rfl])
    fun hi => ?_
  refine lea_index_step (hQ.code 49 _ rfl) (v := p + BitVec.ofNat 64 (8 * M))
    (by
      rw [hM]
      exact addr_index (by reg_read; exact hbx) (by reg_read) rfl) ?_
  -- Its slot.
  refine mov_step (hQ.code 50 _ rfl) (reads_mem (X := A) (p := a) 3 hmA (by omega) (by omega)
    (addr_of (by reg_read; exact h14) rfl) rfl) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps [.rax, .rcx, .rdx, .r8, .r10] g g1 := by
    rw [e1]
    exact ((((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _
  have hax1 : g1.get64 .rax = qwordAt A 3 := by rw [e1]; reg_read
  have h101 : g1.get64 .r10 = p + BitVec.ofNat 64 (8 * M) := by rw [e1]; reg_read
  clear e1
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (1518 + 1)) :=
    ((hk1 .rsp (by decide)).trans hsp).trans hq
  refine store_step M (hQ.code 51 _ rfl) hm (by rw [hB]; omega) (by rw [hB]; decide)
    (addr_add (b := 0) h101 rfl) hax1 fun m1 hm1 => ?_
  have hB1 : (setQword B M (qwordAt A 3)).length = 6310912 :=
    (length_setQword _ (by rw [hB]; omega)).trans hB
  -- The attestations it carries.
  refine lea_step (hQ.code 52 _ rfl) (v := a + BitVec.ofNat 64 (8 * 5))
    (addr_of ((hk1 .r14 (by decide)).trans h14) rfl) ?_
  refine lea_step (hQ.code 53 _ rfl) (v := p + BitVec.ofNat 64 (8 * (M + 1)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans h101) rfl) ?_
  refine const_step (hQ.code 54 _ rfl) (c := BitVec.ofNat 64 49) rfl ?_
  rw [copy_first] at hm1
  refine call_copy (hQ.code 55 _ rfl) hCP (k := 1518) (a := 5) (d := M + 1) (n := 49) hm1
    (by rw [hAl]; decide) (by rw [hB1]; decide) (by rw [hS]; decide)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [hAl]) (by rw [hB1]; omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hsp1)))
    (by rw [hS]) fun g2 f2 m2 B2 S2 hk2 hm2 hS2 hc2 => ?_
  have hB2 : B2.length = 6310912 := hc2.length.trans hB1
  have hS2l : S2.length = 8 * 1519 := hS2.1.trans hS
  have h102 : g2.get64 .r10 = p + BitVec.ofNat 64 (8 * M) :=
    (hk2 .r10 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h101)))
  have h152 : g2.get64 .r15 = d :=
    (hk2 .r15 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
        ((hk1 .r15 (by decide)).trans h15))))
  have hsp2 : g2.get64 .rsp = w + BitVec.ofNat 64 (8 * (1518 + 1)) :=
    (hk2 .rsp (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hsp1)))
  -- Its declared head votes.
  refine mov_step (hQ.code 56 _ rfl) (reads_reg (v := d + BitVec.ofNat 64 (8 * 0))
    (h152.trans (BitVec.add_zero d).symm)) ?_
  refine lea_step (hQ.code 57 _ rfl) (v := p + BitVec.ofNat 64 (8 * (M + 50)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans h102) rfl) ?_
  refine const_step (hQ.code 58 _ rfl) (c := BitVec.ofNat 64 65) rfl ?_
  rw [copy_second] at hm2
  refine call_copy (hQ.code 59 _ rfl) hCP (k := 1518) (a := 0) (d := M + 50) (n := 65) hm2
    (by rw [hDl]; decide) (by rw [hB2]; decide) (by rw [hS2l]; decide)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [hDl]) (by rw [hB2]; omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hsp2)))
    (by rw [hS2l]) fun g3 f3 m3 B3 S3 hk3 hm3 hS3 hc3 => ?_
  have hB3 : B3.length = 6310912 := hc3.length.trans hB2
  have h103 : g3.get64 .r10 = p + BitVec.ofNat 64 (8 * M) :=
    (hk3 .r10 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h102)))
  -- The time it was received: −∞.
  refine clear_step (hQ.code 60 _ rfl) fun f4 => ?_
  refine store_step (M + 115) (hQ.code 61 _ rfl) (swap hm3) (by rw [hB3]; omega)
    (by rw [hB3]; decide) (addr_add ((get64_set64_ne _ _ (by decide)).trans h103) rfl)
    (get64_set64_self _ _ _) fun m4 hm4 => ?_
  have hB4 : (setQword B3 (M + 115) 0#64).length = 6310912 :=
    (length_setQword _ (by rw [hB3]; omega)).trans hB3
  refine store_step (M + 116) (hQ.code 62 _ rfl) hm4 (by rw [hB4]; omega)
    (by rw [hB4]; decide) (addr_add ((get64_set64_ne _ _ (by decide)).trans h103) rfl)
    (get64_set64_self _ _ _) fun m5 hm5 => ?_
  rw [copy_back] at hm5
  have e5 : ∀ x, x ≠ M + 115 → x ≠ M + 116 →
      qwordAt (setQword (setQword B3 (M + 115) 0#64) (M + 116) 0#64) x = qwordAt B3 x :=
    fun x h1 h2 => (qwordAt_setQword_ne _ (by rw [hB4]; omega) h2).trans
      (qwordAt_setQword_ne _ (by rw [hB3]; omega) h1)
  refine done hne _ _ _ _ _ ?_ hm5 (hS3.1.trans hS2l) ?_
  · have k1 : Keeps nodeBlockMetadataRegs g g1 := hk1.mono (by decide)
    have k2 : Keeps nodeBlockMetadataRegs g g2 :=
      (((k1.set (by decide) _).set (by decide) _).set (by decide) _).trans
        (hk2.mono (by decide))
    have k3 : Keeps nodeBlockMetadataRegs g g3 :=
      (((k2.set (by decide) _).set (by decide) _).set (by decide) _).trans
        (hk3.mono (by decide))
    exact k3.set (by decide) _
  · subst hM
    refine ⟨(length_setQword _ (by rw [hB4]; omega)).trans (hB4.trans hB.symm), ?_,
      fun j hj => ?_, fun j hj => ?_, ⟨?_, ?_⟩, fun x hx => ?_⟩
    · exact (e5 _ (by omega) (by omega)).trans ((hc3.rest _ (.inl (by omega))).trans
        ((hc2.rest _ (.inl (by omega))).trans (qwordAt_setQword_self _ (by rw [hB]; omega))))
    · exact (e5 _ (by omega) (by omega)).trans ((hc3.rest _ (.inl (by omega))).trans
        (hc2.copied j hj))
    · exact ((e5 _ (by omega) (by omega)).trans (hc3.copied j hj)).trans
        (by rw [Nat.zero_add])
    · exact (qwordAt_setQword_ne _ (by rw [hB4]; omega) (by omega)).trans
        (qwordAt_setQword_self _ (by rw [hB3]; omega))
    · exact qwordAt_setQword_self _ (by rw [hB4]; omega)
    · exact (e5 x (by omega) (by omega)).trans ((hc3.rest x (by omega)).trans
        ((hc2.rest x (by omega)).trans (qwordAt_setQword_ne _ (by rw [hB]; omega) (by omega))))

/-! ## The call of `ac_on_block` -/

/-- The registers the call of the procedure of `ac_on_block` writes. -/
@[expose] def nodeBlockAcRegs : List Reg64 := .rdi :: .rsi :: lockRegs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The call of the procedure of `ac_on_block`**: after the metadata, with the time `τ` in `rbp`,
the validator `v` in `r12`, its vote permission `pm` in `r13` and the block argument `A` in `r14`,
the call passes them, the slot it kept in the quadword 0 of its frame `T` and the root of the block,
and the procedure returns to the directive after the call with the stack pointer and the registers
it does not write as they were. What it leaves is what `acOnBlock_exec` says, for the concrete state
`B`, which satisfies the representation invariant and has a block with the root of `F`. -/
theorem nodeOnBlock_ac (sp : AC.ACParams) {Δ ba : Nat} {T S : List UInt8} {q w τ v pm : BitVec 64}
    (hΔ : sp.Δ = (Δ : Int)) (hΔl : Δ < 2 ^ 64) (hn : sp.n ≤ validatorLimit)
    (hk : sp.k ≤ lockWindowLimit) (hcm : sp.committeeSize < 2 ^ 64) (hcc : sp.c < 2 ^ 64)
    (hQ : HasAt P (nodeOnBlockCode sp.n) b) (hAC : HasAt P (acOnBlockCode Δ sp.k sp.n) ba)
    (vp : VoteParts P Δ sp.k sp.c sp.n sp.committeeSize sp.optimistic)
    {pre rest : Program} (hpre : pre.length = ba + 1 + 9)
    (hP : P = pre ++ (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest))
    (hreject : (".LacOnBlock" ++ "Refuse") ∈
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest : Program))
    (hbound : (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest : Program).usedLabels ⊆
      Kraken.Program.labels (slotCheck Δ sp.k (".LacOnBlock" ++ "Refuse") ++ rest : Program))
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (A.At a) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R))))
    (hB : B.length = 6310912) (hI : InvNode sp.n B)
    (hF : ∃ i, i < blockCount B ∧ blockRoot B i = rootF B) (hA : A.length = argBytes)
    (hT : T.length = 395096) (hS : S.length = 8 * 1519)
    (hq : q = w + BitVec.ofNat 64 (8 * 1519)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p) (hbp : g.get64 .rbp = τ) (h12 : g.get64 .r12 = v)
    (h13 : g.get64 .r13 = pm) (h14 : g.get64 .r14 = a)
    (done : ∀ (s1 : MachineData) (g1 : Reg64s) (f1 : StatusFlags) (m1 : Mem 64)
      (B' S' : List UInt8), s1.df = s.df → Keeps nodeBlockAcRegs g g1 →
      B'.length = 6310912 → S'.length = 8 * 1519 →
      (m1 =⋆ Eq (B'.At p) ⋆ (Eq (A.At a) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ R)))) →
      ((g1.get64 .rax = 0#64 ∧ g1.get64 .rdx = 0#64 ∧ B' = B ∧
          ¬ (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat (qwordAt T 0).toNat ∧
            v.toNat < sp.n)) ∨
        (SlotPasses Δ sp.k (qwordAt B acAt).toNat τ.toNat (qwordAt T 0).toNat ∧
          ∃ hv : v.toNat < sp.n, AcOnBlockLeft sp B B' (qwordAt T 0) τ pm (qwordAt A 0)
            ⟨v.toNat, hv⟩ (g1.get64 .rax) (g1.get64 .rdx))) →
      Runs ⟨stateOf s1 g1 f1 m1, (exe).addrOf (b + 70)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 63)⟩ := by
  have hAl : A.length = 432 := hA
  have hmA := swap hm
  have hmT := hm
  rw [third_first] at hmT
  have hmS := hm
  rw [fourth_first] at hmS
  -- The arguments.
  refine mov_step (hQ.code 63 _ rfl) (reads_reg hbx) ?_
  refine mov_step (hQ.code 64 _ rfl)
    (reads_reg ((get64_set64_ne _ _ (by decide)).trans hbp)) ?_
  refine mov_step (hQ.code 65 _ rfl) (reads_mem (X := T) (p := q) 0 hmT (by rw [hT]; decide)
    (by rw [hT]; decide)
    (addr_of ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      hsp)) rfl) rfl) ?_
  refine mov_step (hQ.code 66 _ rfl) (reads_reg (v := v) (by reg_read; exact h12)) ?_
  refine mov_step (hQ.code 67 _ rfl) (reads_reg (v := pm) (by reg_read; exact h13)) ?_
  refine mov_step (hQ.code 68 _ rfl) (reads_mem (X := A) (p := a) 0 hmA (by omega) (by omega)
    (addr_of (by reg_read; exact h14) rfl) rfl) ?_
  refine regs_named fun g1 e1 => ?_
  have hk1 : Keeps (.rsp :: nodeBlockAcRegs) g g1 := by
    rw [e1]
    exact ((((((Keeps.refl _ g).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _).set (by decide) _).set (by decide) _
  have hdi1 : g1.get64 .rdi = p := by rw [e1]; reg_read
  have hsi1 : g1.get64 .rsi = τ := by rw [e1]; reg_read
  have hdx1 : g1.get64 .rdx = qwordAt T 0 := by rw [e1]; reg_read
  have hcx1 : g1.get64 .rcx = v := by rw [e1]; reg_read
  have h81 : g1.get64 .r8 = pm := by rw [e1]; reg_read
  have h91 : g1.get64 .r9 = qwordAt A 0 := by rw [e1]; reg_read
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (1518 + 1)) := by
    rw [e1]; reg_read; exact hsp.trans hq
  clear e1
  -- The call.
  refine call_step _ (hQ.code 69 _ rfl) (hAC.label _ 0 rfl) hmS (by rw [hS])
    (by rw [hS]; decide) hsp1 fun m1 hm1 => ?_
  refine eventually_trans _ _ _ _ (acOnBlock_exec
    (post := fun x => Eventually (step1 exe) post x) sp hΔ hΔl hn hk hcm hcc hAC vp hpre hP
    hreject hbound (stateOf s (g1.set64 .rsp (w + BitVec.ofNat 64 (8 * 1518))) f m1)
    ((exe).addrOf (b + 69 + 1)) B p (qwordAt T 0) τ v pm (qwordAt A 0)
    (Eq (A.At a) ⋆ (Eq (T.At q) ⋆ R)) hB hI hF
    ((get64_set64_ne _ _ (by decide)).trans hdi1) ((get64_set64_ne _ _ (by decide)).trans hsi1)
    ((get64_set64_ne _ _ (by decide)).trans hdx1) ((get64_set64_ne _ _ (by decide)).trans hcx1)
    ((get64_set64_ne _ _ (by decide)).trans h81) ((get64_set64_ne _ _ (by decide)).trans h91)
    (call_stack (k := 1518) hS (by rw [hS]; decide) hm1) ?_) fun _ h => h
  intro st B' hdf hkeep hsp' hB' hmem hcase
  obtain ⟨S', hS', hmem'⟩ := return_stack (k := 1518) (w := w)
    (r := w + BitVec.ofNat 64 (8 * 1518)) rfl (by decide) hmem
  rw [← fourth_first] at hmem'
  have hspq : st.regs.get64 .rsp = g.get64 .rsp :=
    (hsp'.trans (add_qwords w 1518 1)).trans (hsp.trans hq).symm
  have hkk : Keeps (.rsp :: nodeBlockAcRegs) g st.regs :=
    (hk1.set (by decide) _).trans (hkeep.mono (by decide))
  exact done st st.regs st.status st.dmem B' S' hdf (hkk.restore hspq) hB' hS' hmem' hcase

/-! ## The way out -/

/-- **The way out of a call that adds no block**: from `.LnodeBlockNone`, the two registers of the
result are cleared. -/
theorem nodeOnBlock_none {n : Nat} (hQ : HasAt P (nodeOnBlockCode n) b)
    (done : ∀ (g' : Reg64s) (f' : StatusFlags), Keeps [.rax, .rdx] g g' →
      g'.get64 .rax = 0#64 → g'.get64 .rdx = 0#64 →
      Runs ⟨stateOf s g' f' m, (exe).addrOf (b + 78)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 75)⟩ :=
  label_step (hQ.code 75 _ rfl) (clear_step (hQ.code 76 _ rfl) fun _ =>
    clear_step (hQ.code 77 _ rfl) fun f2 => done _ f2 (by keeps_set)
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
      (get64_set64_self _ _ _))

/-- **After the procedure of `ac_on_block`**: when it returned another quadword than 0, the call
goes to its end with the result as it is. When it returned 0, the quadwords that adding a block can
write go back from the copy in the frame `T` (`.LblockRestore`, `BlockRestored`), and the two
registers of the result are cleared. -/
theorem nodeOnBlock_back {n br bc : Nat} {T S : List UInt8} {q w : BitVec 64}
    (hQ : HasAt P (nodeOnBlockCode n) b) (hBR : HasAt P blockRestore br)
    (hCP : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length = 395096) (hS : S.length = 8 * 1519)
    (hq : q = w + BitVec.ofNat 64 (8 * 1519)) (hsp : g.get64 .rsp = q)
    (hbx : g.get64 .rbx = p)
    (keep : g.get64 .rax ≠ 0#64 → ∀ f' : StatusFlags,
      Runs ⟨stateOf s g f' m, (exe).addrOf (b + 78)⟩)
    (back : g.get64 .rax = 0#64 → ∀ (g' : Reg64s) (f' : StatusFlags) (m' : Mem 64)
      (B' S' : List UInt8), Keeps (.rdi :: .r11 :: blockCopyRegs) g g' →
      g'.get64 .rax = 0#64 → g'.get64 .rdx = 0#64 →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ R))) → S'.length = 8 * 1519 →
      BlockRestored T B B' 1 → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 78)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 70)⟩ := by
  have hOut : P.findIdx? (·.isLabel ".LnodeBlockOut") = some (b + 78) := hQ.label _ 78 rfl
  refine test_step (hQ.code 70 _ rfl) rfl fun f1 hz =>
    jnz_step _ (hQ.code 71 _ rfl) hOut hz (fun hne => keep hne f1) fun h0 => ?_
  refine mov_step (hQ.code 72 _ rfl) (reads_reg hbx) ?_
  refine lea_step (hQ.code 73 _ rfl) (v := q + BitVec.ofNat 64 (8 * 1))
    (addr_of ((get64_set64_ne _ _ (by decide)).trans hsp) rfl) ?_
  refine call_blockRestore (hQ.code 74 _ rfl) hBR hCP (k := 1517) (c := 1) hm hB
    (by rw [hT]; decide) (by rw [hS]; decide)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [hT])
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (hsp.trans hq)))
    (by rw [hS]) fun g2 f2 m2 B2 S2 hk2 hm2 hS2 hrs => ?_
  refine nodeOnBlock_none hQ fun g3 f3 hk3 hax hdx => ?_
  exact back h0 g3 f3 m2 B2 S2
    (((((Keeps.refl _ g).set (by decide) _).set (by decide) _).trans (hk2.mono (by decide))).trans
      (hk3.mono (by decide)))
    hax hdx hm2 (hS2.1.trans hS) hrs

/-- **The end of the call**: from `.LnodeBlockOut`, the stack pointer goes back above the frame,
the callee-saved registers of the caller, `g0`, come back from the stack `U`, and the call returns
with `rax` and `rdx` as they are. -/
theorem nodeOnBlock_out {n : Nat} {g0 : Reg64s} {l : List Reg64} {ra : Int64} {q : BitVec 64}
    (hQ : HasAt P (nodeOnBlockCode n) b) (hm : m =⋆ Eq (U.At u) ⋆ R)
    (hU : SavedOnStack U g0) (hra : qwordAt U 6 = ra.toBitVec)
    (hu : u = q + BitVec.ofNat 64 395096) (hsp : g.get64 .rsp = q)
    (hg : Keeps (savedRegs ++ .rsp :: l) g0 g)
    (done : ∀ (g' : Reg64s) (f' : StatusFlags), Keeps (.rsp :: l) g0 g' →
      g'.get64 .rax = g.get64 .rax → g'.get64 .rdx = g.get64 .rdx →
      g'.get64 .rsp = u + BitVec.ofNat 64 (8 * 7) → Runs ⟨stateOf s g' f' m, ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf (b + 78)⟩ := by
  refine label_step (hQ.code 78 _ rfl) (add_const_step (hQ.code 79 _ rfl)
    (w := u + BitVec.ofNat 64 (8 * 0)) (by rw [hsp, hu]; exact (BitVec.add_zero _).symm)
    fun f1 => label_step (hQ.code 80 _ rfl) ?_)
  refine pop_saved (i := b + 81) (l := l) (hQ.code 81 _ rfl) (hQ.code 82 _ rfl)
    (hQ.code 83 _ rfl) (hQ.code 84 _ rfl) (hQ.code 85 _ rfl) (hQ.code 86 _ rfl)
    (hQ.code 87 _ rfl) hm hU hra (get64_set64_self _ _ _)
    (hg.set (List.mem_append_right _ (List.mem_cons_self ..)) _) fun g' hg' hsame hsp' => ?_
  exact done g' f1 hg'
    ((hsame .rax (by decide)).trans (get64_set64_ne _ _ (by decide)))
    ((hsame .rdx (by decide)).trans (get64_set64_ne _ _ (by decide))) hsp'

end

end GoldilocksAsm
