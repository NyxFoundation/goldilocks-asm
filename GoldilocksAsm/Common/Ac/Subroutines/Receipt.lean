module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks

/-! # The receipt of a block

The execution of `.LblockReceipt` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it and `.LblockIndex`: the block of the concrete state with a root, when there is one, gets
a finite time as the time it was received (`receiptBytes`). Nothing in this file defines how an
instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The concrete state with the block at the index `d` received at the time `t`: the kind of the
time is 1, for a finite time. -/
@[expose] def receivedBytes (B : List UInt8) (d : Nat) (t : BitVec 64) : List UInt8 :=
  setQword (setQword B (786889 + 117 * d) 1#64) (786890 + 117 * d) t

/-- What `.LblockReceipt` leaves for the root `r` and the time `t`: the concrete state as it was
when no block has the root, and else with the block received at `t`. -/
@[expose] def receiptBytes (B : List UInt8) (r t : BitVec 64) : List UInt8 :=
  if indexOf B r = 16 then B else receivedBytes B (indexOf B r) t

-- The kind of the time of the receipt of the first block, and the quadwords of an item.
example : metaAt 0 + metaStampAt = 786889 ∧ metaQwords = 117 := ⟨rfl, rfl⟩

/-- The registers `.LblockReceipt` writes. -/
@[expose] def receiptRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.LblockReceipt`**: the block with the root in `rdx`, when the concrete state has one, is
received at the time in `rcx`. The stack has room for the return address of `.LblockIndex` below
that of the subroutine. -/
theorem blockReceipt_exec (hQ : HasAt P blockReceipt b) (hI : HasAt P blockIndex bi)
    (h : Setup p q w R g m B T S (k + 1)) {r t : BitVec 64} (hdx : g.get64 .rdx = r)
    (hcx : g.get64 .rcx = t) (hc : blockCount B ≤ 16) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' S', Keeps (.rsp :: receiptRegs) g g' →
      Setup p q w R g' m' (receiptBytes B r t) T S' (k + 2) → SameAbove (k + 1) S S' →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hB := h.stateLength
  -- The return.
  have fin : ∀ g' f' m' B' S', Keeps receiptRegs g g' → Setup p q w R g' m' B' T S' (k + 1) →
      SameAbove (k + 1) S S' → B' = receiptBytes B r t →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 11)⟩ := by
    intro g' f' m' B' S' hg h' hS' e
    subst e
    refine label_step (hQ.code 11 _ rfl) (return_sub (hQ.code 12 _ rfl) h'
      (by rw [hS'.1]; exact hk) ((hS'.2 (k + 1) (Nat.le_refl _)).trans hra) fun h2 => ?_)
    exact done _ _ _ _ ((hg.mono (by decide)).set (by decide) _) h2 hS'
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl) hcx ?_)
  refine call_blockIndex (hQ.code 2 _ rfl) hI (h.keeps (l := [.r9]) (by keeps_set) (by decide))
    ((get64_set64_ne _ _ (by decide)).trans hdx) hc (by omega)
    fun g1 f1 m1 S1 hg1 h1 hS1 hax1 => ?_
  have hd16 := indexOf_le hc r
  have hk1 : Keeps receiptRegs g g1 :=
    Keeps.trans (by unfold receiptRegs; keeps_set) (hg1.mono (by decide))
  have h91 : g1.get64 .r9 = t := (hg1 .r9 (by decide)).trans (get64_set64_self _ _ _)
  refine cmp_const_step (hQ.code 3 _ rfl) hax1 (c := BitVec.ofNat 64 16) rfl fun f2 hz _ => ?_
  refine jz_step _ (hQ.code 4 _ rfl) (hQ.label _ 11 rfl) hz (fun he => ?_) fun hne => ?_
  · have hd' : indexOf B r = 16 := by
      have := congrArg BitVec.toNat he
      rwa [toNat_small (by omega), toNat_small (by decide)] at this
    exact fin _ _ _ _ _ hk1 h1 hS1 (by unfold receiptBytes; rw [ite_eq_left hd'])
  · have hd' : indexOf B r ≠ 16 := fun e => hne (by rw [e])
    generalize hdv : indexOf B r = d at hax1 hd16 hd'
    refine move_step (hQ.code 5 _ rfl) hax1 ?_
    refine const_step (hQ.code 6 _ rfl) (c := BitVec.ofNat 64 117) rfl ?_
    refine mulx_step (hQ.code 7 _ rfl) (x := BitVec.ofNat 64 d) (y := BitVec.ofNat 64 117)
      (w := BitVec.ofNat 64 (117 * d))
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)])
      fun u => ?_
    refine const_step (hQ.code 8 _ rfl) (c := 1#64) rfl ?_
    refine regs_named fun g4 e4 => ?_
    have hk4 : Keeps receiptRegs g g4 := by
      rw [e4]
      repeat (refine Keeps.set ?_ (by decide) _)
      exact hk1
    have h4 : Setup p q w R g4 m1 B T S1 (k + 1) := by
      rw [e4]; exact h1.keeps (l := [.rdx, .rcx, .r8, .rax]) (by keeps_set) (by decide)
    have hcx4 : g4.get64 .rcx = BitVec.ofNat 64 (117 * d) := by rw [e4]; reg_read
    have hax4 : g4.get64 .rax = 1#64 := by rw [e4]; reg_read
    have h94 : g4.get64 .r9 = t := by rw [e4]; reg_read; exact h91
    have l1 := length_setQword (B := B) (j := 786889 + 117 * d) 1#64 (by omega)
    refine store_index_step (786889 + 117 * d) (hQ.code 9 _ rfl) h4.mem (by omega) h4.stateLe
      (addr_index h4.rdi hcx4 rfl) hax4 fun m5 hm5 => ?_
    refine store_index_step (786890 + 117 * d) (hQ.code 10 _ rfl) hm5 (by omega) (by omega)
      (addr_index h4.rdi hcx4 rfl) h94 fun m6 hm6 => ?_
    exact fin _ _ _ _ _ hk4 (h4.setState hm6 (by rw [length_setQword _ (by omega), l1])) hS1
      (by unfold receiptBytes receivedBytes; rw [hdv, ite_eq_right hd'])

/-- A call of `.LblockReceipt`. -/
theorem call_blockReceipt {i : Nat} (hd' : P[i]? = some (callTo ".LblockReceipt"))
    (hQ : HasAt P blockReceipt b) (hI : HasAt P blockIndex bi)
    (h : Setup p q w R g m B T S (k + 2)) {r t : BitVec 64} (hdx : g.get64 .rdx = r)
    (hcx : g.get64 .rcx = t) (hc : blockCount B ≤ 16) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps receiptRegs g g' →
      Setup p q w R g' m' (receiptBytes B r t) T S' (k + 2) → SameAbove (k + 2) S S' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    blockReceipt_exec hQ hI h' ((get64_set64_ne _ _ (by decide)).trans hdx)
      ((get64_set64_ne _ _ (by decide)).trans hcx) hc (by rw [hS.1]; exact hk) hra
      fun g2 f2 m2 S2 hg2 h2 hS2 =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: receiptRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _)))

end

end GoldilocksAsm
