module

public import GoldilocksAsm.Common.Ac.Subroutines.Blocks
import GoldilocksAsm.Common.Ac.Subroutines.BlockTable

/-! # The move of `latest_confirmed`

The execution of `.LupdateLatest` (`Common/Ac/Program.lean`) in kraken's semantics, in any program
that has it and `.LblockIndex`: `latest_confirmed` of the concrete state becomes the root of a
block, unless it is the root of a block that has the block as an ancestor (`latestBytes`). Nothing
in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

-- The unifier is not to multiply out the place of a block.
attribute [local irreducible] blockAt

/-- What `.LupdateLatest` leaves for the block at the index `d`: the concrete state as it was when
`latest_confirmed` is the root of a block that has the block as an ancestor, and else with
`latest_confirmed` the root of the block. -/
@[expose] def latestBytes (B : List UInt8) (d : Nat) : List UInt8 :=
  if indexOf B (qwordAt B 788859) < blockCount B ∧
      anc (tree B) (blockRoot B d) (blockRoot B (indexOf B (qwordAt B 788859))) = true then B
  else setQword B 788859 (qwordAt B (blockAt d))

-- The place of `latest_confirmed`.
example : latestConfirmedAt = 788859 := rfl

theorem length_latestBytes {B : List UInt8} (hB : B.length = 6310912) (d : Nat) :
    (latestBytes B d).length = B.length := by
  unfold latestBytes
  split
  · rfl
  · exact length_setQword _ (by omega)

/-- `.LupdateLatest` writes no quadword but `latest_confirmed`. -/
theorem qwordAt_latestBytes {B : List UInt8} (hB : B.length = 6310912) (d : Nat) {j : Nat}
    (hj : j ≠ 788859) : qwordAt (latestBytes B d) j = qwordAt B j := by
  unfold latestBytes
  split
  · rfl
  · exact qwordAt_setQword_ne _ (by omega) hj

/-- The registers `.LupdateLatest` writes. -/
@[expose] def latestRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bi : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.LupdateLatest`**: `latest_confirmed` moves to the block at the index in `rdx`, unless it is
the root of a block that has the block as an ancestor. The stack has room for the return address of
`.LblockIndex` below that of the subroutine. -/
theorem updateLatest_exec (hQ : HasAt P updateLatest b) (hI : HasAt P blockIndex bi)
    (h : Setup p q w R g m B T S (k + 1)) (hT : IsTable B T) {d : Nat}
    (hdx : g.get64 .rdx = BitVec.ofNat 64 d) (hd : d < blockCount B) (hc : blockCount B ≤ 16)
    (hk : 8 * (k + 2) ≤ S.length) (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' S', Keeps (.rsp :: latestRegs) g g' →
      Setup p q w R g' m' (latestBytes B d) T S' (k + 2) → SameAbove (k + 1) S S' →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hB := h.stateLength
  -- The return.
  have fin : ∀ g' f' m' B' S', Keeps latestRegs g g' → Setup p q w R g' m' B' T S' (k + 1) →
      SameAbove (k + 1) S S' → B' = latestBytes B d →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 13)⟩ := by
    intro g' f' m' B' S' hg h' hS' e
    subst e
    refine label_step (hQ.code 13 _ rfl) (return_sub (hQ.code 14 _ rfl) h'
      (by rw [hS'.1]; exact hk) ((hS'.2 (k + 1) (Nat.le_refl _)).trans hra) fun h2 => ?_)
    exact done _ _ _ _ ((hg.mono (by decide)).set (by decide) _) h2 hS'
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl) hdx ?_)
  refine mov_step (hQ.code 2 _ rfl) (reads_mem 788859 h.mem (by omega) h.stateLe
    (addr_of ((get64_set64_ne _ _ (by decide)).trans h.rdi) rfl) rfl) ?_
  refine call_blockIndex (hQ.code 3 _ rfl) hI
    (h.keeps (l := [.r9, .rdx]) (by keeps_set) (by decide)) (get64_set64_self _ _ _) hc
    (by omega) fun g1 f1 m1 S1 hg1 h1 hS1 hax1 => ?_
  have he16 := indexOf_le hc (qwordAt B 788859)
  have hk1 : Keeps latestRegs g g1 :=
    Keeps.trans (by unfold latestRegs; keeps_set) (hg1.mono (by decide))
  have h91 : g1.get64 .r9 = BitVec.ofNat 64 d :=
    (hg1 .r9 (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
  have hTl := h1.tableLength
  generalize hev : indexOf B (qwordAt B 788859) = e at hax1 he16
  have hTe := hT.entry e he16
  refine const_step (hQ.code 4 _ rfl) (c := 1#64) rfl ?_
  refine shlx_step (hQ.code 5 _ rfl) (x := 1#64) (k := d) (get64_set64_self _ _ _)
    ((congrArg BitVec.toNat ((get64_set64_ne _ _ (by decide)).trans h91)).trans
      (toNat_small (by omega))) (by omega) ?_
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps latestRegs g g2 := by
    rw [e2]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hk1
  have h2 : Setup p q w R g2 m1 B T S1 (k + 1) := by
    rw [e2]; exact h1.keeps (l := [.rcx]) (by keeps_set) (by decide)
  have hcx2 : g2.get64 .rcx = 1#64 <<< d := by rw [e2]; reg_read
  have hax2 : g2.get64 .rax = BitVec.ofNat 64 e := by rw [e2]; reg_read; exact hax1
  have h92 : g2.get64 .r9 = BitVec.ofNat 64 d := by rw [e2]; reg_read; exact h91
  clear e2
  refine test_bits_step (hQ.code 6 _ rfl) (reads_reg hcx2)
    (reads_index e h2.table (by omega) h2.tableLe (entry_addr h2.rsi hax2) rfl) fun f2 hz => ?_
  refine jnz_step _ (hQ.code 7 _ rfl) (hQ.label _ 13 rfl) hz (fun hne => ?_) fun h0 => ?_
  · -- The block is an ancestor of the block of `latest_confirmed`, which stays.
    have hin := Classical.not_not.1 (mt (hTe.test' (by omega)).2 hne)
    exact fin _ _ _ _ _ hk2 h2 hS1
      (by unfold latestBytes; rw [hev, ite_eq_left ⟨hin.2.1, hin.2.2⟩])
  · have hno := (hTe.test' (by omega)).1 h0
    refine move_step (hQ.code 8 _ rfl) h92 ?_
    refine const_step (hQ.code 9 _ rfl) (c := BitVec.ofNat 64 49167) rfl ?_
    refine mulx_step (hQ.code 10 _ rfl) (x := BitVec.ofNat 64 d) (y := BitVec.ofNat 64 49167)
      (w := BitVec.ofNat 64 (49167 * d))
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
      (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)])
      fun u => ?_
    refine regs_named fun g4 e4 => ?_
    have hk4 : Keeps latestRegs g g4 := by
      rw [e4]
      repeat (refine Keeps.set ?_ (by decide) _)
      exact hk2
    have h4 : Setup p q w R g4 m1 B T S1 (k + 1) := by
      rw [e4]; exact h2.keeps (l := [.rdx, .rcx, .r8]) (by keeps_set) (by decide)
    have hcx4 : g4.get64 .rcx = BitVec.ofNat 64 (49167 * d) := by rw [e4]; reg_read
    clear e4
    refine mov_step (hQ.code 11 _ rfl) (reads_index (102 + 49167 * d) h4.mem (by omega)
      h4.stateLe (addr_index (b := 102) (i := 49167 * d) h4.rdi hcx4 rfl) rfl) ?_
    refine store_step 788859 (hQ.code 12 _ rfl) h4.mem (by omega) h4.stateLe
      (addr_of ((get64_set64_ne _ _ (by decide)).trans h4.rdi) rfl) (get64_set64_self _ _ _)
      fun m5 hm5 => ?_
    exact fin _ _ _ _ _ (hk4.set (by decide) _)
      ((h4.keeps (l := [.rax]) (by keeps_set) (by decide)).setState hm5
        (length_setQword _ (by omega))) hS1
      (by
        unfold latestBytes
        rw [hev, ite_eq_right (fun hh => hno ⟨hd, hh.1, hh.2⟩), blockAt_eq])

/-- A call of `.LupdateLatest`. -/
theorem call_updateLatest {i : Nat} (hd' : P[i]? = some (callTo ".LupdateLatest"))
    (hQ : HasAt P updateLatest b) (hI : HasAt P blockIndex bi)
    (h : Setup p q w R g m B T S (k + 2)) (hT : IsTable B T) {d : Nat}
    (hdx : g.get64 .rdx = BitVec.ofNat 64 d) (hd : d < blockCount B) (hc : blockCount B ≤ 16)
    (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' S', Keeps latestRegs g g' →
      Setup p q w R g' m' (latestBytes B d) T S' (k + 2) → SameAbove (k + 2) S S' →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ :=
  call_sub _ hd' (hQ.label _ 0 rfl) h hk fun m' S' h' hS hra =>
    updateLatest_exec hQ hI h' hT ((get64_set64_ne _ _ (by decide)).trans hdx) hd hc
      (by rw [hS.1]; exact hk) hra fun g2 f2 m2 S2 hg2 h2 hS2 =>
      done _ _ _ _ ((((Keeps.refl (.rsp :: latestRegs) g).set (by decide) _).trans hg2).restore
        (h2.rsp.trans h.rsp.symm)) h2 (hS.trans (hS2.mono (Nat.le_succ _)))

end

end GoldilocksAsm
