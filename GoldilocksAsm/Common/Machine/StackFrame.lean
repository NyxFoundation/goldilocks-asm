module

public import GoldilocksAsm.Common.Machine.Qwords
public import Kraken.X64.Stack

/-! # The stack of a procedure, cut into parts

A procedure that keeps tables on its stack uses the stack below its return address in three parts:
at the bottom the part its subroutines use, then the tables, and at the top the registers it saves,
with the return address above them. `cut_stack` cuts the reserved stack of the calling convention
(`Reserve`) into these parts, and `join_stack` puts them together again. `StackArg` is an argument
the caller passes on the stack. Nothing here depends on the x86-64 instructions. -/

public section

namespace GoldilocksAsm

open Kraken.X64.Stack
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-- The reserved stack and the return address, as the stack of the subroutines (`S`, of `lo` bytes),
the tables (`T`, of `t` bytes), and the saved registers with the return address after them (`U`). -/
theorem cut_stack {m : Mem 64} {ra : Int64} {r : BitVec 64} {X : Mem 64 → Prop} (lo t j : Nat)
    (hl : lo + (t + (8 * j + 8)) ≤ 2 ^ 64)
    (h : m =⋆ RetCell ra r ⋆ (Reserve (lo + (t + 8 * j)) r ⋆ X)) :
    ∃ S T U : List UInt8, S.length = lo ∧ T.length = t ∧ U.length = 8 * j + 8 ∧
      qwordAt U j = ra.toBitVec ∧
      (m =⋆ Eq (S.At (r - BitVec.ofNat 64 (lo + (t + 8 * j)))) ⋆
        (Eq (T.At (r - BitVec.ofNat 64 (lo + (t + 8 * j)) + BitVec.ofNat 64 lo)) ⋆
          (Eq (U.At (r - BitVec.ofNat 64 (8 * j))) ⋆ X))) := by
  generalize hw : r - BitVec.ofNat 64 (lo + (t + 8 * j)) = w at h ⊢
  have hr : r = w + BitVec.ofNat 64 (lo + (t + 8 * j)) := by
    rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
  have hu : r - BitVec.ofNat 64 (8 * j) = w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t := by
    rw [hr, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have h1 : (RetCell ra r ⋆ (Owned (lo + (t + 8 * j)) w ⋆ X)) m := by rw [← hw]; exact h
  rw [Owned.split lo (t + 8 * j) w (by omega), Owned.split t (8 * j) _ (by omega)] at h1
  generalize hA : Owned lo w = A at h1
  generalize hB : Owned t (w + BitVec.ofNat 64 lo) = B at h1
  generalize hC : Owned (8 * j) (w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t) = C at h1
  rw [show (RetCell ra r ⋆ ((A ⋆ (B ⋆ C)) ⋆ X)) = A ⋆ (B ⋆ (C ⋆ (RetCell ra r ⋆ X))) by ac_rfl,
    ← hA] at h1
  obtain ⟨S, hS, h2⟩ := Owned.elim h1
  have h2 : (Eq (S.At w) ⋆ (B ⋆ (C ⋆ (RetCell ra r ⋆ X)))) m := h2
  generalize hA' : Eq (S.At w) = A' at h2
  rw [show (A' ⋆ (B ⋆ (C ⋆ (RetCell ra r ⋆ X)))) = B ⋆ (A' ⋆ (C ⋆ (RetCell ra r ⋆ X))) by ac_rfl,
    ← hB] at h2
  obtain ⟨T, hT, h3⟩ := Owned.elim h2
  have h3 : (Eq (T.At (w + BitVec.ofNat 64 lo)) ⋆ (A' ⋆ (C ⋆ (RetCell ra r ⋆ X)))) m := h3
  generalize hB' : Eq (T.At (w + BitVec.ofNat 64 lo)) = B' at h3
  rw [show (B' ⋆ (A' ⋆ (C ⋆ (RetCell ra r ⋆ X)))) = C ⋆ (A' ⋆ (B' ⋆ (RetCell ra r ⋆ X))) by ac_rfl,
    ← hC] at h3
  obtain ⟨c, hc, h4⟩ := Owned.elim h3
  generalize hra : Int.toBytes 8 ra.toBitVec.toInt = e
  have hcell : RetCell ra r = Eq (e.At r) := by rw [← hra]
  rw [hcell] at h4
  have he : e.length = 8 := by rw [← hra]; exact Int.toBytes_length _ _
  have h4 : (Eq (c.At (w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t)) ⋆
      (A' ⋆ (B' ⋆ (Eq (e.At r) ⋆ X)))) m := h4
  have hjoin := Mem.At_append_sep c e (w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t) (by omega)
  rw [hc, ← hu, BitVec.sub_add_cancel] at hjoin
  rw [← hu] at h4
  refine ⟨S, T, c ++ e, hS, hT, by rw [List.length_append, hc, he], ?_, ?_⟩
  · rw [qwordAt, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_of_length_le (by omega), ← hra]
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  · rw [hjoin, hA', hB']
    generalize Eq (c.At (r - BitVec.ofNat 64 (8 * j))) = C' at h4 ⊢
    generalize Eq (e.At r) = D at h4 ⊢
    show (A' ⋆ (B' ⋆ (C' ⋆ D ⋆ X))) m
    rw [show (A' ⋆ (B' ⋆ (C' ⋆ D ⋆ X))) = C' ⋆ (A' ⋆ (B' ⋆ (D ⋆ X))) by ac_rfl]
    exact h4

/-- The parts of the stack, put together again. -/
theorem join_stack {m : Mem 64} {r : BitVec 64} {X : Mem 64 → Prop} {lo t j : Nat}
    {S T U : List UInt8} (hl : lo + (t + (8 * j + 8)) ≤ 2 ^ 64) (hS : S.length = lo)
    (hT : T.length = t) (hU : U.length = 8 * j + 8)
    (h : m =⋆ Eq (S.At (r - BitVec.ofNat 64 (lo + (t + 8 * j)))) ⋆
      (Eq (T.At (r - BitVec.ofNat 64 (lo + (t + 8 * j)) + BitVec.ofNat 64 lo)) ⋆
        (Eq (U.At (r - BitVec.ofNat 64 (8 * j))) ⋆ X))) :
    m =⋆ Owned 8 r ⋆ (Reserve (lo + (t + 8 * j)) r ⋆ X) := by
  show (Owned 8 r ⋆ (Owned (lo + (t + 8 * j)) (r - BitVec.ofNat 64 (lo + (t + 8 * j))) ⋆ X)) m
  generalize hw : r - BitVec.ofNat 64 (lo + (t + 8 * j)) = w at h ⊢
  have hr : r = w + BitVec.ofNat 64 (lo + (t + 8 * j)) := by
    rw [← hw]; exact (BitVec.sub_add_cancel _ _).symm
  have hu : r - BitVec.ofNat 64 (8 * j) = w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t := by
    rw [hr, ← Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have hcut := Mem.At_append_sep (U.take (8 * j)) (U.drop (8 * j)) (r - BitVec.ofNat 64 (8 * j))
    (by rw [List.length_take, List.length_drop]; omega)
  have hc : (U.take (8 * j)).length = 8 * j := by rw [List.length_take]; omega
  have he : (U.drop (8 * j)).length = 8 := by rw [List.length_drop]; omega
  rw [List.take_append_drop, hc, BitVec.sub_add_cancel] at hcut
  rw [hcut, hu] at h
  rw [Owned.split lo (t + 8 * j) w (by omega), Owned.split t (8 * j) _ (by omega)]
  have h1 := Owned.intro h hS
  generalize Owned lo w = A at h1 ⊢
  have h1 : (A ⋆ (Eq (T.At (w + BitVec.ofNat 64 lo)) ⋆
      (Eq ((U.take (8 * j)).At (w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t)) ⋆
        Eq ((U.drop (8 * j)).At r) ⋆ X))) m := h1
  generalize hD : Eq ((U.drop (8 * j)).At r) = D at h1
  rw [show ∀ B' C' : Mem 64 → Prop, (A ⋆ (B' ⋆ (C' ⋆ D ⋆ X))) = B' ⋆ (A ⋆ (C' ⋆ D ⋆ X)) from
    fun B' C' => by ac_rfl] at h1
  have h2 := Owned.intro h1 hT
  generalize Owned t (w + BitVec.ofNat 64 lo) = B at h2 ⊢
  rw [show ∀ C' : Mem 64 → Prop, (B ⋆ (A ⋆ (C' ⋆ D ⋆ X))) = C' ⋆ (A ⋆ (B ⋆ (D ⋆ X))) from
    fun C' => by ac_rfl] at h2
  have h3 := Owned.intro h2 hc
  generalize Owned (8 * j) (w + BitVec.ofNat 64 lo + BitVec.ofNat 64 t) = C at h3 ⊢
  rw [show (C ⋆ (A ⋆ (B ⋆ (D ⋆ X)))) = D ⋆ (A ⋆ (B ⋆ C) ⋆ X) by ac_rfl, ← hD] at h3
  exact Owned.intro h3 he

/-- The stack slot above the return address holds the quadword `v`: the seventh integer argument of
the System V AMD64 convention, for the stack pointer `rsp` at the entry. -/
@[expose] def StackArg (v rsp : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 v.toInt).At (rsp + 8#64))

/-- The one quadword of the bytes of a quadword. -/
theorem qwordAt_toBytes (v : BitVec 64) : qwordAt (Int.toBytes 8 v.toInt) 0 = v := by
  rw [qwordAt, Nat.mul_zero, List.drop_zero, List.take_of_length_le (by
    rw [Int.toBytes_length]; omega)]
  exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _

/-- The saved registers first, from the order in which `cut_stack` gives the parts. -/
theorem saved_first (S T U B X : Mem 64 → Prop) :
    (S ⋆ (T ⋆ (U ⋆ (B ⋆ X)))) = U ⋆ (S ⋆ (T ⋆ (B ⋆ X))) := by ac_rfl

/-- The concrete state first, then the tables and the stack of the subroutines, from the order with
the saved registers first. -/
theorem state_first (S T U B X : Mem 64 → Prop) :
    (U ⋆ (S ⋆ (T ⋆ (B ⋆ X)))) = B ⋆ (T ⋆ (S ⋆ (U ⋆ X))) := by ac_rfl

end GoldilocksAsm
