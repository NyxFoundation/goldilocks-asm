module

public import GoldilocksAsm.Common.Ac.Subroutines.Copy
public import GoldilocksAsm.Common.Ac.Subroutines.Parts

/-! # The copy of the part of `𝒜`, and the way back

The execution of `.LacSave` and `.LacRestore` (`Common/Ac/Call.lean`) in kraken's semantics, in any
program that has them and `.Lcopy`. The first copies the quadwords of a concrete state a call of the
AC can write (`AcWritten`) to the memory of the call (`AcSaved`); the second writes them back
(`AcRestored`). When a call wrote no other quadword of its concrete state and left the copy as it
was, the concrete state after the way back is the one before the call (`AcRestored.undo`). Nothing
in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutines copy -/

/-- A call of the AC can write the quadword `x` of a concrete state: a quadword of the part of `𝒜`,
or the kind or the time of the receipt of a block. -/
@[expose] def AcWritten (x : Nat) : Prop :=
  (788679 ≤ x ∧ x < 788864) ∨ ∃ i, i < 16 ∧ (x = 786889 + 117 * i ∨ x = 786889 + 117 * i + 1)

-- The part of `𝒜` and the first time of a receipt, in quadwords.
example : acAt = 788679 ∧ stateQwords = 788864 ∧ metaAt 0 + metaStampAt = 786889 ∧
    metaQwords = 117 ∧ acCopyQwords = 217 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The bytes `T'` are `T` with the 217 quadwords from `c` on replaced by the copy of the concrete
state `B`: the part of `𝒜`, and then the kind and the time of the receipt of each block. -/
structure AcSaved (B T T' : List UInt8) (c : Nat) : Prop where
  length : T'.length = T.length
  ac : ∀ x, x < 185 → qwordAt T' (c + x) = qwordAt B (788679 + x)
  stamps : ∀ i x, i < 16 → x < 2 →
    qwordAt T' (c + 185 + 2 * i + x) = qwordAt B (786889 + 117 * i + x)
  rest : ∀ x, x < c ∨ c + 217 ≤ x → qwordAt T' x = qwordAt T x

/-- The concrete state `B'` is `B` with the quadwords a call of the AC can write replaced by their
copy, at the quadword `c` of `T`. -/
structure AcRestored (T B B' : List UInt8) (c : Nat) : Prop where
  length : B'.length = B.length
  ac : ∀ x, x < 185 → qwordAt B' (788679 + x) = qwordAt T (c + x)
  stamps : ∀ i x, i < 16 → x < 2 →
    qwordAt B' (786889 + 117 * i + x) = qwordAt T (c + 185 + 2 * i + x)
  rest : ∀ x, ¬ AcWritten x → qwordAt B' x = qwordAt B x

/-! ## Bytes from their quadwords -/

/-- Eight bytes are given by their quadword. -/
private theorem bytes_of_qword {c d : List UInt8} (hc : c.length = 8) (hd : d.length = 8)
    (h : BitVec.ofInt 64 (Int.ofBytes c) = BitVec.ofInt 64 (Int.ofBytes d)) : c = d := by
  have e : Int.ofBytes c = Int.ofBytes d := by
    have h1 := Int.ofBytes_ge_zero c
    have h2 := Int.ofBytes_lt c
    have h3 := Int.ofBytes_ge_zero d
    have h4 := Int.ofBytes_lt d
    rw [hc, show (256 : Int) ^ 8 = 18446744073709551616 from rfl] at h2
    rw [hd, show (256 : Int) ^ 8 = 18446744073709551616 from rfl] at h4
    have h5 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at h5
    omega
  have hc' := Int.toBytes_ofBytes 8 c (by omega)
  have hd' := Int.toBytes_ofBytes 8 d (by omega)
  rw [List.take_of_length_le (by omega)] at hc' hd'
  rw [← hc', ← hd', e]

/-- Bytes of the same length, a number of quadwords, are the same when their quadwords are. -/
theorem eq_of_qwordAt : ∀ (N : Nat) {A B : List UInt8}, A.length = 8 * N → B.length = 8 * N →
    (∀ j, j < N → qwordAt A j = qwordAt B j) → A = B
  | 0, A, B, hA, hB, _ => by
    rw [List.eq_nil_of_length_eq_zero hA, List.eq_nil_of_length_eq_zero hB]
  | N + 1, A, B, hA, hB, h => by
    have h0 := h 0 (Nat.succ_pos N)
    rw [qwordAt, qwordAt, Nat.mul_zero, List.drop_zero] at h0
    have e0 : A.take 8 = B.take 8 :=
      bytes_of_qword (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) h0
    have e1 : A.drop 8 = B.drop 8 :=
      eq_of_qwordAt N (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        fun j hj => by
          have h1 := h (j + 1) (by omega)
          rw [qwordAt, qwordAt] at h1 ⊢
          rw [List.drop_drop, List.drop_drop, show 8 + 8 * j = 8 * (j + 1) by omega]
          exact h1
    calc A = A.take 8 ++ A.drop 8 := (List.take_append_drop 8 A).symm
      _ = B.take 8 ++ B.drop 8 := by rw [e0, e1]
      _ = B := List.take_append_drop 8 B

/-- **The way back gives the concrete state before the call.** `.LacSave` copied the concrete
state `B`; then the call wrote only quadwords a call of the AC can write, which gave `B₁`, and left
the copy as it was; then `.LacRestore` wrote the copy back. -/
theorem AcRestored.undo {B B₁ B₂ T T₁ T₂ : List UInt8} {c : Nat} (hs : AcSaved B T T₁ c)
    (hT : ∀ x, c ≤ x → x < c + 217 → qwordAt T₂ x = qwordAt T₁ x) (hl : B₁.length = B.length)
    (hB : ∀ x, ¬ AcWritten x → qwordAt B₁ x = qwordAt B x) (hr : AcRestored T₂ B₁ B₂ c)
    (hlen : B.length = 6310912) : B₂ = B := by
  refine eq_of_qwordAt 788864 (by rw [hr.length, hl, hlen]) (by rw [hlen]) fun x hx => ?_
  by_cases h1 : 788679 ≤ x
  · obtain ⟨y, rfl⟩ : ∃ y, x = 788679 + y := ⟨x - 788679, by omega⟩
    rw [hr.ac y (by omega), hT _ (by omega) (by omega), hs.ac y (by omega)]
  · by_cases h2 : ∃ i, i < 16 ∧ (x = 786889 + 117 * i ∨ x = 786889 + 117 * i + 1)
    · obtain ⟨i, hi, rfl | rfl⟩ := h2
      · exact (hr.stamps i 0 hi (by decide)).trans
          ((hT _ (by omega) (by omega)).trans (hs.stamps i 0 hi (by decide)))
      · exact (hr.stamps i 1 hi (by decide)).trans
          ((hT _ (by omega) (by omega)).trans (hs.stamps i 1 hi (by decide)))
    · have hn : ¬ AcWritten x := fun h => h.elim (fun h' => h1 h'.1) h2
      rw [hr.rest x hn, hB x hn]

/-! ## Where the subroutines are -/

/-- A program that has `acCopySubroutines` has `.Lcopy`, `.LacSave` and `.LacRestore`. -/
theorem HasAt.acCopy {P : Program} {b : Nat} (h : HasAt P acCopySubroutines b) :
    (∃ b, HasAt P quadwordCopy b) ∧ (∃ b, HasAt P acSave b) ∧ ∃ b, HasAt P acRestore b :=
  ⟨h.part_of [] (acSave ++ acRestore) rfl rfl, h.part_of quadwordCopy acRestore rfl rfl,
    h.part_of (quadwordCopy ++ acSave) [] rfl rfl⟩

/-! ## The execution -/

/-- The first of three things in memory, third. -/
theorem third_back {m : Mem 64} {A B C X : Mem 64 → Prop} (h : m =⋆ C ⋆ (A ⋆ (B ⋆ X))) :
    m =⋆ A ⋆ (B ⋆ (C ⋆ X)) := by
  rw [third_first]; exact h

/-- The registers `.LacSave` and `.LacRestore` write. -/
@[expose] def copyRegs : List Reg64 := [.rax, .rcx, .r8, .r9, .r10]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bc : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k c : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- A call of `.Lcopy`: `n` quadwords go from the quadword `a` of `X` to the quadword `d` of `Y`.
The stack gets the return address. -/
theorem call_copy {i : Nat} {X Y : List UInt8} {x y : BitVec 64} {a d n : Nat}
    (hd' : P[i]? = some (callTo ".Lcopy")) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (X.At x) ⋆ (Eq (Y.At y) ⋆ (Eq (S.At w) ⋆ R))) (hX : X.length ≤ 2 ^ 64)
    (hY : Y.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (h8 : g.get64 .r8 = x + BitVec.ofNat 64 (8 * a))
    (h9 : g.get64 .r9 = y + BitVec.ofNat 64 (8 * d)) (hcx : g.get64 .rcx = BitVec.ofNat 64 n)
    (ha : 8 * (a + n) ≤ X.length) (hd : 8 * (d + n) ≤ Y.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hk : 8 * (k + 1) ≤ S.length)
    (done : ∀ g' f' m' Y' S', Keeps [.rax, .rcx] g g' →
      (m' =⋆ Eq (X.At x) ⋆ (Eq (Y'.At y) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      Copied X Y Y' a d n → Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hm1 := hm
  rw [third_first] at hm1
  refine call_step _ hd' (hC.label _ 0 rfl) hm1 (by omega) hS hsp fun m1 hm1' => ?_
  refine copy_exec hC (third_back hm1') hX hY (by rw [length_setQword _ (by omega)]; exact hS)
    ((get64_set64_ne _ _ (by decide)).trans h8) ((get64_set64_ne _ _ (by decide)).trans h9)
    ((get64_set64_ne _ _ (by decide)).trans hcx) ha hd (get64_set64_self _ _ _)
    (by rw [length_setQword _ (by omega)]; exact hk) (qwordAt_setQword_self _ (by omega))
    fun g2 f2 m2 Y2 hg2 hsp2 hm2 hcp => ?_
  refine done _ _ _ _ _ (fun r hr => ?_) hm2 (SameAbove.set _ (by omega) (Nat.lt_succ_self k)) hcp
  by_cases e : r = .rsp
  · rw [e, hsp2, hsp]
  · refine (hg2 r fun h => ?_).trans (get64_set64_ne _ _ e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h hr
    exact h.elim (fun h => hr (.inl h)) fun h => h.elim (fun h => hr (.inr h)) e

/-- **`.LacSave`**: the quadwords of the concrete state `B` a call of the AC can write go to the
quadword `c` of `T`, to which `r11` points. The stack has room for the return address of
`.Lcopy` below that of the subroutine. -/
theorem acSave_exec (hQ : HasAt P acSave b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 217) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: copyRegs) g g' →
      g'.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2)) →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      AcSaved B T T' c → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl : B.length ≤ 2 ^ 64 := by rw [hB]; decide
  -- The times of the receipts, with `j + 1` of them left.
  have loop : ∀ (j i : Nat) g' f' m' T' S', i + j = 15 → Keeps copyRegs g g' →
      g'.get64 .r8 = p + BitVec.ofNat 64 (8 * (786889 + 117 * i)) →
      g'.get64 .r9 = q + BitVec.ofNat 64 (8 * (c + 185 + 2 * i)) →
      g'.get64 .r10 = BitVec.ofNat 64 (j + 1) →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      T'.length = T.length →
      (∀ x, x < 185 → qwordAt T' (c + x) = qwordAt B (788679 + x)) →
      (∀ i' x, i' < i → x < 2 →
        qwordAt T' (c + 185 + 2 * i' + x) = qwordAt B (786889 + 117 * i' + x)) →
      (∀ x, x < c ∨ c + 185 + 2 * i ≤ x → qwordAt T' x = qwordAt T x) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 8)⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
    intro i g' f' m' T' S' hij hg h8 h9 h10 hm' hS' hl hA hSt hR
    refine label_step (hQ.code 8 _ rfl)
      (const_step (hQ.code 9 _ rfl) (c := BitVec.ofNat 64 2) rfl ?_)
    refine call_copy (hQ.code 10 _ rfl) hC hm' hBl (by omega) (by rw [hS'.1]; exact hS)
      (a := 786889 + 117 * i) (d := c + 185 + 2 * i) (n := 2)
      ((get64_set64_ne _ _ (by decide)).trans h8) ((get64_set64_ne _ _ (by decide)).trans h9)
      (get64_set64_self _ _ _) (by omega) (by omega)
      ((get64_set64_ne _ _ (by decide)).trans ((hg .rsp (by decide)).trans hsp))
      (by rw [hS'.1]; omega) fun g2 f2 m2 T2 S2 hg2 hm2 hS2 hc2 => ?_
    have hk2 : Keeps copyRegs g g2 := (hg.set (by decide) _).trans (hg2.mono (by decide))
    have h82 : g2.get64 .r8 = p + BitVec.ofNat 64 (8 * (786889 + 117 * i)) :=
      (hg2 .r8 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8)
    have h92 : g2.get64 .r9 = q + BitVec.ofNat 64 (8 * (c + 185 + 2 * i)) :=
      (hg2 .r9 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h9)
    have h102 : g2.get64 .r10 = BitVec.ofNat 64 (j + 1) :=
      (hg2 .r10 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h10)
    have hl2 : T2.length = T.length := hc2.length.trans hl
    have hA2 : ∀ x, x < 185 → qwordAt T2 (c + x) = qwordAt B (788679 + x) := fun x hx =>
      (hc2.rest _ (.inl (by omega))).trans (hA x hx)
    have hSt2 : ∀ i' x, i' < i + 1 → x < 2 →
        qwordAt T2 (c + 185 + 2 * i' + x) = qwordAt B (786889 + 117 * i' + x) := by
      intro i' x hi hx
      by_cases e : i' = i
      · rw [e]; exact hc2.copied x hx
      · exact (hc2.rest _ (.inl (by omega))).trans (hSt i' x (by omega) hx)
    have hR2 : ∀ x, x < c ∨ c + 185 + 2 * (i + 1) ≤ x → qwordAt T2 x = qwordAt T x :=
      fun x hx => (hc2.rest x (by omega)).trans (hR x (by omega))
    refine add_const_step (hQ.code 11 _ rfl)
      (w := p + BitVec.ofNat 64 (8 * (786889 + 117 * (i + 1))))
      (by rw [show 786889 + 117 * (i + 1) = 786889 + 117 * i + 117 by omega]
          exact addr_add h82 rfl) fun f3 => ?_
    refine add_const_step (hQ.code 12 _ rfl)
      (w := q + BitVec.ofNat 64 (8 * (c + 185 + 2 * (i + 1))))
      (by rw [show c + 185 + 2 * (i + 1) = c + 185 + 2 * i + 2 by omega]
          exact addr_add ((get64_set64_ne _ _ (by decide)).trans h92) rfl) fun f4 => ?_
    refine dec_step (hQ.code 13 _ rfl) (v := BitVec.ofNat 64 j)
      (by rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), h102,
            ← ofNat_succ j]
          exact BitVec.add_sub_cancel _ _) fun f5 hz => ?_
    have hk5 : Keeps copyRegs g
        (((g2.set64 .r8 (p + BitVec.ofNat 64 (8 * (786889 + 117 * (i + 1))))).set64 .r9
          (q + BitVec.ofNat 64 (8 * (c + 185 + 2 * (i + 1))))).set64 .r10 (BitVec.ofNat 64 j)) :=
      ((hk2.set (by decide) _).set (by decide) _).set (by decide) _
    refine jnz_step _ (hQ.code 14 _ rfl) (hQ.label _ 8 rfl) hz (fun hne => ?_) fun he => ?_
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
        cases j with
        | zero => exact absurd rfl hne
        | succ j' => exact ⟨j', rfl⟩
      exact ih j' (Nat.lt_succ_self j') (i + 1) _ _ _ _ _ (by omega) hk5
        ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _) hm2 (hS'.trans hS2) hl2 hA2 hSt2 hR2
    · have hj0 : j = 0 := by
        have h1 := congrArg BitVec.toNat he
        rw [toNat_small (by omega)] at h1
        exact h1
      have hS5 := hS'.trans hS2
      have hm5 := hm2
      rw [third_first] at hm5
      refine return_step (hQ.code 15 _ rfl) hm5 (by rw [hS5.1]; omega) (by rw [hS5.1]; exact hS)
        ((hk5 .rsp (by decide)).trans hsp) ((hS5.2 (k + 1) (Nat.le_refl _)).trans hra) ?_
      exact done _ _ _ _ _ ((hk5.mono (by decide)).set (by decide) _) (get64_set64_self _ _ _)
        hm2 hS5 ⟨hl2, hA2, fun i' x hi hx => hSt2 i' x (by omega) hx,
          fun x hx => hR2 x (by omega)⟩
  refine label_step (hQ.code 0 _ rfl) (lea_step (hQ.code 1 _ rfl)
    (v := p + BitVec.ofNat 64 (8 * 788679)) (addr_of hdi rfl) ?_)
  refine move_step (hQ.code 2 _ rfl) (v := q + BitVec.ofNat 64 (8 * c))
    ((get64_set64_ne _ _ (by decide)).trans h11) ?_
  refine const_step (hQ.code 3 _ rfl) (c := BitVec.ofNat 64 185) rfl ?_
  refine call_copy (hQ.code 4 _ rfl) hC hm hBl hT hS (a := 788679) (d := c) (n := 185)
    ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by omega) (by omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hsp))) (by omega)
    fun g1 f1 m1 T1 S1 hg1 hm1 hS1 hc1 => ?_
  have hk1 : Keeps copyRegs g g1 :=
    Keeps.trans (((Keeps.refl copyRegs g).set (by decide) _).set (by decide) _ |>.set
      (by decide) _) (hg1.mono (by decide))
  refine lea_step (hQ.code 5 _ rfl) (v := p + BitVec.ofNat 64 (8 * (786889 + 117 * 0)))
    (addr_of ((hk1 .rdi (by decide)).trans hdi) rfl) ?_
  refine lea_step (hQ.code 6 _ rfl) (v := q + BitVec.ofNat 64 (8 * (c + 185)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans ((hk1 .r11 (by decide)).trans h11)) rfl) ?_
  refine const_step (hQ.code 7 _ rfl) (c := BitVec.ofNat 64 (15 + 1)) rfl ?_
  exact loop 15 0 _ _ _ _ _ rfl (((hk1.set (by decide) _).set (by decide) _).set (by decide) _)
    ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    hm1 hS1 hc1.length (fun x hx => hc1.copied x hx)
    (fun i' x hi => absurd hi (Nat.not_lt_zero _)) fun x hx => hc1.rest x (by omega)

/-- **`.LacRestore`**: the quadwords of the concrete state `B` a call of the AC can write come
back from the quadword `c` of `T`, to which `r11` points. -/
theorem acRestore_exec (hQ : HasAt P acRestore b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 217) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' B' S', Keeps (.rsp :: copyRegs) g g' →
      g'.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2)) →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      AcRestored T B B' c → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl : B.length ≤ 2 ^ 64 := by rw [hB]; decide
  -- The times of the receipts, with `j + 1` of them left.
  have loop : ∀ (j i : Nat) g' f' m' B' S', i + j = 15 → Keeps copyRegs g g' →
      g'.get64 .r8 = q + BitVec.ofNat 64 (8 * (c + 185 + 2 * i)) →
      g'.get64 .r9 = p + BitVec.ofNat 64 (8 * (786889 + 117 * i)) →
      g'.get64 .r10 = BitVec.ofNat 64 (j + 1) →
      (m' =⋆ Eq (T.At q) ⋆ (Eq (B'.At p) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      B'.length = B.length →
      (∀ x, x < 185 → qwordAt B' (788679 + x) = qwordAt T (c + x)) →
      (∀ i' x, i' < i → x < 2 →
        qwordAt B' (786889 + 117 * i' + x) = qwordAt T (c + 185 + 2 * i' + x)) →
      (∀ x, x < 788679 ∨ 788864 ≤ x →
        (∀ i', i' < i → x ≠ 786889 + 117 * i' ∧ x ≠ 786889 + 117 * i' + 1) →
        qwordAt B' x = qwordAt B x) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 8)⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
    intro i g' f' m' B' S' hij hg h8 h9 h10 hm' hS' hl hA hSt hR
    refine label_step (hQ.code 8 _ rfl)
      (const_step (hQ.code 9 _ rfl) (c := BitVec.ofNat 64 2) rfl ?_)
    refine call_copy (hQ.code 10 _ rfl) hC hm' hT (by omega) (by rw [hS'.1]; exact hS)
      (a := c + 185 + 2 * i) (d := 786889 + 117 * i) (n := 2)
      ((get64_set64_ne _ _ (by decide)).trans h8) ((get64_set64_ne _ _ (by decide)).trans h9)
      (get64_set64_self _ _ _) (by omega) (by omega)
      ((get64_set64_ne _ _ (by decide)).trans ((hg .rsp (by decide)).trans hsp))
      (by rw [hS'.1]; omega) fun g2 f2 m2 B2 S2 hg2 hm2 hS2 hc2 => ?_
    have hk2 : Keeps copyRegs g g2 := (hg.set (by decide) _).trans (hg2.mono (by decide))
    have h82 : g2.get64 .r8 = q + BitVec.ofNat 64 (8 * (c + 185 + 2 * i)) :=
      (hg2 .r8 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h8)
    have h92 : g2.get64 .r9 = p + BitVec.ofNat 64 (8 * (786889 + 117 * i)) :=
      (hg2 .r9 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h9)
    have h102 : g2.get64 .r10 = BitVec.ofNat 64 (j + 1) :=
      (hg2 .r10 (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans h10)
    have hl2 : B2.length = B.length := hc2.length.trans hl
    have hA2 : ∀ x, x < 185 → qwordAt B2 (788679 + x) = qwordAt T (c + x) := fun x hx =>
      (hc2.rest _ (.inr (by omega))).trans (hA x hx)
    have hSt2 : ∀ i' x, i' < i + 1 → x < 2 →
        qwordAt B2 (786889 + 117 * i' + x) = qwordAt T (c + 185 + 2 * i' + x) := by
      intro i' x hi hx
      by_cases e : i' = i
      · rw [e]; exact hc2.copied x hx
      · exact (hc2.rest _ (by omega)).trans (hSt i' x (by omega) hx)
    have hR2 : ∀ x, x < 788679 ∨ 788864 ≤ x →
        (∀ i', i' < i + 1 → x ≠ 786889 + 117 * i' ∧ x ≠ 786889 + 117 * i' + 1) →
        qwordAt B2 x = qwordAt B x := fun x hx hne =>
      (hc2.rest x (by have := hne i (Nat.lt_succ_self i); omega)).trans
        (hR x hx fun i' hi => hne i' (by omega))
    refine add_const_step (hQ.code 11 _ rfl)
      (w := q + BitVec.ofNat 64 (8 * (c + 185 + 2 * (i + 1))))
      (by rw [show c + 185 + 2 * (i + 1) = c + 185 + 2 * i + 2 by omega]
          exact addr_add h82 rfl) fun f3 => ?_
    refine add_const_step (hQ.code 12 _ rfl)
      (w := p + BitVec.ofNat 64 (8 * (786889 + 117 * (i + 1))))
      (by rw [show 786889 + 117 * (i + 1) = 786889 + 117 * i + 117 by omega]
          exact addr_add ((get64_set64_ne _ _ (by decide)).trans h92) rfl) fun f4 => ?_
    refine dec_step (hQ.code 13 _ rfl) (v := BitVec.ofNat 64 j)
      (by rw [get64_set64_ne _ _ (by decide), get64_set64_ne _ _ (by decide), h102,
            ← ofNat_succ j]
          exact BitVec.add_sub_cancel _ _) fun f5 hz => ?_
    have hk5 : Keeps copyRegs g
        (((g2.set64 .r8 (q + BitVec.ofNat 64 (8 * (c + 185 + 2 * (i + 1))))).set64 .r9
          (p + BitVec.ofNat 64 (8 * (786889 + 117 * (i + 1))))).set64 .r10 (BitVec.ofNat 64 j)) :=
      ((hk2.set (by decide) _).set (by decide) _).set (by decide) _
    refine jnz_step _ (hQ.code 14 _ rfl) (hQ.label _ 8 rfl) hz (fun hne => ?_) fun he => ?_
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
        cases j with
        | zero => exact absurd rfl hne
        | succ j' => exact ⟨j', rfl⟩
      exact ih j' (Nat.lt_succ_self j') (i + 1) _ _ _ _ _ (by omega) hk5
        ((get64_set64_ne _ _ (by decide)).trans
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
        (get64_set64_self _ _ _) hm2 (hS'.trans hS2) hl2 hA2 hSt2 hR2
    · have hj0 : j = 0 := by
        have h1 := congrArg BitVec.toNat he
        rw [toNat_small (by omega)] at h1
        exact h1
      have hS5 := hS'.trans hS2
      have hm5 := hm2
      rw [third_first] at hm5
      refine return_step (hQ.code 15 _ rfl) hm5 (by rw [hS5.1]; omega) (by rw [hS5.1]; exact hS)
        ((hk5 .rsp (by decide)).trans hsp) ((hS5.2 (k + 1) (Nat.le_refl _)).trans hra) ?_
      refine done _ _ _ _ _ ((hk5.mono (by decide)).set (by decide) _) (get64_set64_self _ _ _)
        (swap hm2) hS5 ⟨hl2, hA2, fun i' x hi hx => hSt2 i' x (by omega) hx, fun x hx => ?_⟩
      have h1 : ¬ (788679 ≤ x ∧ x < 788864) := fun h => hx (.inl h)
      exact hR2 x (by omega) fun i' hi =>
        ⟨fun e => hx (.inr ⟨i', by omega, .inl e⟩), fun e => hx (.inr ⟨i', by omega, .inr e⟩)⟩
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl)
    (v := q + BitVec.ofNat 64 (8 * c)) h11 ?_)
  refine lea_step (hQ.code 2 _ rfl) (v := p + BitVec.ofNat 64 (8 * 788679))
    (addr_of ((get64_set64_ne _ _ (by decide)).trans hdi) rfl) ?_
  refine const_step (hQ.code 3 _ rfl) (c := BitVec.ofNat 64 185) rfl ?_
  refine call_copy (hQ.code 4 _ rfl) hC (swap hm) hT hBl hS (a := c) (d := 788679) (n := 185)
    ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by omega) (by omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hsp))) (by omega)
    fun g1 f1 m1 B1 S1 hg1 hm1 hS1 hc1 => ?_
  have hk1 : Keeps copyRegs g g1 :=
    Keeps.trans (((Keeps.refl copyRegs g).set (by decide) _).set (by decide) _ |>.set
      (by decide) _) (hg1.mono (by decide))
  refine lea_step (hQ.code 5 _ rfl) (v := q + BitVec.ofNat 64 (8 * (c + 185)))
    (addr_add ((hk1 .r11 (by decide)).trans h11) rfl) ?_
  refine lea_step (hQ.code 6 _ rfl) (v := p + BitVec.ofNat 64 (8 * (786889 + 117 * 0)))
    (addr_of ((get64_set64_ne _ _ (by decide)).trans ((hk1 .rdi (by decide)).trans hdi)) rfl) ?_
  refine const_step (hQ.code 7 _ rfl) (c := BitVec.ofNat 64 (15 + 1)) rfl ?_
  exact loop 15 0 _ _ _ _ _ rfl (((hk1.set (by decide) _).set (by decide) _).set (by decide) _)
    ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    hm1 hS1 hc1.length (fun x hx => hc1.copied x hx)
    (fun i' x hi => absurd hi (Nat.not_lt_zero _)) fun x hx _ => hc1.rest x (by omega)

/-- A call of `.LacSave`. -/
theorem call_acSave {i : Nat} (hd' : P[i]? = some (callTo ".LacSave"))
    (hQ : HasAt P acSave b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 217) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2))) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps copyRegs g g' →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 2) S S' →
      AcSaved B T T' c → Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hm1 := hm
  rw [third_first] at hm1
  refine call_step _ hd' (hQ.label _ 0 rfl) hm1 (by omega) hS hsp fun m1 hm1' => ?_
  refine acSave_exec hQ hC (third_back hm1') hB hT (by rw [length_setQword _ (by omega)]; exact hS)
    ((get64_set64_ne _ _ (by decide)).trans hdi) ((get64_set64_ne _ _ (by decide)).trans h11) hc
    (get64_set64_self _ _ _) (by rw [length_setQword _ (by omega)]; exact hk)
    (qwordAt_setQword_self _ (by omega)) fun g2 f2 m2 T2 S2 hg2 hsp2 hm2 hS2 hsv => ?_
  exact done _ _ _ _ _ ((((Keeps.refl (.rsp :: copyRegs) g).set (by decide) _).trans hg2).restore
    (hsp2.trans hsp.symm)) hm2
    ((SameAbove.set _ (by omega) (Nat.lt_succ_self _)).trans (hS2.mono (Nat.le_succ _))) hsv

/-- A call of `.LacRestore`. -/
theorem call_acRestore {i : Nat} (hd' : P[i]? = some (callTo ".LacRestore"))
    (hQ : HasAt P acRestore b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 217) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2))) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' B' S', Keeps copyRegs g g' →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 2) S S' →
      AcRestored T B B' c → Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hm1 := hm
  rw [third_first] at hm1
  refine call_step _ hd' (hQ.label _ 0 rfl) hm1 (by omega) hS hsp fun m1 hm1' => ?_
  refine acRestore_exec hQ hC (third_back hm1') hB hT
    (by rw [length_setQword _ (by omega)]; exact hS)
    ((get64_set64_ne _ _ (by decide)).trans hdi) ((get64_set64_ne _ _ (by decide)).trans h11) hc
    (get64_set64_self _ _ _) (by rw [length_setQword _ (by omega)]; exact hk)
    (qwordAt_setQword_self _ (by omega)) fun g2 f2 m2 B2 S2 hg2 hsp2 hm2 hS2 hrs => ?_
  exact done _ _ _ _ _ ((((Keeps.refl (.rsp :: copyRegs) g).set (by decide) _).trans hg2).restore
    (hsp2.trans hsp.symm)) hm2
    ((SameAbove.set _ (by omega) (Nat.lt_succ_self _)).trans (hS2.mono (Nat.le_succ _))) hrs

end

end GoldilocksAsm
