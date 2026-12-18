module

public import GoldilocksAsm.Common.Ac.Subroutines.AcCopy

/-! # The copy of what a block changes, and the way back

The execution of `.LblockSave` and `.LblockRestore` (`Common/Ac/Call.lean`) in kraken's semantics,
in any program that has them and `.Lcopy`. The first copies the quadwords of a concrete state that
adding a block can write (`BlockWritten`) to the memory of the call (`BlockSaved`); the second
writes them back (`BlockRestored`). When a call wrote no other quadword of its concrete state and
left the copy as it was, the concrete state after the way back is the one before the call
(`BlockRestored.undo`). Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-! ## What the subroutines copy -/

/-- Adding a block to a concrete state with `n` blocks can write the quadword `x`: a quadword
before the blocks, or, when there is room for one more block, a quadword of the block after the
last one or of its metadata. -/
@[expose] def BlockWritten (n x : Nat) : Prop :=
  x < 102 ∨ (n < 16 ∧ ((102 + 49167 * n ≤ x ∧ x < 102 + 49167 * n + 49167) ∨
    (786774 + 117 * n ≤ x ∧ x < 786774 + 117 * n + 117)))

-- The quadwords before the blocks, a block, its metadata and the copy, in quadwords.
example : attQwords + 5 = 102 ∧ blockQwords = 49167 ∧ metaAt 0 = 786774 ∧ metaQwords = 117 ∧
    blockCopyQwords = 49386 ∧ blockCapacity = 16 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The bytes `T'` are `T` with the 49386 quadwords from `c` on replaced by the copy of the
concrete state `B`: the quadwords before the blocks and, when `B` has room for one more block, the
block after the last one and its metadata. The quadword 97 of `B` is its number of blocks. -/
structure BlockSaved (B T T' : List UInt8) (c : Nat) : Prop where
  length : T'.length = T.length
  head : ∀ x, x < 102 → qwordAt T' (c + x) = qwordAt B x
  block : ∀ n, (qwordAt B 97).toNat = n → n < 16 → ∀ x, x < 49167 →
    qwordAt T' (c + 102 + x) = qwordAt B (102 + 49167 * n + x)
  metadata : ∀ n, (qwordAt B 97).toNat = n → n < 16 → ∀ x, x < 117 →
    qwordAt T' (c + 49269 + x) = qwordAt B (786774 + 117 * n + x)
  rest : ∀ x, x < c ∨ c + 49386 ≤ x → qwordAt T' x = qwordAt T x

/-- The concrete state `B'` is `B` with the quadwords that adding a block can write replaced by
their copy, at the quadword `c` of `T`. The number of blocks is the one of the copy. -/
structure BlockRestored (T B B' : List UInt8) (c : Nat) : Prop where
  length : B'.length = B.length
  head : ∀ x, x < 102 → qwordAt B' x = qwordAt T (c + x)
  block : ∀ n, (qwordAt T (c + 97)).toNat = n → n < 16 → ∀ x, x < 49167 →
    qwordAt B' (102 + 49167 * n + x) = qwordAt T (c + 102 + x)
  metadata : ∀ n, (qwordAt T (c + 97)).toNat = n → n < 16 → ∀ x, x < 117 →
    qwordAt B' (786774 + 117 * n + x) = qwordAt T (c + 49269 + x)
  rest : ∀ n, (qwordAt T (c + 97)).toNat = n → ∀ x, ¬ BlockWritten n x →
    qwordAt B' x = qwordAt B x

/-- **The way back gives the concrete state before the call.** `.LblockSave` copied the concrete
state `B`, which has `n` blocks; then the call wrote only quadwords that adding a block can write,
which gave `B₁`, and left the copy as it was; then `.LblockRestore` wrote the copy back. -/
theorem BlockRestored.undo {B B₁ B₂ T T₁ T₂ : List UInt8} {c n : Nat} (hs : BlockSaved B T T₁ c)
    (hT : ∀ x, c ≤ x → x < c + 49386 → qwordAt T₂ x = qwordAt T₁ x) (hl : B₁.length = B.length)
    (hn : (qwordAt B 97).toNat = n) (hB : ∀ x, ¬ BlockWritten n x → qwordAt B₁ x = qwordAt B x)
    (hr : BlockRestored T₂ B₁ B₂ c) (hlen : B.length = 6310912) : B₂ = B := by
  have hn2 : (qwordAt T₂ (c + 97)).toNat = n := by
    rw [hT (c + 97) (by omega) (by omega), hs.head 97 (by decide)]; exact hn
  refine eq_of_qwordAt 788864 (by rw [hr.length, hl, hlen]) (by rw [hlen]) fun x hx => ?_
  by_cases h1 : x < 102
  · rw [hr.head x h1, hT (c + x) (by omega) (by omega), hs.head x h1]
  · by_cases h2 : n < 16 ∧ 102 + 49167 * n ≤ x ∧ x < 102 + 49167 * n + 49167
    · obtain ⟨h16, ha, hb⟩ := h2
      obtain ⟨y, rfl⟩ : ∃ y, x = 102 + 49167 * n + y := ⟨x - (102 + 49167 * n), by omega⟩
      rw [hr.block n hn2 h16 y (by omega), hT (c + 102 + y) (by omega) (by omega),
        hs.block n hn h16 y (by omega)]
    · by_cases h3 : n < 16 ∧ 786774 + 117 * n ≤ x ∧ x < 786774 + 117 * n + 117
      · obtain ⟨h16, ha, hb⟩ := h3
        obtain ⟨y, rfl⟩ : ∃ y, x = 786774 + 117 * n + y := ⟨x - (786774 + 117 * n), by omega⟩
        rw [hr.metadata n hn2 h16 y (by omega), hT (c + 49269 + y) (by omega) (by omega),
          hs.metadata n hn h16 y (by omega)]
      · have hw : ¬ BlockWritten n x := fun h =>
          h.elim h1 fun h' => h'.2.elim (fun a => h2 ⟨h'.1, a⟩) fun a => h3 ⟨h'.1, a⟩
        rw [hr.rest n hn2 x hw, hB x hw]

/-! ## Where the subroutines are -/

/-- A program that has `blockCopySubroutines` has `.LblockSave` and `.LblockRestore`. -/
theorem HasAt.blockCopy {P : Program} {b : Nat} (h : HasAt P blockCopySubroutines b) :
    (∃ b, HasAt P blockSave b) ∧ ∃ b, HasAt P blockRestore b :=
  ⟨h.part_of [] blockRestore rfl rfl, h.part_of blockSave [] rfl rfl⟩

/-! ## The execution -/

/-- The registers `.LblockSave` and `.LblockRestore` write. -/
@[expose] def blockCopyRegs : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9]

/-- The block after the last one is inside a concrete state. -/
private theorem block_fits {n : Nat} (h : n < 16) : 8 * (102 + 49167 * n + 49167) ≤ 6310912 := by
  omega

/-- The copy of a block is inside the copy. -/
private theorem copy_le (c : Nat) : c + 102 + 49167 ≤ c + 49386 := by omega

/-- The copy of a block is inside the bytes that hold the copy. -/
private theorem copy_fits {c l : Nat} (h : 8 * (c + 49386) ≤ l) : 8 * (c + 102 + 49167) ≤ l :=
  Nat.le_trans (Nat.mul_le_mul_left 8 (copy_le c)) h

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b bc : Nat}
  {s : MachineData} {f : StatusFlags} {p q w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {B T S : List UInt8} {k c : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.LblockSave`**: the quadwords of the concrete state `B` that adding a block can write go to
the quadword `c` of `T`, to which `r11` points. The stack has room for the return address of
`.Lcopy` below that of the subroutine. -/
theorem blockSave_exec (hQ : HasAt P blockSave b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 49386) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' T' S', Keeps (.rsp :: blockCopyRegs) g g' →
      g'.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2)) →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      BlockSaved B T T' c → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl : B.length ≤ 2 ^ 64 := by rw [hB]; decide
  -- The return.
  have fin : ∀ g' f' m' T' S', Keeps blockCopyRegs g g' →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      BlockSaved B T T' c → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 20)⟩ := by
    intro g' f' m' T' S' hg hm' hS' hsv
    have hm5 := hm'
    rw [third_first] at hm5
    refine label_step (hQ.code 20 _ rfl) (return_step (hQ.code 21 _ rfl) hm5
      (by rw [hS'.1]; omega) (by rw [hS'.1]; exact hS) ((hg .rsp (by decide)).trans hsp)
      ((hS'.2 (k + 1) (Nat.le_refl _)).trans hra) ?_)
    exact done _ _ _ _ _ ((hg.mono (by decide)).set (by decide) _) (get64_set64_self _ _ _) hm'
      hS' hsv
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl) hdi ?_)
  refine move_step (hQ.code 2 _ rfl) (v := q + BitVec.ofNat 64 (8 * c))
    ((get64_set64_ne _ _ (by decide)).trans h11) ?_
  refine const_step (hQ.code 3 _ rfl) (c := BitVec.ofNat 64 102) rfl ?_
  refine call_copy (hQ.code 4 _ rfl) hC hm hBl hT hS (a := 0) (d := c) (n := 102)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_self _ _ _).trans (BitVec.add_zero p).symm)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by omega) (by omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hsp))) (by omega)
    fun g1 f1 m1 T1 S1 hg1 hm1 hS1 hc1 => ?_
  have hk1 : Keeps blockCopyRegs g g1 :=
    Keeps.trans (((Keeps.refl blockCopyRegs g).set (by decide) _).set (by decide) _ |>.set
      (by decide) _) (hg1.mono (by decide))
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans hdi
  have h111 : g1.get64 .r11 = q + BitVec.ofNat 64 (8 * c) := (hk1 .r11 (by decide)).trans h11
  have hsp1 : g1.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) :=
    (hk1 .rsp (by decide)).trans hsp
  refine load_step 97 (hQ.code 5 _ rfl) hm1 (by omega) hBl (addr_of hdi1 rfl) ?_
  refine cmp_const_step (hQ.code 6 _ rfl) (get64_set64_self _ _ _) (c := BitVec.ofNat 64 16) rfl
    fun f2 _ hcf => ?_
  rw [toNat_small (by decide)] at hcf
  refine jae_step _ (hQ.code 7 _ rfl) (hQ.label _ 20 rfl) hcf (fun hge => ?_) fun hlt => ?_
  · exact fin _ _ _ _ _ (hk1.set (by decide) _) hm1 hS1
      ⟨hc1.length, fun x hx => by rw [hc1.copied x hx, Nat.zero_add],
        fun n hn h16 => absurd (hn ▸ h16) hge, fun n hn h16 => absurd (hn ▸ h16) hge,
        fun x hx => hc1.rest x (by omega)⟩
  obtain ⟨n, hlt, hdx⟩ : ∃ n, n < 16 ∧ qwordAt B 97 = BitVec.ofNat 64 n :=
    ⟨_, hlt, BitVec.eq_of_toNat_eq (by rw [toNat_small (BitVec.isLt _)])⟩
  have hn : ∀ n', (qwordAt B 97).toNat = n' → n' = n := fun n' h => by
    rw [← h, hdx]; exact toNat_small (by omega)
  clear hcf
  rw [hdx]
  refine const_step (hQ.code 8 _ rfl) (c := BitVec.ofNat 64 49167) rfl ?_
  refine mulx_step (hQ.code 9 _ rfl) (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 49167)
    (w := BitVec.ofNat 64 (49167 * n))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]) fun u => ?_
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps blockCopyRegs g g2 := by
    rw [e2]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hk1
  have hcx2 : g2.get64 .rcx = BitVec.ofNat 64 (49167 * n) := by rw [e2]; reg_read
  have hdx2 : g2.get64 .rdx = BitVec.ofNat 64 n := by rw [e2]; reg_read
  have hdi2 : g2.get64 .rdi = p := (hk2 .rdi (by decide)).trans hdi
  have h112 : g2.get64 .r11 = q + BitVec.ofNat 64 (8 * c) := (hk2 .r11 (by decide)).trans h11
  refine lea_index_step (hQ.code 10 _ rfl) (v := p + BitVec.ofNat 64 (8 * (102 + 49167 * n)))
    (addr_index hdi2 hcx2 rfl) ?_
  refine lea_step (hQ.code 11 _ rfl) (v := q + BitVec.ofNat 64 (8 * (c + 102)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans h112) rfl) ?_
  refine const_step (hQ.code 12 _ rfl) (c := BitVec.ofNat 64 49167) rfl ?_
  refine call_copy (hQ.code 13 _ rfl) hC hm1 hBl (by rw [hc1.length]; exact hT)
    (by rw [hS1.1]; exact hS) (a := 102 + 49167 * n) (d := c + 102) (n := 49167)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [hB]; exact block_fits hlt) (by rw [hc1.length]; exact copy_fits hc)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hk2 .rsp (by decide)).trans hsp))))
    (by rw [hS1.1]; omega) fun g3 f3 m3 T3 S3 hg3 hm3 hS3 hc3 => ?_
  have hk3 : Keeps blockCopyRegs g g3 :=
    Keeps.trans (((hk2.set (by decide) _).set (by decide) _).set (by decide) _)
      (hg3.mono (by decide))
  have hdx3 : g3.get64 .rdx = BitVec.ofNat 64 n :=
    (hg3 .rdx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdx2)))
  refine const_step (hQ.code 14 _ rfl) (c := BitVec.ofNat 64 117) rfl ?_
  refine mulx_step (hQ.code 15 _ rfl) (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 117)
    (w := BitVec.ofNat 64 (117 * n))
    ((get64_set64_ne _ _ (by decide)).trans hdx3) (get64_set64_self _ _ _)
    (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]) fun u' => ?_
  refine regs_named fun g4 e4 => ?_
  have hk4 : Keeps blockCopyRegs g g4 := by
    rw [e4]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hk3
  have hcx4 : g4.get64 .rcx = BitVec.ofNat 64 (117 * n) := by rw [e4]; reg_read
  have hdi4 : g4.get64 .rdi = p := (hk4 .rdi (by decide)).trans hdi
  have h114 : g4.get64 .r11 = q + BitVec.ofNat 64 (8 * c) := (hk4 .r11 (by decide)).trans h11
  refine lea_index_step (hQ.code 16 _ rfl) (v := p + BitVec.ofNat 64 (8 * (786774 + 117 * n)))
    (addr_index hdi4 hcx4 rfl) ?_
  refine lea_step (hQ.code 17 _ rfl) (v := q + BitVec.ofNat 64 (8 * (c + 49269)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans h114) rfl) ?_
  refine const_step (hQ.code 18 _ rfl) (c := BitVec.ofNat 64 117) rfl ?_
  have hl3 : T3.length = T.length := hc3.length.trans hc1.length
  have hS13 := hS1.trans hS3
  refine call_copy (hQ.code 19 _ rfl) hC hm3 hBl (by rw [hl3]; exact hT)
    (by rw [hS13.1]; exact hS) (a := 786774 + 117 * n) (d := c + 49269) (n := 117)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by omega) (by rw [hl3]; omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hk4 .rsp (by decide)).trans hsp))))
    (by rw [hS13.1]; omega) fun g5 f5 m5 T5 S5 hg5 hm5 hS5 hc5 => ?_
  have hk5 : Keeps blockCopyRegs g g5 :=
    Keeps.trans (((hk4.set (by decide) _).set (by decide) _).set (by decide) _)
      (hg5.mono (by decide))
  refine fin _ _ _ _ _ hk5 hm5 (hS13.trans hS5) ⟨hc5.length.trans hl3, fun x hx => ?_,
    fun n' hn' _ x hx => ?_, fun n' hn' _ x hx => ?_, fun x hx => ?_⟩
  · rw [hc5.rest _ (.inl (by omega)), hc3.rest _ (.inl (by omega)), hc1.copied x hx, Nat.zero_add]
  · have e : n' = n := hn n' hn'
    rw [e, hc5.rest _ (.inl (by omega))]
    exact hc3.copied x hx
  · have e : n' = n := hn n' hn'
    rw [e]
    exact hc5.copied x hx
  · rw [hc5.rest x (by omega), hc3.rest x (by omega), hc1.rest x (by omega)]

/-- **`.LblockRestore`**: the quadwords of the concrete state `B` that adding a block can write
come back from the quadword `c` of `T`, to which `r11` points. -/
theorem blockRestore_exec (hQ : HasAt P blockRestore b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 49386) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1))) (hk : 8 * (k + 2) ≤ S.length)
    (hra : qwordAt S (k + 1) = ra.toBitVec)
    (done : ∀ g' f' m' B' S', Keeps (.rsp :: blockCopyRegs) g g' →
      g'.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2)) →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      BlockRestored T B B' c → Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have hBl : B.length ≤ 2 ^ 64 := by rw [hB]; decide
  -- The return.
  have fin : ∀ g' f' m' B' S', Keeps blockCopyRegs g g' →
      (m' =⋆ Eq (T.At q) ⋆ (Eq (B'.At p) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 1) S S' →
      BlockRestored T B B' c → Runs ⟨stateOf s g' f' m', (exe).addrOf (b + 20)⟩ := by
    intro g' f' m' B' S' hg hm' hS' hrs
    have hm5 := hm'
    rw [third_first] at hm5
    refine label_step (hQ.code 20 _ rfl) (return_step (hQ.code 21 _ rfl) hm5
      (by rw [hS'.1]; omega) (by rw [hS'.1]; exact hS) ((hg .rsp (by decide)).trans hsp)
      ((hS'.2 (k + 1) (Nat.le_refl _)).trans hra) ?_)
    exact done _ _ _ _ _ ((hg.mono (by decide)).set (by decide) _) (get64_set64_self _ _ _)
      (swap hm') hS' hrs
  refine label_step (hQ.code 0 _ rfl) (move_step (hQ.code 1 _ rfl)
    (v := q + BitVec.ofNat 64 (8 * c)) h11 ?_)
  refine move_step (hQ.code 2 _ rfl) (v := p) ((get64_set64_ne _ _ (by decide)).trans hdi) ?_
  refine const_step (hQ.code 3 _ rfl) (c := BitVec.ofNat 64 102) rfl ?_
  refine call_copy (hQ.code 4 _ rfl) hC (swap hm) hT hBl hS (a := c) (d := 0) (n := 102)
    ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
    ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_self _ _ _).trans (BitVec.add_zero p).symm)) (get64_set64_self _ _ _)
    (by omega) (by omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans hsp))) (by omega)
    fun g1 f1 m1 B1 S1 hg1 hm1 hS1 hc1 => ?_
  have hk1 : Keeps blockCopyRegs g g1 :=
    Keeps.trans (((Keeps.refl blockCopyRegs g).set (by decide) _).set (by decide) _ |>.set
      (by decide) _) (hg1.mono (by decide))
  have hdi1 : g1.get64 .rdi = p := (hk1 .rdi (by decide)).trans hdi
  have hl1 : B1.length = B.length := hc1.length
  have hB1l : B1.length ≤ 2 ^ 64 := by rw [hl1]; exact hBl
  have h97 : qwordAt B1 97 = qwordAt T (c + 97) := by
    have := hc1.copied 97 (by decide)
    rwa [Nat.zero_add] at this
  refine load_step 97 (hQ.code 5 _ rfl) (swap hm1) (by omega) hB1l (addr_of hdi1 rfl) ?_
  refine cmp_const_step (hQ.code 6 _ rfl) (get64_set64_self _ _ _) (c := BitVec.ofNat 64 16) rfl
    fun f2 _ hcf => ?_
  rw [toNat_small (by decide), h97] at hcf
  refine jae_step _ (hQ.code 7 _ rfl) (hQ.label _ 20 rfl) hcf (fun hge => ?_) fun hlt => ?_
  · refine fin _ _ _ _ _ (hk1.set (by decide) _) hm1 hS1
      ⟨hl1, fun x hx => by rw [← hc1.copied x hx, Nat.zero_add],
        fun n hn h16 => absurd (hn ▸ h16) hge, fun n hn h16 => absurd (hn ▸ h16) hge,
        fun n hn x hx => hc1.rest x (.inr ?_)⟩
    rw [Nat.zero_add]
    exact Nat.le_of_not_lt fun h => hx (.inl h)
  obtain ⟨n, hlt, hdx⟩ : ∃ n, n < 16 ∧ qwordAt B1 97 = BitVec.ofNat 64 n :=
    ⟨_, hlt, BitVec.eq_of_toNat_eq (by rw [toNat_small (BitVec.isLt _)]; exact congrArg _ h97)⟩
  have hn : ∀ n', (qwordAt T (c + 97)).toNat = n' → n' = n := fun n' h => by
    rw [← h, ← h97, hdx]; exact toNat_small (by omega)
  clear hcf
  rw [hdx]
  refine const_step (hQ.code 8 _ rfl) (c := BitVec.ofNat 64 49167) rfl ?_
  refine mulx_step (hQ.code 9 _ rfl) (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 49167)
    (w := BitVec.ofNat 64 (49167 * n))
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (get64_set64_self _ _ _)
    (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]) fun u => ?_
  refine regs_named fun g2 e2 => ?_
  have hk2 : Keeps blockCopyRegs g g2 := by
    rw [e2]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hk1
  have hcx2 : g2.get64 .rcx = BitVec.ofNat 64 (49167 * n) := by rw [e2]; reg_read
  have hdx2 : g2.get64 .rdx = BitVec.ofNat 64 n := by rw [e2]; reg_read
  have hdi2 : g2.get64 .rdi = p := (hk2 .rdi (by decide)).trans hdi
  have h112 : g2.get64 .r11 = q + BitVec.ofNat 64 (8 * c) := (hk2 .r11 (by decide)).trans h11
  refine lea_index_step (hQ.code 10 _ rfl) (v := p + BitVec.ofNat 64 (8 * (102 + 49167 * n)))
    (addr_index hdi2 hcx2 rfl) ?_
  refine lea_step (hQ.code 11 _ rfl) (v := q + BitVec.ofNat 64 (8 * (c + 102)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans h112) rfl) ?_
  refine const_step (hQ.code 12 _ rfl) (c := BitVec.ofNat 64 49167) rfl ?_
  refine call_copy (hQ.code 13 _ rfl) hC hm1 hT hB1l
    (by rw [hS1.1]; exact hS) (a := c + 102) (d := 102 + 49167 * n) (n := 49167)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))) (get64_set64_self _ _ _)
    (copy_fits hc) (by rw [hl1, hB]; exact block_fits hlt)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hk2 .rsp (by decide)).trans hsp))))
    (by rw [hS1.1]; omega) fun g3 f3 m3 B3 S3 hg3 hm3 hS3 hc3 => ?_
  have hk3 : Keeps blockCopyRegs g g3 :=
    Keeps.trans (((hk2.set (by decide) _).set (by decide) _).set (by decide) _)
      (hg3.mono (by decide))
  have hdx3 : g3.get64 .rdx = BitVec.ofNat 64 n :=
    (hg3 .rdx (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans hdx2)))
  refine const_step (hQ.code 14 _ rfl) (c := BitVec.ofNat 64 117) rfl ?_
  refine mulx_step (hQ.code 15 _ rfl) (x := BitVec.ofNat 64 n) (y := BitVec.ofNat 64 117)
    (w := BitVec.ofNat 64 (117 * n))
    ((get64_set64_ne _ _ (by decide)).trans hdx3) (get64_set64_self _ _ _)
    (by rw [toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]) fun u' => ?_
  refine regs_named fun g4 e4 => ?_
  have hk4 : Keeps blockCopyRegs g g4 := by
    rw [e4]
    repeat (refine Keeps.set ?_ (by decide) _)
    exact hk3
  have hcx4 : g4.get64 .rcx = BitVec.ofNat 64 (117 * n) := by rw [e4]; reg_read
  have hdi4 : g4.get64 .rdi = p := (hk4 .rdi (by decide)).trans hdi
  have h114 : g4.get64 .r11 = q + BitVec.ofNat 64 (8 * c) := (hk4 .r11 (by decide)).trans h11
  refine lea_index_step (hQ.code 16 _ rfl) (v := p + BitVec.ofNat 64 (8 * (786774 + 117 * n)))
    (addr_index hdi4 hcx4 rfl) ?_
  refine lea_step (hQ.code 17 _ rfl) (v := q + BitVec.ofNat 64 (8 * (c + 49269)))
    (addr_add ((get64_set64_ne _ _ (by decide)).trans h114) rfl) ?_
  refine const_step (hQ.code 18 _ rfl) (c := BitVec.ofNat 64 117) rfl ?_
  have hl3 : B3.length = B.length := hc3.length.trans hl1
  have hS13 := hS1.trans hS3
  refine call_copy (hQ.code 19 _ rfl) hC hm3 hT (by rw [hl3]; exact hBl)
    (by rw [hS13.1]; exact hS) (a := c + 49269) (d := 786774 + 117 * n) (n := 117)
    ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _))
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      (get64_set64_self _ _ _))) (get64_set64_self _ _ _)
    (by omega) (by rw [hl3]; omega)
    ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
      ((get64_set64_ne _ _ (by decide)).trans ((hk4 .rsp (by decide)).trans hsp))))
    (by rw [hS13.1]; omega) fun g5 f5 m5 B5 S5 hg5 hm5 hS5 hc5 => ?_
  have hk5 : Keeps blockCopyRegs g g5 :=
    Keeps.trans (((hk4.set (by decide) _).set (by decide) _).set (by decide) _)
      (hg5.mono (by decide))
  refine fin _ _ _ _ _ hk5 hm5 (hS13.trans hS5) ⟨hc5.length.trans hl3, fun x hx => ?_,
    fun n' hn' _ x hx => ?_, fun n' hn' _ x hx => ?_, fun n' hn' x hx => ?_⟩
  · rw [hc5.rest _ (.inl (by omega)), hc3.rest _ (.inl (by omega)), ← hc1.copied x hx,
      Nat.zero_add]
  · have e : n' = n := hn n' hn'
    rw [e, hc5.rest _ (.inl (by omega))]
    exact hc3.copied x hx
  · have e : n' = n := hn n' hn'
    rw [e]
    exact hc5.copied x hx
  · have e : n' = n := hn n' hn'
    rw [e] at hx
    have h1 : ¬ x < 102 := fun h => hx (.inl h)
    have h2 : ¬ (102 + 49167 * n ≤ x ∧ x < 102 + 49167 * n + 49167) := fun h =>
      hx (.inr ⟨hlt, .inl h⟩)
    have h3 : ¬ (786774 + 117 * n ≤ x ∧ x < 786774 + 117 * n + 117) := fun h =>
      hx (.inr ⟨hlt, .inr h⟩)
    rw [hc5.rest x (by omega), hc3.rest x (by omega), hc1.rest x (by omega)]

/-- A call of `.LblockSave`. -/
theorem call_blockSave {i : Nat} (hd' : P[i]? = some (callTo ".LblockSave"))
    (hQ : HasAt P blockSave b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 49386) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2))) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' T' S', Keeps blockCopyRegs g g' →
      (m' =⋆ Eq (B.At p) ⋆ (Eq (T'.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 2) S S' →
      BlockSaved B T T' c → Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hm1 := hm
  rw [third_first] at hm1
  refine call_step _ hd' (hQ.label _ 0 rfl) hm1 (by omega) hS hsp fun m1 hm1' => ?_
  refine blockSave_exec hQ hC (third_back hm1') hB hT
    (by rw [length_setQword _ (by omega)]; exact hS)
    ((get64_set64_ne _ _ (by decide)).trans hdi) ((get64_set64_ne _ _ (by decide)).trans h11) hc
    (get64_set64_self _ _ _) (by rw [length_setQword _ (by omega)]; exact hk)
    (qwordAt_setQword_self _ (by omega)) fun g2 f2 m2 T2 S2 hg2 hsp2 hm2 hS2 hsv => ?_
  exact done _ _ _ _ _ ((((Keeps.refl (.rsp :: blockCopyRegs) g).set (by decide) _).trans
    hg2).restore (hsp2.trans hsp.symm)) hm2
    ((SameAbove.set _ (by omega) (Nat.lt_succ_self _)).trans (hS2.mono (Nat.le_succ _))) hsv

/-- A call of `.LblockRestore`. -/
theorem call_blockRestore {i : Nat} (hd' : P[i]? = some (callTo ".LblockRestore"))
    (hQ : HasAt P blockRestore b) (hC : HasAt P quadwordCopy bc)
    (hm : m =⋆ Eq (B.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S.At w) ⋆ R)))
    (hB : B.length = 6310912) (hT : T.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (hdi : g.get64 .rdi = p) (h11 : g.get64 .r11 = q + BitVec.ofNat 64 (8 * c))
    (hc : 8 * (c + 49386) ≤ T.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 2))) (hk : 8 * (k + 2) ≤ S.length)
    (done : ∀ g' f' m' B' S', Keeps blockCopyRegs g g' →
      (m' =⋆ Eq (B'.At p) ⋆ (Eq (T.At q) ⋆ (Eq (S'.At w) ⋆ R))) → SameAbove (k + 2) S S' →
      BlockRestored T B B' c → Runs ⟨stateOf s g' f' m', (exe).addrOf (i + 1)⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf i⟩ := by
  have hm1 := hm
  rw [third_first] at hm1
  refine call_step _ hd' (hQ.label _ 0 rfl) hm1 (by omega) hS hsp fun m1 hm1' => ?_
  refine blockRestore_exec hQ hC (third_back hm1') hB hT
    (by rw [length_setQword _ (by omega)]; exact hS)
    ((get64_set64_ne _ _ (by decide)).trans hdi) ((get64_set64_ne _ _ (by decide)).trans h11) hc
    (get64_set64_self _ _ _) (by rw [length_setQword _ (by omega)]; exact hk)
    (qwordAt_setQword_self _ (by omega)) fun g2 f2 m2 B2 S2 hg2 hsp2 hm2 hS2 hrs => ?_
  exact done _ _ _ _ _ ((((Keeps.refl (.rsp :: blockCopyRegs) g).set (by decide) _).trans
    hg2).restore (hsp2.trans hsp.symm)) hm2
    ((SameAbove.set _ (by omega) (Nat.lt_succ_self _)).trans (hS2.mono (Nat.le_succ _))) hrs

end

end GoldilocksAsm
