module

public import GoldilocksAsm.Common.Machine.Qwords

/-! # Items: six consecutive quadwords

An attestation travels as six quadwords: as the arguments of the procedure of the attestation
handler, as an item of a concrete state, and as an item of a block argument. This file gives the six
quadwords a name (`Item`), the form in which a concrete state stores them (`Item.norm`), and reading
and writing them in memory (`itemAt`, `putItem`). Nothing here depends on the abstract
specification. -/

public section

namespace GoldilocksAsm

/-- The six quadwords of an attestation, as the procedure receives them and as a concrete state
stores them. -/
structure Item where
  /-- The signer. -/
  val : BitVec 64
  /-- The height of the height pair. -/
  h : BitVec 64
  /-- The root that the height pair names. -/
  T : BitVec 64
  /-- Bit 0: the height pair is a timeout. Bit 1: there is a finality pair. -/
  flags : BitVec 64
  /-- The height of the finality pair. -/
  f1 : BitVec 64
  /-- The root of the finality pair. -/
  f2 : BitVec 64

/-- A value of the finality pair as it is stored: zero when the flags `f` say there is no pair. -/
@[expose] def npair (f x : BitVec 64) : BitVec 64 :=
  if f &&& 3#64 &&& 2#64 = 0#64 then 0#64 else x

/-- The form in which an item is stored: only the two low bits of the flags, and an absent finality
pair as two zeros. -/
@[expose] def Item.norm (w : Item) : Item :=
  { w with flags := w.flags &&& 3#64, f1 := npair w.flags w.f1, f2 := npair w.flags w.f2 }

/-- The six quadwords of the bytes `B` that start at quadword `j`. -/
@[expose] def itemAt (B : List UInt8) (j : Nat) : Item :=
  ⟨qwordAt B j, qwordAt B (j + 1), qwordAt B (j + 2), qwordAt B (j + 3), qwordAt B (j + 4),
    qwordAt B (j + 5)⟩

/-- The bytes `B` with the six quadwords of `w` written from quadword `j` on. -/
@[expose] def putItem (B : List UInt8) (j : Nat) (w : Item) : List UInt8 :=
  setQword (setQword (setQword (setQword (setQword (setQword B j w.val) (j + 1) w.h) (j + 2) w.T)
    (j + 3) w.flags) (j + 4) w.f1) (j + 5) w.f2

/-- The addresses of the five quadwords after the first one of the item at the quadword `j` of the
bytes at `p`, as the displacements `8`, …, `40` reach them. -/
theorem item_addrs (p : BitVec 64) (j : Nat) :
    (p + BitVec.ofNat 64 (8 * j) + 8#64 = p + BitVec.ofNat 64 (8 * (j + 1))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 16#64 = p + BitVec.ofNat 64 (8 * (j + 2))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 24#64 = p + BitVec.ofNat 64 (8 * (j + 3))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 32#64 = p + BitVec.ofNat 64 (8 * (j + 4))) ∧
    (p + BitVec.ofNat 64 (8 * j) + 40#64 = p + BitVec.ofNat 64 (8 * (j + 5))) :=
  ⟨add_qwords p j 1, add_qwords p j 2, add_qwords p j 3, add_qwords p j 4, add_qwords p j 5⟩

/-! ## Writing an item -/

/-- Closes a goal `8 * i + 8 ≤ X.length` in which `X` is a block with quadwords replaced, from a
bound on the length of the block in the context. -/
syntax "qword_bound" : tactic

macro_rules
  | `(tactic| qword_bound) =>
    `(tactic| first | omega | (rw [length_setQword _ (by qword_bound)]; qword_bound))

section
variable {B : List UInt8} {j : Nat} (w : Item)

theorem length_putItem (hj : 8 * (j + 5) + 8 ≤ B.length) : (putItem B j w).length = B.length := by
  unfold putItem
  repeat rw [length_setQword _ (by qword_bound)]

/-- Writing an item leaves the quadwords outside it as they were. -/
theorem qwordAt_putItem_ne {i : Nat} (hj : 8 * (j + 5) + 8 ≤ B.length) (hi : i < j ∨ j + 5 < i) :
    qwordAt (putItem B j w) i = qwordAt B i := by
  unfold putItem
  repeat rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]

/-- Writing an item leaves the bytes after it as they were. -/
theorem drop_putItem {k : Nat} (hj : 8 * (j + 5) + 8 ≤ B.length) (hk : 8 * (j + 5) + 8 ≤ k) :
    (putItem B j w).drop k = B.drop k := by
  unfold putItem
  repeat rw [drop_setQword _ (by qword_bound) (by omega)]

/-- The item read where it was written is the item written. -/
theorem itemAt_putItem (hj : 8 * (j + 5) + 8 ≤ B.length) : itemAt (putItem B j w) j = w := by
  obtain ⟨v, h, T, g, x, y⟩ := w
  simp only [itemAt, putItem, Item.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat first
      | rw [qwordAt_setQword_self _ (by qword_bound)]
      | rw [qwordAt_setQword_ne _ (by qword_bound) (by omega)]

end

/-- Two blocks with the same six quadwords from `j` on hold the same item there. -/
theorem itemAt_congr {B₁ B₂ : List UInt8} {j : Nat}
    (h : ∀ k, k < 6 → qwordAt B₁ (j + k) = qwordAt B₂ (j + k)) : itemAt B₁ j = itemAt B₂ j := by
  have h0 := h 0 (by omega)
  rw [Nat.add_zero] at h0
  simp only [itemAt, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega)]

end GoldilocksAsm
