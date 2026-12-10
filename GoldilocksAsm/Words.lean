module

public import Kraken.SeparationMem

/-! # A block of memory as 64-bit words

A region is a block of bytes in memory. The program reads and writes it one 64-bit word at a time.
This file gives the word at an index of a block (`wordAt`), the block with one word replaced
(`setWord`), and the two facts that connect them to kraken's separation logic: owning a block lets
one read any of its words (`word_sep`), and writing a word turns the block into `setWord`
(`store_word`). Nothing here depends on the x86-64 instructions. -/

public section

namespace GoldilocksAsm

open Std.ExtHashMap

/-- The 64-bit word at index `j` of the block `B` (little-endian, as the machine reads it). -/
@[expose] def wordAt (B : List UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((B.drop (8 * j)).take 8))

/-- The block `B` with the word at index `j` replaced by `v`. -/
@[expose] def setWord (B : List UInt8) (j : Nat) (v : BitVec 64) : List UInt8 :=
  B.take (8 * j) ++ (Int.toBytes 8 v.toInt ++ B.drop (8 * j + 8))

theorem length_setWord {B : List UInt8} {j : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length) :
    (setWord B j v).length = B.length := by
  simp only [setWord, List.length_append, List.length_take, List.length_drop, Int.toBytes_length]
  omega

theorem wordAt_setWord_self {B : List UInt8} {j : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length) :
    wordAt (setWord B j v) j = v := by
  have e : ((setWord B j v).drop (8 * j)).take 8 = Int.toBytes 8 v.toInt := by
    have h1 : (B.take (8 * j)).length = 8 * j := by simp only [List.length_take]; omega
    rw [setWord, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (by rw [Int.toBytes_length]; omega),
      List.take_of_length_le (by rw [Int.toBytes_length]; omega)]
  rw [wordAt, e, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem wordAt_setWord_ne {B : List UInt8} {i j : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length)
    (hij : i ≠ j) : wordAt (setWord B j v) i = wordAt B i := by
  have e : ((setWord B j v).drop (8 * i)).take 8 = (B.drop (8 * i)).take 8 := by
    apply List.ext_getElem?
    intro k
    simp only [setWord, List.getElem?_take, List.getElem?_drop, List.getElem?_append,
      List.length_take, Int.toBytes_length]
    by_cases hk : k < 8
    · simp only [hk, ↓reduceIte]
      by_cases hlt : i < j
      · have h1 : 8 * i + k < min (8 * j) B.length := by omega
        have h2 : 8 * i + k < 8 * j := by omega
        simp only [h1, h2, ↓reduceIte]
      · have h1 : ¬ 8 * i + k < min (8 * j) B.length := by omega
        have h2 : ¬ 8 * i + k - min (8 * j) B.length < 8 := by omega
        simp only [h1, h2, ↓reduceIte]
        congr 1; omega
    · simp only [hk, ↓reduceIte]
  rw [wordAt, wordAt, e]

/-- What is left of the block `B` at `p`, with frame `R`, when the word at index `j` is taken out. -/
@[expose] def WordRest (B : List UInt8) (p : BitVec 64) (j : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((B.take (8 * j)).At p) ⋆ (Eq ((B.drop (8 * j + 8)).At (p + BitVec.ofNat 64 (8 * j) + 8#64)) ⋆ R)

private theorem block_split (B : List UInt8) (p : BitVec 64) (j : Nat) (h : 8 * j + 8 ≤ B.length)
    (hl : B.length ≤ 2 ^ 64) (bs : List UInt8) (hbs : bs.length = 8) :
    Eq ((B.take (8 * j) ++ (bs ++ B.drop (8 * j + 8))).At p) =
      Eq ((B.take (8 * j)).At p) ⋆
        (Eq (bs.At (p + BitVec.ofNat 64 (8 * j))) ⋆
          Eq ((B.drop (8 * j + 8)).At (p + BitVec.ofNat 64 (8 * j) + 8#64))) := by
  have h1 : (B.take (8 * j)).length = 8 * j := by simp only [List.length_take]; omega
  rw [Mem.At_append_sep _ _ _ (by
      simp only [List.length_append, List.length_take, List.length_drop, hbs]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_drop, hbs]; omega), h1, hbs]

private theorem block_eq (B : List UInt8) (j : Nat) :
    B = B.take (8 * j) ++ ((B.drop (8 * j)).take 8 ++ B.drop (8 * j + 8)) := by
  rw [show B.drop (8 * j + 8) = (B.drop (8 * j)).drop 8 by rw [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

/-- Owning the block `B` at `p` gives the eight bytes of its word at index `j`, at `p + 8 * j`. -/
theorem word_sep {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (j : Nat)
    (hm : m =⋆ Eq (B.At p) ⋆ R) (h : 8 * j + 8 ≤ B.length) (hl : B.length ≤ 2 ^ 64) :
    m =⋆ Eq (((B.drop (8 * j)).take 8).At (p + BitVec.ofNat 64 (8 * j))) ⋆ WordRest B p j R := by
  have hbs : ((B.drop (8 * j)).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop]; omega
  rw [block_eq B j, block_split B p j h hl _ hbs] at hm
  rw [WordRest, ← sep_assoc, ← sep_assoc, sep_comm (Eq _) (Eq ((B.take (8 * j)).At p))]
  rw [← sep_assoc] at hm
  exact hm

theorem length_word {B : List UInt8} (j : Nat) (h : 8 * j + 8 ≤ B.length) :
    ((B.drop (8 * j)).take 8).length = 8 := by
  simp only [List.length_take, List.length_drop]; omega

/-- Writing `v` at `p + 8 * j` into memory that holds the block `B` at `p` gives `setWord B j v`. -/
theorem store_word {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (j : Nat)
    (v : BitVec 64) (hm : m =⋆ Eq (B.At p) ⋆ R) (h : 8 * j + 8 ≤ B.length) (hl : B.length ≤ 2 ^ 64) :
    Mem.storeInt m (p + BitVec.ofNat 64 (8 * j)) 8 v.toInt =⋆ Eq ((setWord B j v).At p) ⋆ R := by
  have hs := Mem.storeInt_sep _ 8 _ _ m ⟨word_sep j hm h hl, length_word j h⟩ v.toInt
  rw [setWord, block_split B p j h hl _ (Int.toBytes_length 8 _)]
  rw [WordRest, ← sep_assoc, ← sep_assoc] at hs
  rw [← sep_assoc, sep_comm (Eq ((B.take (8 * j)).At p))]
  exact hs

/-! ## A block held in memory -/

/-- Memory `m` holds the block `B` at `p` with frame `R`, and `B` has at least `J` words. -/
@[expose] def Holds (m : Mem 64) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop) (J : Nat) : Prop :=
  (m =⋆ Eq (B.At p) ⋆ R) ∧ 8 * J ≤ B.length ∧ B.length ≤ 2 ^ 64

theorem Holds.word {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (j : Nat) (hj : j < J) :
    m =⋆ Eq (((B.drop (8 * j)).take 8).At (p + BitVec.ofNat 64 (8 * j))) ⋆ WordRest B p j R :=
  word_sep j h.1 (by have := h.2.1; omega) h.2.2

theorem Holds.word0 {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (hj : 0 < J) :
    m =⋆ Eq (((B.drop (8 * 0)).take 8).At p) ⋆ WordRest B p 0 R := by
  have := h.word 0 hj
  rwa [Nat.mul_zero, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at this

theorem Holds.len {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (j : Nat) (hj : j < J) : ((B.drop (8 * j)).take 8).length = 8 :=
  length_word j (by have := h.2.1; omega)

theorem Holds.store {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (j : Nat) (v : BitVec 64) (hj : j < J) :
    Holds (Mem.storeInt m (p + BitVec.ofNat 64 (8 * j)) 8 v.toInt) (setWord B j v) p R J := by
  have h1 : 8 * j + 8 ≤ B.length := by have := h.2.1; omega
  exact ⟨store_word j v h.1 h1 h.2.2, by rw [length_setWord v h1]; exact h.2.1,
    by rw [length_setWord v h1]; exact h.2.2⟩

theorem Holds.store0 {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (v : BitVec 64) (hj : 0 < J) :
    Holds (Mem.storeInt m p 8 v.toInt) (setWord B 0 v) p R J := by
  have := h.store 0 v hj
  rwa [Nat.mul_zero, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at this

/-! ## Items: six consecutive words -/

/-- The six words of an attestation, as the procedure receives them and as a region stores them. -/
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
@[expose] def npair (f x : BitVec 64) : BitVec 64 := if f &&& 3#64 &&& 2#64 = 0#64 then 0#64 else x

/-- The form in which an item is stored: only the two flag bits, and an absent finality pair as two
zeros. -/
@[expose] def Item.norm (w : Item) : Item :=
  { w with flags := w.flags &&& 3#64, f1 := npair w.flags w.f1, f2 := npair w.flags w.f2 }

/-- The six words of the block `B` that start at word `j`. -/
@[expose] def itemAt (B : List UInt8) (j : Nat) : Item :=
  ⟨wordAt B j, wordAt B (j + 1), wordAt B (j + 2), wordAt B (j + 3), wordAt B (j + 4), wordAt B (j + 5)⟩

/-- The block `B` with the six words of `w` written from word `j` on. -/
@[expose] def putItem (B : List UInt8) (j : Nat) (w : Item) : List UInt8 :=
  setWord (setWord (setWord (setWord (setWord (setWord B j w.val) (j + 1) w.h) (j + 2) w.T)
    (j + 3) w.flags) (j + 4) w.f1) (j + 5) w.f2

end GoldilocksAsm
