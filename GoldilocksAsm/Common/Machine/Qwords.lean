module

public import Kraken.SeparationMem

/-! # Memory as quadwords

A concrete state is a sequence of bytes in memory. The program reads and writes them one quadword at
a time. This file gives the quadword at an index of such a sequence (`qwordAt`), the sequence with
one quadword replaced (`setQword`), and the two facts that connect them to kraken's separation
logic: owning a sequence lets one read any of its quadwords (`qword_sep`), and writing a quadword
turns the sequence into `setQword` (`store_qword`). It also gives the sequence with a run of
quadwords copied to another place (`copyQwords`), the sequence with a list of quadwords written
(`writes`), and the sequence with one value written at a list of places (`fillQwords`). Nothing here
depends on the x86-64 instructions. -/

public section

namespace GoldilocksAsm

open Std.ExtHashMap

/-- The quadword at index `j` of the bytes `B` (little-endian, as the machine reads it). -/
@[expose] def qwordAt (B : List UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (Int.ofBytes ((B.drop (8 * j)).take 8))

/-- The bytes `B` with the quadword at index `j` replaced by `v`. -/
@[expose] def setQword (B : List UInt8) (j : Nat) (v : BitVec 64) : List UInt8 :=
  B.take (8 * j) ++ (Int.toBytes 8 v.toInt ++ B.drop (8 * j + 8))

theorem length_setQword {B : List UInt8} {j : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length) :
    (setQword B j v).length = B.length := by
  simp only [setQword, List.length_append, List.length_take, List.length_drop, Int.toBytes_length]
  omega

theorem qwordAt_setQword_self {B : List UInt8} {j : Nat} (v : BitVec 64)
    (h : 8 * j + 8 ≤ B.length) :
    qwordAt (setQword B j v) j = v := by
  have e : ((setQword B j v).drop (8 * j)).take 8 = Int.toBytes 8 v.toInt := by
    have h1 : (B.take (8 * j)).length = 8 * j := by simp only [List.length_take]; omega
    rw [setQword, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (by rw [Int.toBytes_length]; omega),
      List.take_of_length_le (by rw [Int.toBytes_length]; omega)]
  rw [qwordAt, e, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

theorem qwordAt_setQword_ne {B : List UInt8} {i j : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length)
    (hij : i ≠ j) : qwordAt (setQword B j v) i = qwordAt B i := by
  have e : ((setQword B j v).drop (8 * i)).take 8 = (B.drop (8 * i)).take 8 := by
    apply List.ext_getElem?
    intro k
    simp only [setQword, List.getElem?_take, List.getElem?_drop, List.getElem?_append,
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
  rw [qwordAt, qwordAt, e]

/-- Replacing a quadword leaves the bytes after it as they were. -/
theorem drop_setQword {B : List UInt8} {j k : Nat} (v : BitVec 64) (h : 8 * j + 8 ≤ B.length)
    (hk : 8 * j + 8 ≤ k) : (setQword B j v).drop k = B.drop k := by
  apply List.ext_getElem?
  intro i
  simp only [setQword, List.getElem?_drop, List.getElem?_append, List.length_take,
    Int.toBytes_length]
  have h1 : ¬ k + i < min (8 * j) B.length := by omega
  have h2 : ¬ k + i - min (8 * j) B.length < 8 := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1; omega

/-- What is left of the bytes `B` at `p`, with frame `R`, when the quadword at index `j` is taken
out. -/
@[expose] def QwordRest (B : List UInt8) (p : BitVec 64) (j : Nat) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq ((B.take (8 * j)).At p) ⋆ (Eq
    ((B.drop (8 * j + 8)).At (p + BitVec.ofNat 64 (8 * j) + 8#64)) ⋆ R)

private theorem bytes_split (B : List UInt8) (p : BitVec 64) (j : Nat) (h : 8 * j + 8 ≤ B.length)
    (hl : B.length ≤ 2 ^ 64) (bs : List UInt8) (hbs : bs.length = 8) :
    Eq ((B.take (8 * j) ++ (bs ++ B.drop (8 * j + 8))).At p) =
      Eq ((B.take (8 * j)).At p) ⋆
        (Eq (bs.At (p + BitVec.ofNat 64 (8 * j))) ⋆
          Eq ((B.drop (8 * j + 8)).At (p + BitVec.ofNat 64 (8 * j) + 8#64))) := by
  have h1 : (B.take (8 * j)).length = 8 * j := by simp only [List.length_take]; omega
  rw [Mem.At_append_sep _ _ _ (by
      simp only [List.length_append, List.length_take, List.length_drop, hbs]; omega),
    Mem.At_append_sep _ _ _ (by simp only [List.length_drop, hbs]; omega), h1, hbs]

private theorem bytes_eq (B : List UInt8) (j : Nat) :
    B = B.take (8 * j) ++ ((B.drop (8 * j)).take 8 ++ B.drop (8 * j + 8)) := by
  rw [show B.drop (8 * j + 8) = (B.drop (8 * j)).drop 8 by rw [List.drop_drop],
    List.take_append_drop, List.take_append_drop]

/-- Owning the bytes `B` at `p` gives the eight bytes of its quadword at index `j`, at `p + 8 *
j`. -/
theorem qword_sep {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (j : Nat)
    (hm : m =⋆ Eq (B.At p) ⋆ R) (h : 8 * j + 8 ≤ B.length) (hl : B.length ≤ 2 ^ 64) :
    m =⋆ Eq (((B.drop (8 * j)).take 8).At (p + BitVec.ofNat 64 (8 * j))) ⋆ QwordRest B p j R := by
  have hbs : ((B.drop (8 * j)).take 8).length = 8 := by
    simp only [List.length_take, List.length_drop]; omega
  rw [bytes_eq B j, bytes_split B p j h hl _ hbs] at hm
  rw [QwordRest, ← sep_assoc, ← sep_assoc, sep_comm (Eq _) (Eq ((B.take (8 * j)).At p))]
  rw [← sep_assoc] at hm
  exact hm

theorem length_qword {B : List UInt8} (j : Nat) (h : 8 * j + 8 ≤ B.length) :
    ((B.drop (8 * j)).take 8).length = 8 := by
  simp only [List.length_take, List.length_drop]; omega

/-- Writing `v` at `p + 8 * j` into memory that holds the bytes `B` at `p` gives `setQword B j v`.
-/
theorem store_qword {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (j : Nat)
    (v : BitVec 64) (hm : m =⋆ Eq (B.At p) ⋆ R) (h : 8 * j + 8 ≤ B.length)
    (hl : B.length ≤ 2 ^ 64) :
    Mem.storeInt m (p + BitVec.ofNat 64 (8 * j)) 8 v.toInt =⋆ Eq ((setQword B j v).At p) ⋆ R := by
  have hs := Mem.storeInt_sep _ 8 _ _ m ⟨qword_sep j hm h hl, length_qword j h⟩ v.toInt
  rw [setQword, bytes_split B p j h hl _ (Int.toBytes_length 8 _)]
  rw [QwordRest, ← sep_assoc, ← sep_assoc] at hs
  rw [← sep_assoc, sep_comm (Eq ((B.take (8 * j)).At p))]
  exact hs

/-- The address of the quadword `d` quadwords after the quadword `j` of the bytes at `p`. -/
theorem add_qwords (p : BitVec 64) (j d : Nat) :
    p + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * d) = p + BitVec.ofNat 64 (8 * (j + d)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- Memory that holds one thing and then another holds them in the other order. -/
theorem swap {m : Mem 64} {P Q R : Mem 64 → Prop} (h : m =⋆ P ⋆ (Q ⋆ R)) : m =⋆ Q ⋆ (P ⋆ R) := by
  rw [sep_comm_l]; exact h

/-! ## Bytes held in memory -/

/-- Memory `m` holds the bytes `B` at `p` with frame `R`, and `B` has at least `J` quadwords. -/
@[expose] def Holds (m : Mem 64) (B : List UInt8) (p : BitVec 64) (R : Mem 64 → Prop)
    (J : Nat) : Prop :=
  (m =⋆ Eq (B.At p) ⋆ R) ∧ 8 * J ≤ B.length ∧ B.length ≤ 2 ^ 64

theorem Holds.qword {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (j : Nat) (hj : j < J) :
    m =⋆ Eq (((B.drop (8 * j)).take 8).At (p + BitVec.ofNat 64 (8 * j))) ⋆ QwordRest B p j R :=
  qword_sep j h.1 (by have := h.2.1; omega) h.2.2

theorem Holds.qword0 {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (hj : 0 < J) :
    m =⋆ Eq (((B.drop (8 * 0)).take 8).At p) ⋆ QwordRest B p 0 R := by
  have := h.qword 0 hj
  rwa [Nat.mul_zero, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at this

theorem Holds.len {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (j : Nat) (hj : j < J) : ((B.drop (8 * j)).take 8).length = 8 :=
  length_qword j (by have := h.2.1; omega)

theorem Holds.store {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (j : Nat) (v : BitVec 64) (hj : j < J) :
    Holds (Mem.storeInt m (p + BitVec.ofNat 64 (8 * j)) 8 v.toInt) (setQword B j v) p R J := by
  have h1 : 8 * j + 8 ≤ B.length := by have := h.2.1; omega
  exact ⟨store_qword j v h.1 h1 h.2.2, by rw [length_setQword v h1]; exact h.2.1,
    by rw [length_setQword v h1]; exact h.2.2⟩

theorem Holds.store0 {m : Mem 64} {B : List UInt8} {p : BitVec 64} {R : Mem 64 → Prop} {J : Nat}
    (h : Holds m B p R J) (v : BitVec 64) (hj : 0 < J) :
    Holds (Mem.storeInt m p 8 v.toInt) (setQword B 0 v) p R J := by
  have := h.store 0 v hj
  rwa [Nat.mul_zero, show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at this

/-! ## Copying quadwords -/

/-- The bytes `B` with `k` of its quadwords, from index `src` on, copied to the quadwords from index
`dst` on. -/
@[expose] def copyQwords (B : List UInt8) (src dst : Nat) : Nat → List UInt8
  | 0 => B
  | k + 1 => setQword (copyQwords B src dst k) (dst + k) (qwordAt B (src + k))

theorem length_copyQwords {B : List UInt8} {src dst k : Nat} (h : 8 * (dst + k) ≤ B.length) :
    (copyQwords B src dst k).length = B.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copyQwords, length_setQword _ (by rw [ih (by omega)]; omega), ih (by omega)]

/-- Copying leaves the quadwords before the destination as they were. -/
theorem qwordAt_copyQwords_of_lt {B : List UInt8} {src dst k j : Nat}
    (h : 8 * (dst + k) ≤ B.length) (hj : j < dst) :
    qwordAt (copyQwords B src dst k) j = qwordAt B j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copyQwords, qwordAt_setQword_ne _ (by rw [length_copyQwords (by omega)]; omega) (by omega),
      ih (by omega)]

/-- Copying leaves the quadwords after the destination as they were. -/
theorem qwordAt_copyQwords_of_ge {B : List UInt8} {src dst k j : Nat}
    (h : 8 * (dst + k) ≤ B.length) (hj : dst + k ≤ j) :
    qwordAt (copyQwords B src dst k) j = qwordAt B j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copyQwords, qwordAt_setQword_ne _ (by rw [length_copyQwords (by omega)]; omega) (by omega),
      ih (by omega) (by omega)]

/-- The quadwords of the destination are those of the source. -/
theorem qwordAt_copyQwords {B : List UInt8} {src dst k j : Nat}
    (h : 8 * (dst + k) ≤ B.length) (hj : j < k) :
    qwordAt (copyQwords B src dst k) (dst + j) = qwordAt B (src + j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [copyQwords]
    by_cases e : j = k
    · subst e
      exact qwordAt_setQword_self _ (by rw [length_copyQwords (by omega)]; omega)
    · rw [qwordAt_setQword_ne _ (by rw [length_copyQwords (by omega)]; omega) (by omega),
        ih (by omega) (by omega)]

/-! ## Writing a list of quadwords -/

/-- The bytes `B` with the quadwords of the list written, each at its index. -/
@[expose] def writes (B : List UInt8) : List (Nat × BitVec 64) → List UInt8
  | [] => B
  | (j, v) :: l => setQword (writes B l) j v

theorem length_writes {B : List UInt8} :
    ∀ l : List (Nat × BitVec 64), (∀ e ∈ l, 8 * e.1 + 8 ≤ B.length) → (writes B l).length = B.length
  | [], _ => rfl
  | (j, v) :: l, h => by
    have ih := length_writes l fun e he => h e (List.mem_cons_of_mem _ he)
    have hj := h (j, v) List.mem_cons_self
    rw [writes, length_setQword v (by rw [ih]; exact hj), ih]

/-- A quadword of `writes B l` is the one the list gives for its index, and the one of `B` when
the list gives none. -/
theorem qwordAt_writes {B : List UInt8} (i : Nat) :
    ∀ l : List (Nat × BitVec 64), (∀ e ∈ l, 8 * e.1 + 8 ≤ B.length) →
      qwordAt (writes B l) i = (l.lookup i).getD (qwordAt B i)
  | [], _ => rfl
  | (j, v) :: l, h => by
    have hl := length_writes l fun e he => h e (List.mem_cons_of_mem _ he)
    have ih := qwordAt_writes i l fun e he => h e (List.mem_cons_of_mem _ he)
    have hj := h (j, v) List.mem_cons_self
    by_cases hij : i = j
    · subst hij
      rw [writes, qwordAt_setQword_self v (by rw [hl]; exact hj)]
      simp only [List.lookup_cons_self, Option.getD_some]
    · rw [writes, qwordAt_setQword_ne v (by rw [hl]; exact hj) hij, ih]
      have : (i == j) = false := by simpa using hij
      simp only [List.lookup_cons, this]

/-! ## Writing one value at a list of quadwords -/

/-- The bytes `B` with `v` written at each of the quadwords of the list. -/
@[expose] def fillQwords (B : List UInt8) (js : List Nat) (v : BitVec 64) : List UInt8 :=
  js.foldl (fun X j => setQword X j v) B

theorem length_fillQwords (v : BitVec 64) : ∀ (js : List Nat) {B : List UInt8},
    (∀ j ∈ js, 8 * j + 8 ≤ B.length) → (fillQwords B js v).length = B.length
  | [], _, _ => rfl
  | j :: js, B, h => by
    have hj := length_setQword v (h j List.mem_cons_self)
    have := length_fillQwords v js (B := setQword B j v) fun i hi => by
      rw [hj]; exact h i (List.mem_cons_of_mem _ hi)
    exact this.trans hj

/-- A quadword of `fillQwords B js v` is `v` at the indices of the list, and that of `B`
elsewhere. -/
theorem qwordAt_fillQwords (v : BitVec 64) (i : Nat) : ∀ (js : List Nat) {B : List UInt8},
    (∀ j ∈ js, 8 * j + 8 ≤ B.length) →
      qwordAt (fillQwords B js v) i = if i ∈ js then v else qwordAt B i
  | [], _, _ => by simp only [fillQwords, List.foldl_nil, List.not_mem_nil, ↓reduceIte]
  | j :: js, B, h => by
    have hj := length_setQword v (h j List.mem_cons_self)
    have ih := qwordAt_fillQwords v i js (B := setQword B j v) fun i hi => by
      rw [hj]; exact h i (List.mem_cons_of_mem _ hi)
    show qwordAt (fillQwords (setQword B j v) js v) i = _
    rw [ih]
    by_cases hi : i ∈ js
    · rw [ite_eq_left hi, ite_eq_left (List.mem_cons_of_mem _ hi)]
    · rw [ite_eq_right hi]
      by_cases e : i = j
      · subst e
        rw [ite_eq_left List.mem_cons_self, qwordAt_setQword_self v (h i List.mem_cons_self)]
      · rw [ite_eq_right (fun hm => (List.mem_cons.1 hm).elim e hi),
          qwordAt_setQword_ne v (h j List.mem_cons_self) e]

/-! ## Zeros -/

/-- Every quadword of a sequence of zeros is zero. -/
theorem qwordAt_zeros (N i : Nat) : qwordAt (List.replicate N (0 : UInt8)) i = 0#64 := by
  have z : ∀ k, Int.ofBytes (List.replicate k (0 : UInt8)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, Int.ofBytes_cons, ih]; rfl
  rw [qwordAt, List.drop_replicate, List.take_replicate, z]; rfl

end GoldilocksAsm
