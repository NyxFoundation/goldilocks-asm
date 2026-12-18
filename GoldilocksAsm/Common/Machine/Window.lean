module

public import GoldilocksAsm.Common.Machine.Qwords
public import Kraken.X64.Stack

/-! # A window of bytes

A procedure that gets a pointer into the middle of some bytes owns the quadwords from there on as
bytes of their own. `window` is these quadwords, `setWindow` puts other bytes in their place, and
`window_sep` says that the memory that holds the whole is the memory that holds the window and the
memory that holds the bytes before and after it (`Around`); `window_sep_two` says the same of two
windows. Nothing here depends on the x86-64 instructions. -/

public section

namespace GoldilocksAsm

open Kraken.X64.Stack
open Std.ExtHashMap

private instance : Std.Associative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_assoc⟩

private instance : Std.Commutative (sep (key := BitVec 64) (value := UInt8)) := ⟨sep_comm⟩

/-- The `n` quadwords of the bytes `W` from the quadword `a` on. -/
@[expose] def window (W : List UInt8) (a n : Nat) : List UInt8 := (W.drop (8 * a)).take (8 * n)

/-- The bytes `W` with the bytes `V` in the place of its quadwords from `a` on. -/
@[expose] def setWindow (W : List UInt8) (a : Nat) (V : List UInt8) : List UInt8 :=
  W.take (8 * a) ++ (V ++ W.drop (8 * a + V.length))

/-- Two quadwords are the same when their eight bytes are. -/
private theorem qwordAt_congr {X Y : List UInt8} {j k : Nat}
    (h : ∀ i, i < 8 → X[8 * j + i]? = Y[8 * k + i]?) : qwordAt X j = qwordAt Y k := by
  have e : (X.drop (8 * j)).take 8 = (Y.drop (8 * k)).take 8 := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hi : i < 8
    · simp only [hi, ↓reduceIte]
      exact h i hi
    · simp only [hi, ↓reduceIte]
  rw [qwordAt, qwordAt, e]

variable {W V : List UInt8} {a n j : Nat}

theorem length_window (h : 8 * (a + n) ≤ W.length) : (window W a n).length = 8 * n := by
  rw [window, List.length_take, List.length_drop]
  omega

theorem qwordAt_window (hj : j < n) : qwordAt (window W a n) j = qwordAt W (a + j) := by
  refine qwordAt_congr fun i hi => ?_
  have h1 : 8 * j + i < 8 * n := by omega
  simp only [window, List.getElem?_take, List.getElem?_drop, h1, ↓reduceIte]
  congr 1
  omega

theorem length_setWindow (hV : V.length = 8 * n) (h : 8 * (a + n) ≤ W.length) :
    (setWindow W a V).length = W.length := by
  rw [setWindow, List.length_append, List.length_append, List.length_take, List.length_drop]
  omega

/-- The quadwords before the window are as they were. -/
theorem qwordAt_setWindow_of_lt (h : 8 * a ≤ W.length) (hj : j < a) :
    qwordAt (setWindow W a V) j = qwordAt W j := by
  refine qwordAt_congr fun i hi => ?_
  have h1 : 8 * j + i < min (8 * a) W.length := by omega
  have h2 : 8 * j + i < 8 * a := by omega
  simp only [setWindow, List.getElem?_append, List.length_take, h1, ↓reduceIte,
    List.getElem?_take, h2]

/-- The quadwords of the window are those of the bytes put there. -/
theorem qwordAt_setWindow_window (h : 8 * a ≤ W.length) (hV : V.length = 8 * n) (hj : j < n) :
    qwordAt (setWindow W a V) (a + j) = qwordAt V j := by
  refine qwordAt_congr fun i hi => ?_
  have h1 : ¬ 8 * (a + j) + i < min (8 * a) W.length := by omega
  have h2 : 8 * (a + j) + i - min (8 * a) W.length < V.length := by omega
  simp only [setWindow, List.getElem?_append, List.length_take, h1, ↓reduceIte, h2]
  congr 1
  omega

/-- The quadwords after the window are as they were. -/
theorem qwordAt_setWindow_of_ge (h : 8 * a ≤ W.length) (hV : V.length = 8 * n)
    (hj : a + n ≤ j) : qwordAt (setWindow W a V) j = qwordAt W j := by
  refine qwordAt_congr fun i hi => ?_
  have h1 : ¬ 8 * j + i < min (8 * a) W.length := by omega
  have h2 : ¬ 8 * j + i - min (8 * a) W.length < V.length := by omega
  simp only [setWindow, List.getElem?_append, List.length_take, h1, ↓reduceIte, h2,
    List.getElem?_drop]
  congr 1
  omega

/-- The bytes with their own window in its place are the bytes. -/
theorem setWindow_window (h : 8 * (a + n) ≤ W.length) : setWindow W a (window W a n) = W := by
  rw [setWindow, length_window h, window, ← List.drop_drop, ← List.append_assoc]
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- The memory that holds the bytes of `W` at `o` before and after its window of `n` quadwords from
`a` on. -/
@[expose] def Around (W : List UInt8) (o : BitVec 64) (a n : Nat) : Mem 64 → Prop :=
  Eq ((W.take (8 * a)).At o) ⋆
    Eq ((W.drop (8 * a + 8 * n)).At (o + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * n)))

/-- **The memory of a window**: the memory that holds the bytes `W` at `o` with `V` in the place of
the `n` quadwords from `a` on is the memory that holds `V` there and the memory that holds the bytes
of `W` before and after it (`Around`). -/
theorem window_sep (o : BitVec 64) (hV : V.length = 8 * n) (h : 8 * (a + n) ≤ W.length)
    (hl : W.length ≤ 2 ^ 64) :
    Eq ((setWindow W a V).At o) = Eq (V.At (o + BitVec.ofNat 64 (8 * a))) ⋆ Around W o a n := by
  have hX : (W.take (8 * a)).length = 8 * a := by rw [List.length_take]; omega
  have hZ : (W.drop (8 * a + 8 * n)).length = W.length - (8 * a + 8 * n) := List.length_drop
  rw [setWindow, hV, Mem.At_append_sep _ _ o (by rw [hX, List.length_append, hV, hZ]; omega), hX,
    Mem.At_append_sep _ _ _ (by rw [hV, hZ]; omega), hV, Around]
  ac_rfl

/-- The window of the first quadwords of some bytes is that of the bytes. -/
theorem window_take {c : Nat} (h : a + n ≤ c) : window (W.take (8 * c)) a n = window W a n := by
  apply List.ext_getElem?
  intro i
  simp only [window, List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < 8 * n
  · have h1 : 8 * a + i < 8 * c := by omega
    simp only [hi, h1, ↓reduceIte]
  · simp only [hi, ↓reduceIte]

/-- The memory that holds the bytes of `W` at `o` outside two windows: `n` quadwords from `a` on,
and then `k` quadwords from `c` on. -/
@[expose] def AroundTwo (W : List UInt8) (o : BitVec 64) (a n c k : Nat) : Mem 64 → Prop :=
  Around (W.take (8 * c)) o a n ⋆
    Eq ((W.drop (8 * c + 8 * k)).At (o + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 (8 * k)))

/-- **The memory of two windows**: the memory that holds the bytes `W` at `o` is the memory that
holds its window of `n` quadwords from `a` on, the memory that holds its window of `k` quadwords
from `c` on, after the first one, and the memory that holds the bytes outside the two
(`AroundTwo`). -/
theorem window_sep_two (o : BitVec 64) {c k : Nat} (h1 : a + n ≤ c) (h2 : 8 * (c + k) ≤ W.length)
    (hl : W.length ≤ 2 ^ 64) :
    Eq (W.At o) = Eq ((window W a n).At (o + BitVec.ofNat 64 (8 * a))) ⋆
      (Eq ((window W c k).At (o + BitVec.ofNat 64 (8 * c))) ⋆ AroundTwo W o a n c k) := by
  have e1 : Eq (W.At o) =
      Eq ((window W c k).At (o + BitVec.ofNat 64 (8 * c))) ⋆ Around W o c k := by
    rw [← window_sep o (length_window h2) h2 hl, setWindow_window h2]
  have hT : (W.take (8 * c)).length = 8 * c := by rw [List.length_take]; omega
  have h3 : 8 * (a + n) ≤ (W.take (8 * c)).length := by rw [hT]; omega
  have e2 : Eq ((W.take (8 * c)).At o) =
      Eq ((window (W.take (8 * c)) a n).At (o + BitVec.ofNat 64 (8 * a))) ⋆
        Around (W.take (8 * c)) o a n := by
    rw [← window_sep o (length_window h3) h3 (by rw [hT]; omega), setWindow_window h3]
  rw [e1, Around, e2, window_take h1, AroundTwo]
  ac_rfl

end GoldilocksAsm
