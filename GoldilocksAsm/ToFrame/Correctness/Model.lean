module

public import GoldilocksAsm.ToFrame.Executable
public import GoldilocksAsm.Common.ConcreteState.Tree

/-! # The FG frame, step by step on quadwords

What the procedure of the FG frame (`ToFrame/Program.lean`) writes, on the quadwords of the concrete
state and of the frame output and with no machine in sight. Two lists of indices of blocks say what
a frame output holds so far (`FrameHolds`): the blocks of the tree and the viable heads. `putTree`
and `putHead` write one more of each. `ToFrame/Correctness/Symbolic.lean` proves that the assembly
does exactly that for the blocks of the tree (`inTree`) and the viable heads (`isHead`), and
`absFrameOutput_eq` that the frame output then stands for what `toFrameExecutable` returns. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The two tests on a block -/

/-- Whether `F` is an ancestor of the block at index `i` of `B`, as the walk over the blocks up to
the block itself decides it. -/
def inTree (B : List UInt8) (i : Nat) : Bool :=
  anc (treeTo B (i + 1)) (qwordAt B 98).toNat (qwordAt B (blockAt i)).toNat

/-- Whether the block at index `i` of `B` is viable, with the walk over the blocks up to the block
itself. -/
def viableAt (B : List UInt8) (i : Nat) : Bool :=
  viable (treeTo B (i + 1)) (qwordAt B 99).toNat (qwordAt B 100).toNat (qwordAt B 101).toNat
    (qwordAt B (blockAt i)).toNat (qwordAt B (blockAt i + 5)).toNat

/-- Whether the block at index `i` of `B` is a viable head of the frame. -/
def isHead (B : List UInt8) (i : Nat) : Bool := inTree B i && viableAt B i

/-! ## What a frame output holds -/

/-- The frame output `W` holds the root of `F` of the concrete state `B`, the blocks of `B` at the
indices `ts` as the blocks of the tree, and those at the indices `hs` as the viable heads. -/
structure FrameHolds (B W : List UInt8) (ts hs : List Nat) : Prop where
  size : W.length = frameBytes
  treeCount : qwordAt W 0 = BitVec.ofNat 64 ts.length
  finalized : qwordAt W 1 = qwordAt B 98
  headCount : qwordAt W 2 = BitVec.ofNat 64 hs.length
  tree : ∀ j i, ts[j]? = some i → ∀ k, k < 3 →
    qwordAt W (3 + 3 * j + k) = qwordAt B (blockAt i + k)
  heads : ∀ j i, hs[j]? = some i → qwordAt W (51 + j) = qwordAt B (blockAt i)

/-- The frame output `W` with the root of `F` of `B` written and the two numbers set to 0. -/
def frameStart (B W : List UInt8) : List UInt8 :=
  setQword (setQword (setQword W 1 (qwordAt B 98)) 0 0#64) 2 0#64

/-- The frame output `W` with the block at index `i` of `B` written as the block number `c` of the
tree, and the number of the blocks of the tree raised by one. -/
def putTree (B W : List UInt8) (c i : Nat) : List UInt8 :=
  setQword (setQword (setQword (setQword W (3 + 3 * c) (qwordAt B (blockAt i))) (3 + 3 * c + 1)
    (qwordAt B (blockAt i + 1))) (3 + 3 * c + 2) (qwordAt B (blockAt i + 2))) 0
    (BitVec.ofNat 64 c + 1#64)

/-- The frame output `W` with the root of the block at index `i` of `B` written as the viable head
number `c`, and the number of viable heads raised by one. -/
def putHead (B W : List UInt8) (c i : Nat) : List UInt8 :=
  setQword (setQword W (51 + c) (qwordAt B (blockAt i))) 2 (BitVec.ofNat 64 c + 1#64)

private theorem getElem?_concat {l : List Nat} {a j i : Nat} (h : (l ++ [a])[j]? = some i) :
    l[j]? = some i ∧ j < l.length ∨ j = l.length ∧ i = a := by
  rcases Nat.lt_trichotomy j l.length with hj | hj | hj
  · rw [List.getElem?_append_left hj] at h; exact .inl ⟨h, hj⟩
  · subst hj
    rw [List.getElem?_concat_length] at h
    exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at h
    exact absurd h (by simp)

theorem frameStart_holds (B : List UInt8) {W : List UInt8} (hW : W.length = frameBytes) :
    FrameHolds B (frameStart B W) [] [] := by
  have hb : frameBytes = 536 := rfl
  have l1 := length_setQword (B := W) (j := 1) (qwordAt B 98) (by omega)
  have l2 := length_setQword (B := setQword W 1 (qwordAt B 98)) (j := 0) 0#64 (by omega)
  have l3 := length_setQword (B := setQword (setQword W 1 (qwordAt B 98)) 0 0#64) (j := 2) 0#64
    (by omega)
  refine ⟨by rw [frameStart, l3, l2, l1, hW], ?_, ?_, ?_, fun j i h => ?_, fun j i h => ?_⟩
  · rw [frameStart, qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_self _ (by omega)]; rfl
  · rw [frameStart, qwordAt_setQword_ne _ (by omega) (by omega),
      qwordAt_setQword_ne _ (by omega) (by omega), qwordAt_setQword_self _ (by omega)]
  · rw [frameStart, qwordAt_setQword_self _ (by omega)]; rfl
  · simp at h
  · simp at h

section
variable {B W : List UInt8} {ts hs : List Nat}

theorem FrameHolds.putTree (h : FrameHolds B W ts hs) (hc : ts.length < blockCapacity) (i : Nat) :
    FrameHolds B (putTree B W ts.length i) (ts ++ [i]) hs := by
  have hb : frameBytes = 536 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hW := h.size
  generalize hcc : ts.length = c at hc
  have l1 := length_setQword (B := W) (j := 3 + 3 * c) (qwordAt B (blockAt i)) (by omega)
  have l2 := length_setQword (B := setQword W (3 + 3 * c) (qwordAt B (blockAt i)))
    (j := 3 + 3 * c + 1) (qwordAt B (blockAt i + 1)) (by omega)
  have l3 := length_setQword (B := setQword (setQword W (3 + 3 * c) (qwordAt B (blockAt i)))
    (3 + 3 * c + 1) (qwordAt B (blockAt i + 1))) (j := 3 + 3 * c + 2) (qwordAt B (blockAt i + 2))
    (by omega)
  have q : ∀ a, qwordAt (GoldilocksAsm.putTree B W c i) a =
      if a = 0 then BitVec.ofNat 64 c + 1#64
      else if a = 3 + 3 * c + 2 then qwordAt B (blockAt i + 2)
      else if a = 3 + 3 * c + 1 then qwordAt B (blockAt i + 1)
      else if a = 3 + 3 * c then qwordAt B (blockAt i) else qwordAt W a := by
    intro a
    unfold GoldilocksAsm.putTree
    by_cases h0 : a = 0
    · rw [ite_eq_left h0, h0, qwordAt_setQword_self _ (by omega)]
    rw [ite_eq_right h0, qwordAt_setQword_ne _ (by omega) h0]
    by_cases h1 : a = 3 + 3 * c + 2
    · rw [ite_eq_left h1, h1, qwordAt_setQword_self _ (by omega)]
    rw [ite_eq_right h1, qwordAt_setQword_ne _ (by omega) h1]
    by_cases h2 : a = 3 + 3 * c + 1
    · rw [ite_eq_left h2, h2, qwordAt_setQword_self _ (by omega)]
    rw [ite_eq_right h2, qwordAt_setQword_ne _ (by omega) h2]
    by_cases h3 : a = 3 + 3 * c
    · rw [ite_eq_left h3, h3, qwordAt_setQword_self _ (by omega)]
    · rw [ite_eq_right h3, qwordAt_setQword_ne _ (by omega) h3]
  have far : ∀ a, a ≠ 0 → (a < 3 + 3 * c ∨ 3 + 3 * c + 2 < a) →
      qwordAt (GoldilocksAsm.putTree B W c i) a = qwordAt W a := fun a h0 ha => by
    rw [q, ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  refine ⟨?_, ?_, ?_, ?_, fun j a hj k hk => ?_, fun j a hj => ?_⟩
  · rw [GoldilocksAsm.putTree, length_setQword _ (by omega), l3, l2, l1, hW]
  · rw [q, ite_eq_left rfl, List.length_append, List.length_singleton, hcc, BitVec.ofNat_add]
  · rw [far _ (by omega) (by omega)]; exact h.finalized
  · rw [far _ (by omega) (by omega)]; exact h.headCount
  · rcases getElem?_concat hj with ⟨hj, hlt⟩ | ⟨e, rfl⟩
    · rw [far _ (by omega) (by omega)]; exact h.tree j a hj k hk
    · rw [hcc] at e
      subst e
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [q, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), Nat.add_zero]
      · rw [q, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [q, ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [far _ (by omega) (by omega)]; exact h.heads j a hj

theorem FrameHolds.putHead (h : FrameHolds B W ts hs) (ht : ts.length ≤ blockCapacity)
    (hc : hs.length < blockCapacity) (i : Nat) :
    FrameHolds B (putHead B W hs.length i) ts (hs ++ [i]) := by
  have hb : frameBytes = 536 := rfl
  have hcap : blockCapacity = 16 := rfl
  have hW := h.size
  generalize hcc : hs.length = c at hc
  have l1 := length_setQword (B := W) (j := 51 + c) (qwordAt B (blockAt i)) (by omega)
  have far : ∀ a, a ≠ 2 → a ≠ 51 + c →
      qwordAt (GoldilocksAsm.putHead B W c i) a = qwordAt W a := fun a h0 ha => by
    rw [GoldilocksAsm.putHead, qwordAt_setQword_ne _ (by omega) h0,
      qwordAt_setQword_ne _ (by omega) ha]
  refine ⟨?_, ?_, ?_, ?_, fun j a hj k hk => ?_, fun j a hj => ?_⟩
  · rw [GoldilocksAsm.putHead, length_setQword _ (by omega), l1, hW]
  · rw [far _ (by omega) (by omega)]; exact h.treeCount
  · rw [far _ (by omega) (by omega)]; exact h.finalized
  · rw [GoldilocksAsm.putHead, qwordAt_setQword_self _ (by omega), List.length_append,
      List.length_singleton, hcc, BitVec.ofNat_add]
  · have hlt : j < ts.length := (List.getElem?_eq_some_iff.1 hj).1
    rw [far _ (by omega) (by omega)]; exact h.tree j a hj k hk
  · rcases getElem?_concat hj with ⟨hj, hlt⟩ | ⟨e, rfl⟩
    · rw [far _ (by omega) (by omega)]; exact h.heads j a hj
    · rw [hcc] at e
      subst e
      rw [GoldilocksAsm.putHead, qwordAt_setQword_ne _ (by omega) (by omega),
        qwordAt_setQword_self _ (by omega)]

end

/-! ## The frame output read back -/

/-- The indices of the blocks of the tree among the first `c` blocks, the newest first. -/
def treeIndices (B : List UInt8) (c : Nat) : List Nat := (List.range c).reverse.filter (inTree B)

/-- The indices of the viable heads among the first `c` blocks, the oldest first. -/
def headIndices (B : List UInt8) (c : Nat) : List Nat := (List.range c).filter (isHead B)

theorem treeIndices_succ (B : List UInt8) (c : Nat) :
    treeIndices B (c + 1) = (if inTree B c then [c] else []) ++ treeIndices B c := by
  unfold treeIndices
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.filter_cons]
  cases inTree B c <;> rfl

theorem headIndices_succ (B : List UInt8) (c : Nat) :
    headIndices B (c + 1) = headIndices B c ++ (if isHead B c then [c] else []) := by
  unfold headIndices
  rw [List.range_succ, List.filter_append]
  cases h : isHead B c <;> simp [h]

theorem length_treeIndices_le (B : List UInt8) (c : Nat) : (treeIndices B c).length ≤ c := by
  have := List.length_filter_le (inTree B) (List.range c).reverse
  rwa [List.length_reverse, List.length_range] at this

theorem length_headIndices_le (B : List UInt8) (c : Nat) : (headIndices B c).length ≤ c := by
  have := List.length_filter_le (isHead B) (List.range c)
  rwa [List.length_range] at this

private theorem map_range_eq {α : Type} (l : List Nat) (f : Nat → α) (g : Nat → α)
    (h : ∀ j i, l[j]? = some i → f j = g i) : (List.range l.length).map f = l.map g := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hj : j < l.length
  · rw [List.getElem?_range hj, List.getElem?_eq_getElem hj]
    exact congrArg some (h j _ (List.getElem?_eq_getElem hj))
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by omega)]
    rfl

/-- **The frame output read back**: when it holds the blocks of the tree and the viable heads of a
concrete state that satisfies the representation invariant, it stands for the frame
`toFrameExecutable` returns for the abstract value of the concrete state. -/
theorem absFrameOutput_eq {n : Nat} {B W : List UInt8} (hI : Inv n B)
    (h : FrameHolds B W (treeIndices B (blockCount B)) (headIndices B (blockCount B))) :
    absFrameOutput W = toFrameExecutable (absValue n B) := by
  have hc := hI.blockCount_le
  have hcap : blockCapacity = 16 := rfl
  have l1 := length_treeIndices_le B (blockCount B)
  have l2 := length_headIndices_le B (blockCount B)
  have hT : (absValue n B).tree = tree B := by
    unfold AbsValue.tree absValue tree
    rw [List.map_map]; rfl
  have hw : ParentsFirst (treeTo B (blockCount B)) := hI.parentsFirst
  have ha : ∀ a i, i < blockCount B →
      anc (tree B) a (blockRoot B i) = anc (treeTo B (i + 1)) a (blockRoot B i) := fun a i hi =>
    anc_treeTo_root B a i _ hi hw
  have e1 : (qwordAt W 0).toNat = (treeIndices B (blockCount B)).length := by
    rw [h.treeCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (qwordAt W 2).toNat = (headIndices B (blockCount B)).length := by
    rw [h.headCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold absFrameOutput toFrameExecutable
  rw [hT, e1, e2, h.finalized]
  congr 1
  · rw [map_range_eq _ _ (fun i => (blockRoot B i, blockParent B i)) fun j i hj => ?_]
    · have key : ∀ g, (tree B).filter g = ((List.range (blockCount B)).reverse.filter
          (g ∘ fun i => (blockRoot B i, blockParent B i))).map
            fun i => (blockRoot B i, blockParent B i) := fun g => by
        unfold tree
        rw [← List.map_reverse, List.filter_map]
      unfold treeIndices
      rw [key]
      refine congrArg _ (List.filter_congr fun i hi => ?_)
      have hi' := List.mem_range.1 (List.mem_reverse.1 hi)
      exact (ha _ i hi').symm
    · have t := h.tree j i hj
      have hf : frameItemQwords = 3 := rfl
      have t0 := t 0 (by omega)
      rw [Nat.add_zero, Nat.add_zero] at t0
      rw [hf, t0, t 1 (by omega), t 2 (by omega)]
      rfl
  · rw [map_range_eq _ _ (blockRoot B) fun j i hj => ?_]
    · unfold headIndices absValue
      rw [List.filter_map, List.map_map]
      refine congrArg _ (List.filter_congr fun i hi => ?_)
      have hi' := List.mem_range.1 hi
      show isHead B i = (anc (tree B) _ (blockRoot B i) &&
        viable (tree B) (rootJ B) (heightJ B) (heightMax B) (blockRoot B i) _)
      unfold viable
      rw [ha _ i hi', ha _ i hi']
      rfl
    · have hf : frameHeadsAt = 51 := rfl
      rw [hf, h.heads j i hj]; rfl

end GoldilocksAsm
