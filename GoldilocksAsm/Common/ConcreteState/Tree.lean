module

public import GoldilocksAsm.OnBlock.Executable

/-! # The tree of a concrete state, block by block

The procedures decide ancestry (`anc`, `OnBlock/Executable.lean`) by a walk over the blocks of a
concrete state, from a block to the oldest. This file gives the tree of the first blocks of a
concrete state (`treeTo`), one step of the walk on the quadwords of a block (`anc_treeTo_succ`), and
what the representation invariant says about it: no two blocks have the same root (`blockRoot_inj`),
so the walk for a block can start at the block itself (`anc_treeTo_root`). Nothing here depends on
the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-! ## The walk up the tree -/

/-- The tree of the first `k` blocks of a concrete state, the newest first. -/
def treeTo (B : List UInt8) (k : Nat) : List (Nat × Option Nat) :=
  ((List.range k).map fun i => (blockRoot B i, blockParent B i)).reverse

/-- The tree of all the blocks of a concrete state is its tree. -/
theorem treeTo_blockCount (B : List UInt8) : treeTo B (blockCount B) = tree B := rfl

theorem treeTo_succ (B : List UInt8) (k : Nat) :
    treeTo B (k + 1) = (blockRoot B k, blockParent B k) :: treeTo B k := by
  simp only [treeTo, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

/-- **One step of the walk**: ancestry in the tree of the first `k + 1` blocks, as the walk
decides it on the quadwords of the block at index `k`. When that block does not have the root `b`
the walk goes on with `b`. When it has, `a` is an ancestor if `b` is `a`; it is not if the block
has no parent; and otherwise the walk goes on with the parent of the block. -/
theorem anc_treeTo_succ (B : List UInt8) (k : Nat) (a b : BitVec 64) :
    anc (treeTo B (k + 1)) a.toNat b.toNat =
      if qwordAt B (blockAt k) = b then
        (if b = a then true
         else if qwordAt B (blockAt k + 1) = 0#64 then false
         else anc (treeTo B k) a.toNat (qwordAt B (blockAt k + 2)).toNat)
      else anc (treeTo B k) a.toNat b.toNat := by
  rw [treeTo_succ, anc_cons]
  unfold blockRoot blockParent
  by_cases h : qwordAt B (blockAt k) = b
  · have h' : b.toNat = (qwordAt B (blockAt k)).toNat := by rw [h]
    rw [ite_eq_left h', ite_eq_left h]
    by_cases e : b = a
    · have e' : a.toNat = b.toNat := by rw [e]
      simp only [e, decide_true, Bool.true_or, ↓reduceIte]
    · have e' : ¬ a.toNat = b.toNat := fun x => e (BitVec.eq_of_toNat_eq x.symm)
      rw [ite_eq_right e]
      by_cases z : qwordAt B (blockAt k + 1) = 0#64
      · simp only [z, ↓reduceIte, e', decide_false, Bool.false_or]
      · simp only [z, ↓reduceIte, e', decide_false, Bool.false_or]
  · have h' : ¬ b.toNat = (qwordAt B (blockAt k)).toNat := fun x => h (BitVec.eq_of_toNat_eq x.symm)
    rw [ite_eq_right h', ite_eq_right h]

/-! ## The roots of the blocks -/

/-- The roots of the first `k` blocks are in the tree of the first `k` blocks. -/
theorem mem_treeTo (B : List UInt8) {k i : Nat} (hi : i < k) :
    blockRoot B i ∈ (treeTo B k).map Prod.fst := by
  simp only [treeTo, List.map_reverse, List.map_map, List.mem_reverse, List.mem_map,
    List.mem_range, Function.comp_apply]
  exact ⟨i, hi, rfl⟩

/-- No two of the first `k` blocks have the same root. -/
theorem blockRoot_inj (B : List UInt8) :
    ∀ k, ParentsFirst (treeTo B k) → ∀ i j, i < k → j < k → blockRoot B i = blockRoot B j → i = j
  | 0, _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, hw, i, j, hi, hj, e => by
    rw [treeTo_succ] at hw
    obtain ⟨hnew, -, hw'⟩ := hw
    by_cases hik : i = k
    · by_cases hjk : j = k
      · omega
      · have h := mem_treeTo B (show j < k by omega)
        rw [← e, hik] at h
        exact absurd h hnew
    · by_cases hjk : j = k
      · have h := mem_treeTo B (show i < k by omega)
        rw [e, hjk] at h
        exact absurd h hnew
      · exact blockRoot_inj B k hw' i j (by omega) (by omega) e

/-- **The walk for a block can start at the block itself**: in the tree of the first `k` blocks, the
ancestors of the block at index `i` are those it has in the tree of the blocks up to it. -/
theorem anc_treeTo_root (B : List UInt8) (a i : Nat) :
    ∀ k, i < k → ParentsFirst (treeTo B k) →
      anc (treeTo B k) a (blockRoot B i) = anc (treeTo B (i + 1)) a (blockRoot B i)
  | 0, hi, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, hi, hw => by
    by_cases h : i = k
    · rw [h]
    · have hne : ¬ blockRoot B i = blockRoot B k := fun e =>
        h (blockRoot_inj B (k + 1) hw i k hi (Nat.lt_succ_self k) e)
      rw [treeTo_succ B k] at hw
      rw [treeTo_succ B k, anc_cons, ite_eq_right hne]
      exact anc_treeTo_root B a i k (by omega) hw.2.2

end GoldilocksAsm
