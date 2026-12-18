module

public import GoldilocksAsm.Common.Ac.Call
public import GoldilocksAsm.Common.Ac.Subroutines.Blocks

/-! # The copy of quadwords

The execution of `.Lcopy` (`Common/Ac/Call.lean`) in kraken's semantics, in any program that has it,
from one sequence of bytes to another that does not overlap it. `Copied` says what the second one
holds after it. Nothing in this file defines how an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- The bytes `Y'` are `Y` with `n` quadwords, from `d` on, replaced by those of `X` from `a` on. -/
structure Copied (X Y Y' : List UInt8) (a d n : Nat) : Prop where
  length : Y'.length = Y.length
  copied : ∀ j, j < n → qwordAt Y' (d + j) = qwordAt X (a + j)
  rest : ∀ j, j < d ∨ d + n ≤ j → qwordAt Y' j = qwordAt Y j

/-- An index from a pointer that is itself at the quadword `a`. -/
private theorem addr_from {x y p : BitVec 64} {a i : Nat} (h : x = p + BitVec.ofNat 64 (8 * a))
    (hy : y = BitVec.ofNat 64 i) :
    x + y * 8#64 + (0 : Int64).toBitVec = p + BitVec.ofNat 64 (8 * (a + i)) :=
  (addr_index (b := 0) rfl hy rfl).trans (by rw [h, Nat.zero_add, add_qwords])

/-- The third of three things in memory, first. -/
theorem third_first (A B C X : Mem 64 → Prop) : (A ⋆ (B ⋆ (C ⋆ X))) = C ⋆ (A ⋆ (B ⋆ X)) := by
  rw [sep_comm_l B, sep_comm_l A]

section
variable {P : Program} [WellFormedLayout P] {post : MachineState → Prop} {b : Nat}
  {s : MachineData} {f : StatusFlags} {x y w : BitVec 64} {R : Mem 64 → Prop} {g : Reg64s}
  {m : Mem 64} {X Y S : List UInt8} {k a d n : Nat} {ra : Int64}

local notation "exe" => Kraken.Program.toExecutable P
local notation "Runs" => Eventually (step1 exe) post

/-- **`.Lcopy`**: `n` quadwords go from the quadword `a` of `X` to the quadword `d` of `Y`. -/
theorem copy_exec (hQ : HasAt P quadwordCopy b)
    (hm : m =⋆ Eq (X.At x) ⋆ (Eq (Y.At y) ⋆ (Eq (S.At w) ⋆ R))) (hX : X.length ≤ 2 ^ 64)
    (hY : Y.length ≤ 2 ^ 64) (hS : S.length ≤ 2 ^ 64)
    (h8 : g.get64 .r8 = x + BitVec.ofNat 64 (8 * a))
    (h9 : g.get64 .r9 = y + BitVec.ofNat 64 (8 * d)) (hcx : g.get64 .rcx = BitVec.ofNat 64 n)
    (ha : 8 * (a + n) ≤ X.length) (hd : 8 * (d + n) ≤ Y.length)
    (hsp : g.get64 .rsp = w + BitVec.ofNat 64 (8 * k)) (hk : 8 * (k + 1) ≤ S.length)
    (hra : qwordAt S k = ra.toBitVec)
    (done : ∀ g' f' m' Y', Keeps [.rax, .rcx, .rsp] g g' →
      g'.get64 .rsp = w + BitVec.ofNat 64 (8 * (k + 1)) →
      (m' =⋆ Eq (X.At x) ⋆ (Eq (Y'.At y) ⋆ (Eq (S.At w) ⋆ R))) → Copied X Y Y' a d n →
      Runs ⟨stateOf s g' f' m', ra⟩) :
    Runs ⟨stateOf s g f m, (exe).addrOf b⟩ := by
  have loop : ∀ j g' f' m' Y', j ≤ n → Keeps [.rax, .rcx] g g' →
      g'.get64 .rcx = BitVec.ofNat 64 j →
      (m' =⋆ Eq (X.At x) ⋆ (Eq (Y'.At y) ⋆ (Eq (S.At w) ⋆ R))) → Y'.length = Y.length →
      (∀ i, j ≤ i → i < n → qwordAt Y' (d + i) = qwordAt X (a + i)) →
      (∀ i, i < d + j ∨ d + n ≤ i → qwordAt Y' i = qwordAt Y i) →
      Runs ⟨stateOf s g' f' m', (exe).addrOf b⟩ := by
    intro j
    induction j with
    | zero =>
      intro g' f' m' Y' _ hg hcx' hm' hl hc hr
      refine label_step (hQ.code 0 _ rfl) (test_step (hQ.code 1 _ rfl) hcx' fun f hz =>
        jz_step _ (hQ.code 2 _ rfl) (hQ.label _ 7 rfl) hz (fun _ => ?_) fun h => absurd rfl h)
      have hm2 := hm'
      rw [third_first] at hm2
      refine label_step (hQ.code 7 _ rfl) (return_step (hQ.code 8 _ rfl) hm2 (by omega) hS
        ((hg .rsp (by decide)).trans hsp) hra ?_)
      exact done _ _ _ Y' ((hg.mono (by decide)).set (by decide) _) (get64_set64_self _ _ _) hm'
        ⟨hl, fun i hi => hc i (Nat.zero_le i) hi, hr⟩
    | succ j ih =>
      intro g' f' m' Y' hj hg hcx' hm' hl hc hr
      refine label_step (hQ.code 0 _ rfl) (test_step (hQ.code 1 _ rfl) hcx' fun f hz =>
        jz_step _ (hQ.code 2 _ rfl) (hQ.label _ 7 rfl) hz (fun e => ?_) fun _ => ?_)
      · have := congrArg BitVec.toNat e
        rw [toNat_small (by omega)] at this
        exact absurd this (Nat.succ_ne_zero j)
      refine dec_step (hQ.code 3 _ rfl) (v := BitVec.ofNat 64 j)
        (by rw [hcx', ← ofNat_succ j]; exact BitVec.add_sub_cancel _ _) fun f _ => ?_
      refine mov_step (hQ.code 4 _ rfl) (v := qwordAt X (a + j)) (reads_index (a + j) hm' (by omega)
        hX (addr_from ((get64_set64_ne _ _ (by decide)).trans ((hg .r8 (by decide)).trans h8))
          (get64_set64_self _ _ _)) rfl) ?_
      refine store_index_step (d + j) (hQ.code 5 _ rfl) (swap hm') (by omega) (by omega)
        (addr_from ((get64_set64_ne _ _ (by decide)).trans ((get64_set64_ne _ _ (by decide)).trans
          ((hg .r9 (by decide)).trans h9)))
          ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)))
        (get64_set64_self _ _ _) fun m2 hm2 => jump_step _ (hQ.code 6 _ rfl) (hQ.label _ 0 rfl) ?_
      refine ih _ _ _ _ (by omega) ((hg.set (by decide) _).set (by decide) _)
        ((get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)) (swap hm2)
        ((length_setQword _ (by omega)).trans hl) (fun i h1 h2 => ?_) fun i hi => ?_
      · by_cases e : i = j
        · rw [e]; exact qwordAt_setQword_self _ (by omega)
        · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hc i (by omega) h2
      · rw [qwordAt_setQword_ne _ (by omega) (by omega)]; exact hr i (by omega)
  exact loop n _ _ _ Y (Nat.le_refl n) (Keeps.refl _ g) hcx hm rfl
    (fun i h1 h2 => absurd h2 (Nat.not_lt.2 h1)) fun _ _ => rfl

end

end GoldilocksAsm
