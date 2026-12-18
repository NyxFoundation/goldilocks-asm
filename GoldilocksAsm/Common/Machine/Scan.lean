module

public import GoldilocksAsm.Common.Machine.Steps

/-! # The search for the first item

The attestation duty of the FG looks five times for the first of some items with a given quadword (a
block, an item of the record, a root of a timeout) by the same six directives: they compare the
quadword of one item, jump out when it is the one, and else go on to the next item. `scan_exec` runs
this loop in any program that has it at an index `i`, whatever the size of the items, the register
that points to them and the register with the quadword looked for. Nothing in this file defines how
an instruction executes. -/

public section

namespace GoldilocksAsm

open Kraken (WellFormedLayout)
open Std.ExtHashMap

/-- A counter that stands at `c + 1` stands at `c` after `dec`, and is then 0 exactly when `c`
is. -/
theorem count_dec {x : BitVec 64} {c : Nat} (h : x.toNat = c + 1) :
    (x - 1#64).toNat = c ∧ (x - 1#64 = 0#64 ↔ c = 0) := by
  have hj : (x - 1#64).toNat = c := by
    have := x.isLt
    rw [BitVec.toNat_sub, h]
    simp only [show (1#64).toNat = 1 from rfl]
    omega
  refine ⟨hj, fun e => by rw [← hj, e]; rfl, fun e => BitVec.eq_of_toNat_eq (by rw [hj, e]; rfl)⟩

private theorem set_get (g : Reg64s) (a : Reg64) :
    (g.set64 .rax (g.get64 .rax)).set64 a (g.get64 a) = g := by
  cases a <;> rfl

private theorem set_turn (g : Reg64s) {a : Reg64} (ha : a ≠ .rax) (x y x' y' : BitVec 64) :
    (((g.set64 .rax x).set64 a y).set64 a y').set64 .rax x' = (g.set64 .rax x').set64 a y' := by
  cases a <;> first | rfl | exact absurd rfl ha

/-- **The search for the first item.** The `c` items of `d` quadwords from the quadword `x0` of the
bytes `X` at `p` are looked at in order; `a` points to the item and `rax` counts the items left. The
loop goes to `found` at the first item whose first quadword is the one in `k`, with `a` pointing to
it, and to the directive after the loop when there is none. Only `rax`, `a` and the x86-64 flags
change. -/
theorem scan_exec {P : Program} [WellFormedLayout P] {post : MachineState → Prop}
    {i found : Nat} {again foundLabel : String} {a k : Reg64} {stride : Int64}
    (h0 : P[i]? = some (.label again))
    (h1 : P[i + 1]? = some (ins (.cmp (.mem (at_ a 0)) (.reg (.low k .W64)))))
    (h2 : P[i + 1 + 1]? = some (ins (.jcc .z foundLabel)))
    (h3 : P[i + 1 + 1 + 1]? = some (ins (.add (.reg (.low a .W64)) (.imm (.int64 stride)))))
    (h4 : P[i + 1 + 1 + 1 + 1]? = some (ins (.dec (.reg (.low .rax .W64)))))
    (h5 : P[i + 1 + 1 + 1 + 1 + 1]? = some (ins (.jcc .nz again)))
    (hagain : P.findIdx? (·.isLabel again) = some i)
    (hfound : P.findIdx? (·.isLabel foundLabel) = some found)
    (ha : a ≠ .rax) (hk : k ≠ .rax) (hka : k ≠ a)
    {s : MachineData} {g : Reg64s} {f0 : StatusFlags} {m0 : Mem 64} {X : List UInt8}
    {p : BitVec 64} {R : Mem 64 → Prop}
    (x0 d c : Nat) (hstride : stride.toBitVec = BitVec.ofNat 64 (8 * d)) (hd : 1 ≤ d)
    (hX : 8 * (x0 + d * c) ≤ X.length) (hl : X.length ≤ 2 ^ 64)
    (hm : m0 =⋆ Eq (X.At p) ⋆ R) (hc : 1 ≤ c) (hax : (g.get64 .rax).toNat = c)
    (hp : g.get64 a = p + BitVec.ofNat 64 (8 * x0))
    (hF : ∀ m x f, m < c → (∀ j, j < m → qwordAt X (x0 + d * j) ≠ g.get64 k) →
      qwordAt X (x0 + d * m) = g.get64 k →
      Eventually (step1 P.toExecutable) post
        ⟨stateOf s ((g.set64 .rax x).set64 a (p + BitVec.ofNat 64 (8 * (x0 + d * m)))) f m0,
          P.toExecutable.addrOf found⟩)
    (hN : ∀ x y f, (∀ j, j < c → qwordAt X (x0 + d * j) ≠ g.get64 k) →
      Eventually (step1 P.toExecutable) post
        ⟨stateOf s ((g.set64 .rax x).set64 a y) f m0, P.toExecutable.addrOf (i + 6)⟩) :
    Eventually (step1 P.toExecutable) post ⟨stateOf s g f0 m0, P.toExecutable.addrOf i⟩ := by
  have key : ∀ r m, m + (r + 1) = c → ∀ x f, x.toNat = r + 1 →
      (∀ j, j < m → qwordAt X (x0 + d * j) ≠ g.get64 k) →
      Eventually (step1 P.toExecutable) post
        ⟨stateOf s ((g.set64 .rax x).set64 a (p + BitVec.ofNat 64 (8 * (x0 + d * m)))) f m0,
          P.toExecutable.addrOf i⟩ := by
    intro r
    induction r with
    | zero =>
      intro m hmc x f hx hlt
      have hb : d * m + d ≤ d * c := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d (by omega)
      have hak : ((g.set64 .rax x).set64 a
          (p + BitVec.ofNat 64 (8 * (x0 + d * m)))).get64 k = g.get64 k := by
        rw [get64_set64_ne _ _ hka, get64_set64_ne _ _ hk]
      refine label_step h0 (cmp_mem_step (x0 + d * m) h1 hm (by omega) hl ?_ hak
        fun f hz _ => jz_step found h2 hfound hz ?_ ?_)
      · rw [get64_set64_self]; exact BitVec.add_zero _
      · exact hF m x f (by omega) hlt
      · intro e
        refine add_const_step h3 (w := p + BitVec.ofNat 64 (8 * (x0 + d * (m + 1)))) ?_
          fun f => dec_step h4 (v := x - 1#64) ?_ fun f hz => ?_
        · rw [get64_set64_self, hstride, add_qwords, Nat.mul_succ, Nat.add_assoc]
        · rw [get64_set64_ne _ _ ha.symm, get64_set64_ne _ _ ha.symm, get64_set64_self]
        refine jnz_step i h5 hagain hz (fun h => absurd ((count_dec hx).2.2 rfl) h) fun _ => ?_
        · rw [set_turn _ ha]
          refine hN _ _ f fun j hj => ?_
          by_cases hjm : j < m
          · exact hlt j hjm
          · rw [show j = m by omega]; exact e
    | succ r ih =>
      intro m hmc x f hx hlt
      have hb : d * m + d ≤ d * c := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left d (by omega)
      have hak : ((g.set64 .rax x).set64 a
          (p + BitVec.ofNat 64 (8 * (x0 + d * m)))).get64 k = g.get64 k := by
        rw [get64_set64_ne _ _ hka, get64_set64_ne _ _ hk]
      refine label_step h0 (cmp_mem_step (x0 + d * m) h1 hm (by omega) hl ?_ hak
        fun f hz _ => jz_step found h2 hfound hz ?_ ?_)
      · rw [get64_set64_self]; exact BitVec.add_zero _
      · exact hF m x f (by omega) hlt
      · intro e
        refine add_const_step h3 (w := p + BitVec.ofNat 64 (8 * (x0 + d * (m + 1)))) ?_
          fun f => dec_step h4 (v := x - 1#64) ?_ fun f hz => ?_
        · rw [get64_set64_self, hstride, add_qwords, Nat.mul_succ, Nat.add_assoc]
        · rw [get64_set64_ne _ _ ha.symm, get64_set64_ne _ _ ha.symm, get64_set64_self]
        refine jnz_step i h5 hagain hz (fun _ => ?_)
          fun h => absurd ((count_dec hx).2.1 h) (Nat.succ_ne_zero r)
        rw [set_turn _ ha]
        refine ih (m + 1) (by omega) _ f (count_dec hx).1 fun j hj => ?_
        by_cases hjm : j < m
        · exact hlt j hjm
        · rw [show j = m by omega]; exact e
  obtain ⟨r, rfl⟩ : ∃ r, c = r + 1 := ⟨c - 1, by omega⟩
  have h := key r 0 (Nat.zero_add _) (g.get64 .rax) f0 hax
    fun j hj => absurd hj (Nat.not_lt_zero j)
  rw [Nat.mul_zero, Nat.add_zero, ← hp, set_get] at h
  exact h

end GoldilocksAsm
