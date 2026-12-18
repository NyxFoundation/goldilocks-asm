module

public import GoldilocksAsm.OnBlock.Correctness.ReadBack.Chain
public import GoldilocksAsm.OnBlock.ExecutableSpec

/-! # The abstract value of the concrete state after a block is accepted

`OnBlock/Correctness/ReadBack/ConcreteState.lean` and `OnBlock/Correctness/ReadBack/Chain.lean` read
back the parts of the concrete state the block procedure leaves when it accepts. This file puts them
together: the abstract value of the concrete state is the value the function `onBlockExecutable` of
`OnBlock/Executable.lean` returns, from the abstract value of the concrete state before and the
abstract value of the block argument (`onBlockExecutable_acceptedState`). With
`onBlockExecutable_spec` this ties the accepted concrete state to `Store.onBlock`. Nothing here
depends on the machine. -/

@[expose] public section

namespace GoldilocksAsm

open Consensus.Goldilocks

/-- The first element of a list of values at the indices below `k` that passes a test is the one at
the index `i`, when it passes and none before it does. -/
theorem find?_map_range {α : Type} (f : Nat → α) (p : α → Bool) {i : Nat} (hp : p (f i) = true)
    (hu : ∀ j, j < i → p (f j) = false) :
    ∀ k, i < k → ((List.range k).map f).find? p = some (f i)
  | 0, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, hi => by
    rw [List.range_succ, List.map_append, List.find?_append]
    by_cases hik : i < k
    · rw [find?_map_range f p hp hu k hik]; rfl
    · have e : i = k := by omega
      subst e
      have hn : ((List.range i).map f).find? p = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        rw [hu j (List.mem_range.1 hj)]
        exact Bool.false_ne_true
      rw [hn]
      simp only [List.map_cons, List.map_nil, List.find?_cons, hp, Option.none_or]

/-- **The abstract value of the concrete state after a block is accepted is the value
`onBlockExecutable` returns.** For a concrete state that satisfies the representation invariant and
a block argument the procedure accepts, whose abstract value is `a`: the function accepts on the
abstract value of the concrete state and `a`, and the value it returns is the abstract value of the
concrete state the procedure leaves. -/
theorem onBlockExecutable_acceptedState (P : Params) {A B : List UInt8} {i : Nat} {a : BlockArg P.n}
    (hN : P.n ≤ validatorLimit) (hB : B.length = stateBytes) (hI : Inv P.n B)
    (h : Accepts P.n A B i) (hd : absArg P.n A = some a) :
    onBlockExecutable P (absValue P.n B) (some a) =
      some (absValue P.n (acceptedState P.n P.δt A B i)) := by
  have hi : i < blockCount B := h.2.2.1.1
  have hc : blockCount B < blockCapacity := h.1.2.2.2.1
  have h3 : blockCapacity = 16 := rfl
  obtain ⟨hs, hh⟩ := hI.chains i hi
  obtain ⟨σ, c1, c2, -, -⟩ := chainStep_acceptedState P hN hB hI.attCount_le h hd hs
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ hh) (by omega))
  obtain ⟨a1, -, -⟩ := atts_acceptedState (δt := P.δt) hN hB hI h hd
  have eb := blocks_acceptedState (δt := P.δt) hN hB hI.attCount_le h
  have et := tree_acceptedState (δt := P.δt) hN hB hI.attCount_le h
  obtain ⟨em, ej, ef⟩ := caches_acceptedState (δt := P.δt) hN hB hI.attCount_le h
  obtain ⟨hroot, hparent, -, -, -⟩ := absArg_eq_some hd
  have hpar : a.parent = some (qwordAt A 2).toNat := by
    rw [hparent, argParent, ite_eq_right h.1.2.2.1]
  have hlen : a.atts.length ≤ blockAttCapacity := by
    rw [length_atts_of_absArg hd]; exact Nat.min_le_right _ _
  have hroom : (addList a.atts (atts P.n B)).length ≤ attCapacity :=
    (room_iff hI hd h.1.1).1 h.2.2.2.2.2
  have hfresh : a.root ∉ (tree B).map Prod.fst := by
    rw [hroot]; exact (rootFresh_iff A B).1 h.2.1
  have hfind : (absValue P.n B).blocks.find? (fun e => decide (e.1 = (qwordAt A 2).toNat)) =
      some (blockRoot B i, blockParent B i, blockChain P.n B i) :=
    find?_map_range (fun k => (blockRoot B k, blockParent B k, blockChain P.n B k)) _
      (by
        show decide ((qwordAt B (blockAt i)).toNat = (qwordAt A 2).toNat) = true
        rw [h.2.2.1.2]; exact decide_eq_true rfl)
      (fun j hj => by
        refine decide_eq_false fun e => ?_
        have hj' : ParentFound A B j := ⟨by omega, BitVec.eq_of_toNat_eq e⟩
        have := parentFound_unique hI.parentsFirst hj' h.2.2.1
        omega) _ hi
  rw [c2] at eb em ej ef
  rw [et, ← hroot] at ej ef
  have ej1 := congrArg Prod.fst ej
  have ej2 := congrArg Prod.snd ej
  simp only at ej1 ej2
  have hX : absValue P.n (acceptedState P.n P.δt A B i) =
      ⟨atts P.n (acceptedState P.n P.δt A B i),
        (absValue P.n (acceptedState P.n P.δt A B i)).blocks,
        rootF (acceptedState P.n P.δt A B i), rootJ (acceptedState P.n P.δt A B i),
        heightJ (acceptedState P.n P.δt A B i), heightMax (acceptedState P.n P.δt A B i)⟩ := rfl
  rw [hX, ef, ej1, ej2, em, eb, a1, ← hroot]
  obtain ⟨r, p, s, pr, l⟩ := a
  subst hpar
  have k1 : ¬ (blockCapacity ≤ (absValue P.n B).blocks.length ∨ blockAttCapacity < l.length ∨
      attCapacity < (addList l (absValue P.n B).atts).length) := by
    rw [length_absValue]
    rintro (k | k | k)
    · omega
    · exact absurd hlen (Nat.not_le.2 k)
    · exact absurd hroom (Nat.not_le.2 k)
  have k3 : anc (tree B) (absValue P.n B).F (qwordAt A 2).toNat = true := h.2.2.2.1
  simp only [onBlockExecutable, k1, hfind, c1, ↓reduceIte, tree_absValue]
  rw [ite_eq_right hfresh, ite_eq_left k3]
  rfl

/-! ## When the function rejects -/

/-- What `onBlockExecutable` has checked when it accepts. -/
theorem onBlockExecutable_some {P : Params} {v v' : AbsValue P.n} {a : BlockArg P.n}
    (h : onBlockExecutable P v (some a) = some v') :
    ∃ pr e σ, a.parent = some pr ∧
      ¬ (blockCapacity ≤ v.blocks.length ∨ blockAttCapacity < a.atts.length ∨
        attCapacity < (addList a.atts v.atts).length) ∧
      a.root ∉ v.tree.map Prod.fst ∧
      v.blocks.find? (fun e => decide (e.1 = pr)) = some e ∧ anc v.tree v.F pr = true ∧
      chainStep P e.2.2 ⟨a.root, a.slot, a.proposer, a.atts⟩ = some σ := by
  obtain ⟨r, p, s, pr, l⟩ := a
  cases p with
  | none => exact absurd h (by simp [onBlockExecutable])
  | some q =>
    simp only [onBlockExecutable] at h
    split at h
    · exact absurd h (by simp)
    · next k1 =>
      split at h
      · exact absurd h (by simp)
      · next k2 =>
        split at h
        · exact absurd h (by simp)
        · next e hf =>
          split at h
          · next k3 =>
            split at h
            · exact absurd h (by simp)
            · next σ hσ => exact ⟨q, e, σ, rfl, k1, k2, hf, k3, hσ⟩
          · exact absurd h (by simp)

/-- **When the function accepts, so does the procedure.** For a concrete state that satisfies the
representation invariant and a block argument whose abstract value is `a` and that carries no more
attestations than `blockAttCapacity`: if `onBlockExecutable` accepts, every step of the procedure
that decides passes, at some block of the concrete state. -/
theorem accepts_of_onBlockValue (P : Params) {A B : List UInt8} {a : BlockArg P.n}
    {v' : AbsValue P.n} (hI : Inv P.n B) (hd : absArg P.n A = some a)
    (hc : argCount A ≤ blockAttCapacity)
    (h : onBlockExecutable P (absValue P.n B) (some a) = some v') : ∃ i, Accepts P.n A B i := by
  obtain ⟨pr, e, σ, hp, k1, k2, hf, k3, hσ⟩ := onBlockExecutable_some h
  obtain ⟨hroot, hparent, hslot, -, hF⟩ := absArg_eq_some hd
  rw [length_absValue] at k1
  rw [tree_absValue] at k2 k3
  have hq : qwordAt A 1 ≠ 0#64 := fun hq => by
    rw [hparent, argParent, ite_eq_left hq] at hp
    exact absurd hp (by simp)
  have hpr : pr = (qwordAt A 2).toNat := by
    rw [hparent, argParent, ite_eq_right hq] at hp
    exact (Option.some.inj hp).symm
  subst hpr
  have hchk : ArgChecked P.n A B := by
    refine Classical.byContradiction fun hn => ?_
    rcases (not_argChecked_iff A B).1 hn with x | x | x | x
    · omega
    · rw [hd] at x; exact absurd x (by simp)
    · rw [argParent, ite_eq_right hq] at x; exact absurd x (by simp)
    · exact k1 (.inl x)
  have hroom : Room A B :=
    (room_iff hI hd hc).2 (Nat.le_of_not_lt fun x => k1 (.inr (.inr x)))
  have hfresh : RootFresh A B := (rootFresh_iff A B).2 (by rw [← hroot]; exact k2)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
  have hi' : i < blockCount B := List.mem_range.1 hi
  have hdec : decide (blockRoot B i = (qwordAt A 2).toNat) = true :=
    List.find?_some (p := fun e : Nat × Option Nat × FG.ChainState P.n =>
      decide (e.1 = (qwordAt A 2).toNat)) hf
  have hfound : ParentFound A B i := ⟨hi', BitVec.eq_of_toNat_eq (of_decide_eq_true hdec)⟩
  refine ⟨i, hchk, hfresh, hfound, k3, ?_, hroom⟩
  -- the assertions of the state transition held
  have hst : (blockChain P.n B i).s < a.slot ∧
      ∀ x ∈ a.atts, x.WellFormed ∧ (blockChain P.n B i).validAtt x := by
    refine Classical.byContradiction fun hn => ?_
    have : chainStep P (blockChain P.n B i) ⟨a.root, a.slot, a.proposer, a.atts⟩ = none :=
      ite_eq_right hn
    rw [this] at hσ
    exact absurd hσ (by simp)
  have hlen : a.atts.length = argCount A := by rw [length_atts_of_absArg hd]; omega
  have hlen' : (argItems A).length = argCount A := by rw [hF.length_eq, hlen]
  refine ⟨by rw [← argSlot, ← hslot]; exact hst.1, fun k hk => ?_⟩
  have hg := hF.get (i := k) (by omega) (by omega)
  have hg' : absItem? P.n (argItem A k) = some (a.atts[k]'(by omega)) := by
    simpa only [argItems, List.get_eq_getElem, List.getElem_map, List.getElem_range] using hg
  exact (attAsserted_iff A B (blockAt i + 3) k hg').2 (hst.2 _ (List.getElem_mem _))

/-- **When the procedure rejects, so does the function.** -/
theorem onBlockExecutable_rejects (P : Params) {A B : List UInt8} {a : BlockArg P.n}
    (hI : Inv P.n B) (hd : absArg P.n A = some a) (hc : argCount A ≤ blockAttCapacity)
    (h : Rejects P.n A B) : onBlockExecutable P (absValue P.n B) (some a) = none := by
  cases hv : onBlockExecutable P (absValue P.n B) (some a) with
  | none => rfl
  | some v' =>
    exact absurd (accepts_of_onBlockValue P hI hd hc hv) ((rejects_iff hI.parentsFirst).1 h)

end GoldilocksAsm
