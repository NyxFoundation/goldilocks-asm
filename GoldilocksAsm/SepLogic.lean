import GoldilocksAsm.Machine

/-! # Separation logic (on top of the hand-written semantics)

Same shape as evm-asm (the approach of Kennedy et al.): registers, the flag, memory bytes and the
program counter are treated as separable resources. An assertion is a predicate on a "partial
state", and `P ** Q` holds when the partial state splits into two disjoint parts satisfying `P` and
`Q`. A specification `triple` pairs a condition `P` on the machine state before execution with a
condition `Q` after it, and quantifies over the frame `R` inside its definition. -/

namespace GoldilocksAsm

/-- Locations of resources. -/
inductive Loc where
  | reg (r : Reg)
  | sf
  | mem (a : Word)
  | pc
  deriving DecidableEq

/-- Values of resources. -/
inductive Val where
  | word (w : Word)
  | flag (b : Option Bool)
  | byte (b : BitVec 8)
  deriving DecidableEq

/-- The value at location `l` in a machine state. -/
def State.read (s : State) : Loc → Val
  | .reg r => .word (s.regs r)
  | .sf => .flag s.sf
  | .mem a => .byte (s.mem a)
  | .pc => .word s.pc

/-- A partial state: the locations it owns and their values. -/
abbrev PState := Loc → Option Val

namespace PState

/-- Two partial states own no common location. -/
def Disjoint (h1 h2 : PState) : Prop := ∀ l, h1 l = none ∨ h2 l = none

/-- The union of two partial states (the left one wins on overlap). -/
def union (h1 h2 : PState) : PState := fun l =>
  match h1 l with
  | some v => some v
  | none => h2 l

/-- The partial state owning only the location `l`. -/
def single (l : Loc) (v : Val) : PState := fun l' => if l' = l then some v else none

/-- The partial state with location `l` given up. -/
def erase (l : Loc) (h : PState) : PState := fun l' => if l' = l then none else h l'

/-- A partial state agrees with a machine state. -/
def Compat (h : PState) (s : State) : Prop := ∀ l v, h l = some v → s.read l = v

end PState

/-- Assertions: predicates on partial states. -/
def Assertion := PState → Prop

/-- An assertion holds for a machine state: it holds for some partial state agreeing with it. -/
def Assertion.holdsFor (P : Assertion) (s : State) : Prop := ∃ h : PState, h.Compat s ∧ P h

/-- An assertion does not own the program counter. -/
def Assertion.pcFree (P : Assertion) : Prop := ∀ h, P h → h .pc = none

/-- The value at location `l` is `v`. -/
def pt (l : Loc) (v : Val) : Assertion := fun h => h = PState.single l v

/-- Separating conjunction. -/
def sepConj (P Q : Assertion) : Assertion :=
  fun h => ∃ h1 h2, h1.Disjoint h2 ∧ h1.union h2 = h ∧ P h1 ∧ Q h2

@[inherit_doc] infixr:35 " ** " => sepConj

/-- Register `r` has value `v`. -/
def regIs (r : Reg) (v : Word) : Assertion := pt (.reg r) (.word v)

@[inherit_doc] notation:50 r " ↦ᵣ " v => regIs r v

/-- The sign flag SF has value `b` (`none` means undefined). -/
def sfIs (b : Option Bool) : Assertion := pt .sf (.flag b)

/-- The `i`-th byte of the word `v`, counting from the least significant. -/
def byteAt (v : Word) (i : Word) : BitVec 8 := (v >>> (8 * i.toNat)).setWidth 8

/-- The 8 bytes from address `a` are the little-endian representation of the word `v`. -/
def memQ (a : Word) (v : Word) : Assertion := fun h =>
  h = fun l =>
    match l with
    | .mem x => if x - a < 8#64 then some (.byte (byteAt v (x - a))) else none
    | _ => none

@[inherit_doc] notation:50 a " ↦q " v => memQ a v

/-- A code requirement: a list of addresses and the instructions expected there. -/
abbrev CodeReq := List (Word × Instr)

/-- The code of a machine state satisfies a requirement. -/
def CodeReq.SatisfiedBy (cr : CodeReq) (s : State) : Prop :=
  ∀ a i, (a, i) ∈ cr → s.code a = some i

/-- The code requirement for the instruction list `prog` laid out contiguously from `base`. -/
def codeAt (base : Word) : List Instr → CodeReq
  | [] => []
  | i :: rest => (base, i) :: codeAt (base + i.size) rest

/-- Specifications (same shape as evm-asm's `cpsTripleWithin`).

Starting from a state with `pc = entry`, the code `cr`, and `P` (plus an arbitrary frame `R`),
execution reaches, within `n` instructions, a state with `pc = exit_` satisfying `Q` (plus the same
frame `R`). `stepN k s = some s'` includes that `k` instructions run to completion without a
divide error or the like. -/
def triple (n : Nat) (entry exit_ : Word) (cr : CodeReq) (P Q : Assertion) : Prop :=
  ∀ (R : Assertion), R.pcFree → ∀ s, cr.SatisfiedBy s → (P ** R).holdsFor s → s.pc = entry →
    ∃ k, k ≤ n ∧ ∃ s', stepN k s = some s' ∧ s'.pc = exit_ ∧ (Q ** R).holdsFor s'

/-! ## Lemmas -/

theorem sepConj_assoc (P Q R : Assertion) : ((P ** Q) ** R) = (P ** (Q ** R)) := by
  funext h
  apply propext
  constructor
  · rintro ⟨h12, h3, d, e, ⟨h1, h2, d12, e12, p, q⟩, r⟩
    subst e12
    refine ⟨h1, h2.union h3, ?_, ?_, p, h2, h3, ?_, rfl, q, r⟩
    · intro l
      have a := d l; have b := d12 l
      simp only [PState.union] at a ⊢
      cases h1l : h1 l <;> cases h2l : h2 l <;> simp_all
    · rw [← e]; funext l
      simp only [PState.union]
      cases h1l : h1 l <;> simp
    · intro l
      have a := d l; have b := d12 l
      simp only [PState.union] at a
      cases h1l : h1 l <;> cases h2l : h2 l <;> simp_all
  · rintro ⟨h1, h23, d, e, p, ⟨h2, h3, d23, e23, q, r⟩⟩
    subst e23
    refine ⟨h1.union h2, h3, ?_, ?_, ⟨h1, h2, ?_, rfl, p, q⟩, r⟩
    · intro l
      have a := d l; have b := d23 l
      simp only [PState.union] at a ⊢
      cases h1l : h1 l <;> cases h2l : h2 l <;> simp_all
    · rw [← e]; funext l
      simp only [PState.union]
      cases h1l : h1 l <;> simp
    · intro l
      have a := d l; have b := d23 l
      simp only [PState.union] at a
      cases h1l : h1 l <;> cases h2l : h2 l <;> simp_all

/-- When the head is an assertion about a single location, a separating conjunction splits into
"the value at that location" and "the rest". -/
theorem sepConj_pt (l : Loc) (v : Val) (Q : Assertion) (h : PState) :
    (pt l v ** Q) h ↔ h l = some v ∧ Q (PState.erase l h) := by
  constructor
  · rintro ⟨h1, h2, d, e, p, q⟩
    have p' : h1 = PState.single l v := p
    subst p'; subst e
    have hl : h2 l = none := by
      have := d l
      simpa [PState.single] using this
    refine ⟨by simp [PState.union, PState.single], ?_⟩
    have : PState.erase l ((PState.single l v).union h2) = h2 := by
      funext l'
      by_cases hl' : l' = l
      · subst hl'; simp [PState.erase, hl]
      · simp [PState.erase, PState.union, PState.single, hl']
    rw [this]; exact q
  · rintro ⟨hl, q⟩
    refine ⟨PState.single l v, PState.erase l h, ?_, ?_, rfl, q⟩
    · intro l'
      by_cases hl' : l' = l
      · right; simp [PState.erase, hl']
      · left; simp [PState.single, hl']
    · funext l'
      by_cases hl' : l' = l
      · subst hl'; simp [PState.union, PState.single, hl]
      · simp [PState.union, PState.single, PState.erase, hl']

theorem holdsFor_sepConj_left {P Q : Assertion} {s : State} (h : (P ** Q).holdsFor s) :
    P.holdsFor s := by
  obtain ⟨_, hc, h1, h2, _, e, p, _⟩ := h
  subst e
  refine ⟨h1, ?_, p⟩
  intro l v hv
  exact hc l v (by simp [PState.union, hv])

theorem holdsFor_sepConj_right {P Q : Assertion} {s : State} (h : (P ** Q).holdsFor s) :
    Q.holdsFor s := by
  obtain ⟨_, hc, h1, h2, d, e, _, q⟩ := h
  subst e
  refine ⟨h2, ?_, q⟩
  intro l v hv
  have h1l : h1 l = none := by
    cases d l with
    | inl h => exact h
    | inr h => rw [h] at hv; cases hv
  exact hc l v (by simp [PState.union, h1l, hv])

theorem holdsFor_pt {l : Loc} {v : Val} {s : State} (h : (pt l v).holdsFor s) : s.read l = v := by
  obtain ⟨_, hc, p⟩ := h
  have p' : _ = PState.single l v := p
  subst p'
  exact hc l v (by simp [PState.single])

theorem holdsFor_regIs {r : Reg} {v : Word} {s : State} (h : (r ↦ᵣ v).holdsFor s) :
    s.regs r = v := by
  have := holdsFor_pt h
  simpa [State.read] using this

theorem add_sub_cancel_left' (a k : Word) : a + k - a = k := by bv_omega

/-- Splitting a word into 8 bytes and reassembling them gives back the word. -/
theorem bytes_concat (v : Word) :
    (BitVec.setWidth 8 (v >>> 56) ++ BitVec.setWidth 8 (v >>> 48) ++ BitVec.setWidth 8 (v >>> 40)
      ++ BitVec.setWidth 8 (v >>> 32) ++ BitVec.setWidth 8 (v >>> 24)
      ++ BitVec.setWidth 8 (v >>> 16) ++ BitVec.setWidth 8 (v >>> 8)
      ++ BitVec.setWidth 8 v : BitVec 64) = v := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals (rw [← BitVec.getLsbD_eq_getElem]; try (congr 1; omega))

/-- If `memQ` holds, reading 8 bytes from that address yields that word. -/
theorem holdsFor_memQ {a v : Word} {s : State} (h : (a ↦q v).holdsFor s) :
    read64 s.mem a = v := by
  obtain ⟨hp, hc, p⟩ := h
  have p' : hp = _ := p
  subst p'
  have key : ∀ k : Word, k < 8#64 → s.mem (a + k) = byteAt v k := by
    intro k hk
    have := hc (.mem (a + k)) (.byte (byteAt v k)) (by simp [add_sub_cancel_left', hk])
    simpa [State.read] using this
  have k0 : s.mem a = byteAt v 0 := by simpa using key 0 (by decide)
  unfold read64
  rw [key 7 (by decide), key 6 (by decide), key 5 (by decide), key 4 (by decide),
    key 3 (by decide), key 2 (by decide), key 1 (by decide), k0]
  simpa [byteAt] using bytes_concat v

theorem pcFree_pt {l : Loc} {v : Val} (hl : l ≠ .pc) : (pt l v).pcFree := by
  intro h p
  have p' : h = PState.single l v := p
  subst p'
  simp [PState.single, Ne.symm hl]

theorem pcFree_regIs (r : Reg) (v : Word) : (r ↦ᵣ v).pcFree := pcFree_pt (by simp)

theorem pcFree_sfIs (b : Option Bool) : (sfIs b).pcFree := pcFree_pt (by simp)

theorem pcFree_memQ (a v : Word) : (a ↦q v).pcFree := by
  intro h p
  have p' : h = _ := p
  subst p'
  rfl

theorem pcFree_sepConj {P Q : Assertion} (hP : P.pcFree) (hQ : Q.pcFree) : (P ** Q).pcFree := by
  rintro h ⟨h1, h2, _, e, p, q⟩
  subst e
  simp [PState.union, hP h1 p, hQ h2 q]

/-- The remaining frame `R` still holds in the state after the values at four locations are
rewritten. `s'` has the same values as `s` except at those four locations and the program counter. -/
theorem holdsFor_update4 {l1 l2 l3 l4 : Loc} {v1 v2 v3 v4 w1 w2 w3 w4 : Val} {R : Assertion}
    {s s' : State} (hR : R.pcFree)
    (d12 : l1 ≠ l2) (d13 : l1 ≠ l3) (d14 : l1 ≠ l4) (d23 : l2 ≠ l3) (d24 : l2 ≠ l4)
    (d34 : l3 ≠ l4) (p1 : l1 ≠ .pc) (p2 : l2 ≠ .pc) (p3 : l3 ≠ .pc) (p4 : l4 ≠ .pc)
    (h : (pt l1 v1 ** pt l2 v2 ** pt l3 v3 ** pt l4 v4 ** R).holdsFor s)
    (r1 : s'.read l1 = w1) (r2 : s'.read l2 = w2) (r3 : s'.read l3 = w3) (r4 : s'.read l4 = w4)
    (hsame : ∀ l, l ≠ l1 → l ≠ l2 → l ≠ l3 → l ≠ l4 → l ≠ .pc → s'.read l = s.read l) :
    (pt l1 w1 ** pt l2 w2 ** pt l3 w3 ** pt l4 w4 ** R).holdsFor s' := by
  obtain ⟨h, hc, hp⟩ := h
  simp only [sepConj_pt] at hp
  obtain ⟨_, _, _, _, hRh⟩ := hp
  have hpc : h .pc = none := by
    have := hR _ hRh
    simpa [PState.erase, Ne.symm p1, Ne.symm p2, Ne.symm p3, Ne.symm p4] using this
  refine ⟨fun l => if l = l1 then some w1 else if l = l2 then some w2 else if l = l3 then some w3
    else if l = l4 then some w4 else h l, ?_, ?_⟩
  · intro l v hv
    by_cases e1 : l = l1
    · subst e1; simp at hv; rw [r1]; exact hv
    by_cases e2 : l = l2
    · subst e2; simp [e1] at hv; rw [r2]; exact hv
    by_cases e3 : l = l3
    · subst e3; simp [e1, e2] at hv; rw [r3]; exact hv
    by_cases e4 : l = l4
    · subst e4; simp [e1, e2, e3] at hv; rw [r4]; exact hv
    simp [e1, e2, e3, e4] at hv
    have hl : l ≠ .pc := by
      rintro rfl
      rw [hpc] at hv; cases hv
    rw [hsame l e1 e2 e3 e4 hl]
    exact hc l v hv
  · simp only [sepConj_pt]
    refine ⟨by simp, by simp [PState.erase, Ne.symm d12], by simp [PState.erase, Ne.symm d13, Ne.symm d23],
      by simp [PState.erase, Ne.symm d14, Ne.symm d24, Ne.symm d34], ?_⟩
    have : ∀ a b c d : PState, a = b → R a → R b := by
      intro a b _ _ e ha; rw [← e]; exact ha
    refine this _ _ h h ?_ hRh
    funext l
    simp only [PState.erase]
    by_cases e1 : l = l1 <;> by_cases e2 : l = l2 <;> by_cases e3 : l = l3 <;>
      by_cases e4 : l = l4 <;> simp [e1, e2, e3, e4]

/-! ## Halting -/

/-- Executing an instruction does not modify the code. -/
theorem step_code {s s' : State} (h : step s = some s') : s'.code = s.code := by
  unfold step at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem stepN_code : ∀ (n : Nat) {s s' : State}, stepN n s = some s' → s'.code = s.code
  | 0, s, s', h => by cases h; rfl
  | n + 1, s, s', h => by
    simp only [stepN] at h
    cases hs : step s with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h
      exact (stepN_code n h).trans (step_code hs)

/-- If there is no instruction at the exit of a `triple`, the machine stops there (no next state).
This corresponds to evm-asm's `cpsHaltTripleWithin`. -/
theorem triple_halts {n : Nat} {entry exit_ : Word} {cr : CodeReq} {P Q : Assertion}
    (h : triple n entry exit_ cr P Q) :
    ∀ (R : Assertion), R.pcFree → ∀ s, cr.SatisfiedBy s → (P ** R).holdsFor s → s.pc = entry →
      s.code exit_ = none →
      ∃ k, k ≤ n ∧ ∃ s', stepN k s = some s' ∧ step s' = none ∧ (Q ** R).holdsFor s' := by
  intro R hR s hcr hP hpc hex
  obtain ⟨k, hk, s', hs', hpc', hQ⟩ := h R hR s hcr hP hpc
  refine ⟨k, hk, s', hs', ?_, hQ⟩
  have hc : s'.code s'.pc = none := by rw [stepN_code k hs', hpc']; exact hex
  unfold step
  rw [hc]

end GoldilocksAsm
