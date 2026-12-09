import GoldilocksAsm

/-! # Audit file (not part of the library)

Run it with `lake env lean scripts/Audit.lean`.

1. Prints the axioms the main theorem `slotOf_spec` depends on.
2. Runs `slotOfCode` in the hand-written semantics on concrete inputs and checks the value of `rax`
   (this confirms that the hypotheses of the theorem are satisfiable and that the semantics computes). -/

open GoldilocksAsm

#print axioms GoldilocksAsm.slotOf_spec

/-- The state with `slotOfCode` placed at address `0x1000` and the return address `0x2000` placed at the top of the stack, `0x8000`. -/
def initState (t d : Int) : State where
  regs := fun r =>
    match r with
    | .rdi => BitVec.ofInt 64 t
    | .rsi => BitVec.ofInt 64 d
    | .rsp => 0x8000
    | _ => 0xdeadbeef
  sf := none
  mem := fun a => if a = 0x8000 then 0x00 else if a = 0x8001 then 0x20 else 0
  code := fun a => ((codeAt 0x1000 slotOfCode).find? (fun p => p.1 == a)).map (·.2)
  pc := 0x1000

/-- `(rax, pc, rsp)` after executing 7 instructions; `none` if execution stops along the way. -/
def run (t d : Int) : Option (Int × Nat × Nat) :=
  (stepN 7 (initState t d)).map fun s => ((s.regs .rax).toInt, s.pc.toNat, (s.regs .rsp).toNat)

#guard run 7 3 == some (2, 0x2000, 0x8008)
#guard run 6 3 == some (2, 0x2000, 0x8008)
#guard run 5 3 == some (1, 0x2000, 0x8008)
#guard run 0 3 == some (0, 0x2000, 0x8008)
#guard run (-1) 3 == some (0, 0x2000, 0x8008)
#guard run (-7) 3 == some (0, 0x2000, 0x8008)
#guard run (2 ^ 63 - 1) 1 == some (2 ^ 63 - 1, 0x2000, 0x8008)
#guard run (-2 ^ 63) 1 == some (0, 0x2000, 0x8008)
#guard run (2 ^ 63 - 1) (2 ^ 63 - 1) == some (1, 0x2000, 0x8008)
-- Outside the hypotheses (divisor 0) execution stops with a divide error: there is no next state.
#guard run 7 0 == none
