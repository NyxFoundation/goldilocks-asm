import GoldilocksAsm
import Kraken.X64.Semantics

/-! # Audit file (not part of the library)

Run it with `lake env lean scripts/Audit.lean`.

1. Prints the axioms the main theorem `slotOf_spec` depends on.
2. Runs `slotOfProg` in kraken's semantics (its evaluator `Executable.eval`) on concrete inputs and
   checks the value of `rax` at the return address (this confirms that the hypotheses of the
   theorem are satisfiable and that the program computes in the semantics). -/

open GoldilocksAsm

#print axioms GoldilocksAsm.slotOf_spec

/-- `rax` (as a signed integer) and `rsp` when execution from the label `slotOf` reaches the return
address `0x2000`, which is stored at the top of the stack, `0x8000`. The placement of the program
is kraken's `fakeLayout`. -/
def run (t d : Int) : Except String (Int × Nat) :=
  let exe := Program.fakeLayout slotOfProg
  let := exe.labels
  let data : MachineData :=
    { dmem := Mem.storeInt {} 0x8000 8 0x2000
      regs := { rdi := .ofBitVec (.ofInt 64 t), rsi := .ofBitVec (.ofInt 64 d), rsp := 0x8000 } }
  (Executable.eval exe { data, pc := Kraken.Labels.label! "slotOf" } (fun st => st.pc = 0x2000)).map
    fun s => (s.data.regs.rax.toBitVec.toInt, s.data.regs.rsp.toNat)

#guard run 7 3 == .ok (2, 0x8008)
#guard run 6 3 == .ok (2, 0x8008)
#guard run 5 3 == .ok (1, 0x8008)
#guard run 0 3 == .ok (0, 0x8008)
#guard run (-1) 3 == .ok (0, 0x8008)
#guard run (-7) 3 == .ok (0, 0x8008)
#guard run (2 ^ 63 - 1) 1 == .ok (2 ^ 63 - 1, 0x8008)
#guard run (-2 ^ 63) 1 == .ok (0, 0x8008)
#guard run (2 ^ 63 - 1) (2 ^ 63 - 1) == .ok (1, 0x8008)
