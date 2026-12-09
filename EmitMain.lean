import GoldilocksAsm.Code
import GoldilocksAsm.Emit

/-! # The executable `emit`

`lake exe emit slotOf` writes to standard output the `.s` of `GoldilocksAsm.slotOfCode` (the same
definition the main theorem `slotOf_spec` is about). -/

open GoldilocksAsm

/-- The table of functions that can be emitted: a name and the instruction list it is generated from. -/
def programs : List (String × List Instr) :=
  [ ("slotOf", slotOfCode) ]

def main (args : List String) : IO UInt32 := do
  match args with
  | [name] =>
    match programs.lookup name with
    | some prog =>
      IO.print (emitFunction name prog)
      return 0
    | none =>
      IO.eprintln s!"emit: unknown function {name} (available: {", ".intercalate (programs.map (·.1))})"
      return 1
  | _ =>
    IO.eprintln "usage: lake exe emit slotOf"
    return 1
