import GoldilocksAsm.Spec

/-! # Computing the expected values (not part of the library)

Run it with `lake env lean --run scripts/Expected.lean <input list>`.

Reads the input list (one `t slotLen` pair per line), evaluates each pair with the verified-consensus
`TimeGrid.slotOf` itself, and writes one `t slotLen result` line per pair to standard output. This
output is the only source of the expected values compared with the results on real hardware; no
expected value is written by hand. -/

open Consensus.Blocks

/-- Builds a `TimeGrid` and evaluates `slotOf` only when `slotLen` is positive. -/
def evalSlotOf (t d : Int) : Option Nat :=
  if h : 0 < d then
    some (({ slotLen := d, slotLen_pos := h } : TimeGrid).slotOf t)
  else
    none

def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: lake env lean --run scripts/Expected.lean <input list>"; return 1
  let text ← IO.FS.readFile path
  for raw in text.splitOn "\n" do
    let words := (raw.splitOn " ").filter (· ≠ "")
    match words with
    | [] => pure ()
    | w :: _ =>
      if w.startsWith "#" then
        pure ()
      else
        match words.map String.toInt? with
        | [some t, some d] =>
          unless -2 ^ 63 ≤ t ∧ t < 2 ^ 63 ∧ d < 2 ^ 63 do
            IO.eprintln s!"Expected: line does not fit in signed 64 bits: {raw}"
            return 1
          match evalSlotOf t d with
          | some r => IO.println s!"{t} {d} {r}"
          | none =>
            IO.eprintln s!"Expected: line with non-positive slotLen: {raw}"
            return 1
        | _ =>
          IO.eprintln s!"Expected: unreadable line: {raw}"
          return 1
  return 0
