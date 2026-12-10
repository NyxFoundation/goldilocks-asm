import GoldilocksAsm
import Kraken.X64.Semantics

/-! # Audit file (not part of the library)

Run it with `lake env lean scripts/Audit.lean`.

1. Prints the axioms the theorems `onAttestation_spec`, `transition_refines` and `run_refines`
   depend on.
2. Runs `onAttestationProg` in kraken's semantics (its evaluator `Executable.eval`) on concrete
   inputs and checks the results at the return address (this confirms that the hypotheses of the
   theorems are satisfiable and that the program computes in the semantics). -/

open GoldilocksAsm

#print axioms GoldilocksAsm.onAttestation_spec
#print axioms GoldilocksAsm.transition_refines
#print axioms GoldilocksAsm.run_refines

/-- One call of `onAttestation` for `n` validators, with the region at `0x10000` in the memory `mem`
and the six words `a` as the argument: `rax` at the return address `0x2000`, and the memory then.
The return address is at the top of the stack, `0x8000`, and the sixth word in the slot above it. -/
def call (n : Nat) (mem : Mem 64) (a : List Nat) : Except String (Nat × Mem 64) :=
  let exe := Program.fakeLayout (onAttestationProg n)
  let := exe.labels
  let data : MachineData :=
    { dmem := Mem.storeInt (Mem.storeInt mem 0x8000 8 0x2000) 0x8008 8 a[5]!
      regs := { rdi := 0x10000, rsi := .ofNat a[0]!, rdx := .ofNat a[1]!, rcx := .ofNat a[2]!,
                r8 := .ofNat a[3]!, r9 := .ofNat a[4]!, rsp := 0x8000 } }
  (Executable.eval exe { data, pc := Kraken.Labels.label! "onAttestation" } (fun st => st.pc = 0x2000)).map
    fun s => (s.data.regs.rax.toNat, s.data.dmem)

/-- The calls `l` in order, starting from a region with no items: the value each call returns, and
the first `k` words of the region at the end. -/
def calls (n k : Nat) (l : List (List Nat)) : Except String (List Nat × List Nat) := do
  let mut m : Mem 64 := (List.replicate regionBytes (0 : UInt8)).At (0x10000 : BitVec 64)
  let mut rs := []
  for a in l do
    let (r, m') ← call n m a
    m := m'
    rs := rs ++ [r]
  return (rs, (List.range k).map fun i => ((m.loadInt (0x10000 + .ofNat 64 (8 * i)) 8).getD 0).toNat)

-- A new attestation; the same one written with other words (no finality pair: its two words and
-- the upper bits of the flags are not read); `val ≥ n`; a second new one; and the second one again
-- with other upper bits of the flags.
#guard calls 5 13 [[1, 2, 3, 0, 9, 9], [1, 2, 3, 4, 7, 7], [5, 2, 3, 0, 0, 0], [4, 2, 3, 3, 7, 8],
    [4, 2, 3, 7, 7, 8]] == .ok ([1, 1, 0, 1, 1], [2, 1, 2, 3, 0, 0, 0, 4, 2, 3, 3, 7, 8])
-- More distinct attestations than the capacity: the ones past the capacity are rejected, and one
-- that is already in the full region is still accepted.
#guard (calls 5 1 ((List.range 18).map fun i => [1, i, 3, 0, 0, 0])).map (·.1)
    == .ok (List.replicate 16 1 ++ [0, 0])
#guard (calls 5 1 (((List.range 17).map fun i => [1, i, 3, 0, 0, 0]) ++ [[1, 7, 3, 0, 0, 0]]))
    == .ok (List.replicate 16 1 ++ [0, 1], [16])
