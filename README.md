# goldilocks-asm

[![CI](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-blue.svg)](lean-toolchain)

English | [Japanese](README.ja.md)

A verified concrete implementation of the formal specification of Goldilocks, the latest proposal for Ethereum's
consensus algorithm: written as x86-64 assembly inside Lean, proven to refine that formal specification, and run on
real x86-64 hardware.

> [!WARNING]
> **Work in progress.** Only one function of Goldilocks, `TimeGrid.slotOf`, is implemented and proven so far. The
> rest (blocks, votes, fork choice) is not implemented yet, so this is not a complete implementation of Goldilocks.

## What this is

[verified-consensus](https://github.com/ethlabs-org/verified-consensus) defines Goldilocks in Lean and proves its
properties. Those definitions are mathematics: nothing in them says what a CPU does. This repository adds an x86 layer
underneath, so that the code that actually runs is the object the proofs are about:

- **A semantics.** What each x86-64 instruction does to registers, flags and memory is defined in Lean, by hand, for exactly the instructions the implementation uses.
- **An implementation.** Goldilocks is written as x86-64 assembly inside Lean, as a value that Lean can reason about.
- **A proof.** A theorem in separation logic states that running the assembly in that semantics terminates and yields the value the verified-consensus definition gives.
- **An emitter.** The `.s` file is printed from the very definition the theorem is about, so no assembly text is written separately by hand.
- **A run on hardware.** The emitted `.s` is assembled and executed on a real x86-64 Linux server, and its results are compared with the Lean definition.

verified-consensus itself is not modified. The x86 layer is a separate Lake package that depends on it at a pinned
commit, so its theorems and its trusted base stay as they are.

## What is proven so far

One function: `TimeGrid.slotOf`, which maps a time `t` to the slot it falls in (`t / slotLen`, and `0` for negative
`t`). The rest of Goldilocks (blocks, votes, fork choice) is not implemented yet.

The implementation, under the System V AMD64 calling convention (`rdi` = `t`, `rsi` = `slotLen`, result in `rax`):

```asm
mov   rax, rdi
cqo
idiv  rsi
xor   rdx, rdx
test  rdi, rdi
cmovs rax, rdx
ret
```

The theorem, `GoldilocksAsm.slotOf_spec` (`GoldilocksAsm/SlotOf.lean`):

```lean
theorem slotOf_spec (G : TimeGrid) (t : Consensus.Time)
    (ht : -2 ^ 63 ≤ t ∧ t < 2 ^ 63) (hlen : G.slotLen < 2 ^ 63)
    (base sp ra a0 d0 : Word) (f0 : Option Bool) :
    G.slotOf t < 2 ^ 64 ∧
    triple 7 base ra (codeAt base slotOfCode)
      ((.rax ↦ᵣ a0) ** (.rdx ↦ᵣ d0) ** sfIs f0 ** (.rsp ↦ᵣ sp) **
        (.rdi ↦ᵣ BitVec.ofInt 64 t) ** (.rsi ↦ᵣ BitVec.ofInt 64 G.slotLen) ** (sp ↦q ra))
      ((.rax ↦ᵣ BitVec.ofNat 64 (G.slotOf t)) ** (.rdx ↦ᵣ 0) ** sfIs (some (decide (t < 0))) **
        (.rsp ↦ᵣ sp + 8) **
        (.rdi ↦ᵣ BitVec.ofInt 64 t) ** (.rsi ↦ᵣ BitVec.ofInt 64 G.slotLen) ** (sp ↦q ra))
```

In words: for every time grid (whose `slotLen` is positive by definition) and every `t`, as long as both fit in a
signed 64-bit integer, the code started at `base` reaches the return address `ra` within 7 instructions, without a
divide error, and leaves `G.slotOf t` in `rax`. `triple` is a pair of a condition on the machine state before
execution and one after it, in the style of evm-asm's `cpsTripleWithin`; it is defined in `GoldilocksAsm/SepLogic.lean`
over the execution `stepN` of `GoldilocksAsm/Machine.lean`.

The proof has no `sorry` and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

What the proof does not cover: the encoding of instructions into machine code (the model's code is a table from
addresses to instructions), the emitter's mapping from instructions to text, flags other than SF, and exceptions,
interrupts and privilege. The run on hardware is there to test exactly that gap.

## Reproducing it

The package directory is the root of the repository (where `lakefile.toml` is). Lean is v4.35.0, the same as
verified-consensus.

```sh
lake exe cache get
lake build
! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean
lake env lean scripts/Audit.lean
lake exe emit slotOf > slotOf.s
```

`scripts/Audit.lean` prints the axioms of `slotOf_spec` and runs the code in the semantics on concrete inputs.
`lake exe emit slotOf` writes the `.s` (Intel syntax, for GNU as on x86-64 Linux) to standard output, the same text
every time.

To run it on real hardware (one command, at the root of the repository):

```sh
HCLOUD_TOKEN=… ./hetzner/run.sh
```

This creates an x86-64 Linux server on Hetzner Cloud with OpenTofu, assembles and runs the emitted `.s` there on the
inputs of `hetzner/inputs.txt` (negative `t`, `0`, slot boundaries and their neighbours, the signed 64-bit extremes),
compares every result with `TimeGrid.slotOf` evaluated in Lean, and deletes the server and the SSH key however it
ends. It exits 0 only when every result matches and nothing is left on Hetzner Cloud. It needs `tofu`, `lake`, `ssh`,
`curl`, `jq` and a read-write `HCLOUD_TOKEN`. When hardware and semantics disagree, the hardware is taken as correct.

## Layout

| Path | Contents |
|---|---|
| `lakefile.toml`, `GoldilocksAsm/` | The x86 layer: the Lake package `goldilocks-asm` and its library. `Machine.lean` (semantics), `SepLogic.lean` (separation logic), `Code.lean` (the assembly), `SlotOf.lean` (the theorem), `Emit.lean` (the emitter) |
| `EmitMain.lean`, `scripts/` | The executable `emit`, and helpers outside the library (`Audit.lean`, `Expected.lean`) |
| `hetzner/` | The run on real x86-64 hardware |
| `lake-manifest.json` | The pinned dependencies. verified-consensus (the formal specification) is a Git dependency fixed at commit `284753d`; Lake fetches it on the first build, and it is never modified |

## Contributing

Pull requests are welcome. They are not merged on GitHub: an accepted pull request is incorporated into the private
canonical repository and closed when the next release is published. Every commit needs a DCO sign-off
(`Signed-off-by:`). See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

[MIT License](LICENSE). Copyright (c) 2026 Nyx Foundation.
