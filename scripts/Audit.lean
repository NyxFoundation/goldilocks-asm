import GoldilocksAsm
import Kraken.X64.Semantics
import Lean.Elab.Command

/-! # Audit file (not part of the library)

Run it with `lake env lean scripts/Audit.lean`. The runs of 23 to 29 below take most of an hour
together; they are done only when the environment variable `AUDIT_SLOW` is set (`AUDIT_SLOW=1 lake
env lean scripts/Audit.lean`), and are elaborated without being run otherwise.

1. Prints the axioms the theorems `onAttestation_spec`, `transition_refines`, `run_refines`,
   `onBlockExecutable_spec`, `onBlock_spec`, `toFrameExecutable_spec`, `acRestartExecutable_spec`,
   `nodeRestartExecutable_spec`, `acToFGExecutable_spec`, `acProposalExecutable_spec`,
   `mkBlockExecutable_spec`, `acOnBlockExecutable_spec`, `acOnMessageExecutable_spec`,
   `acOnTickExecutable_spec`, `nodeOnMessageExecutable_spec`, `nodeOnBlockExecutable_spec`,
   `nodeOnTickExecutable_spec`, `nodeOnAttestation_spec`, `acRestart_spec`, `nodeRestart_spec`,
   `toFrame_spec`, `attest_spec`, `fgTransition_refines`, `fgRun_refines`, `acToFG_spec`,
   `acProposal_spec`, `mkBlock_spec`, `acOnBlock_spec`, `acOnMessage_spec`, `nodeOnMessage_spec`,
   `acOnTick_spec`, `nodeOnBlock_spec`, `nodeOnTick_spec`, `acTransition_refines`, `acRun_refines`,
   `nodeTransition_refines` and `nodeRun_refines` depend on.
2. Runs `onAttestationProg` in kraken's semantics (its evaluator `Executable.eval`) on concrete
   inputs and checks the results at the return address (this confirms that the hypotheses of the
   theorems are satisfiable and that the program computes in the semantics).
3. Runs `onBlockExecutable`, the block handler on abstract values, on a sequence of blocks from the
   abstract value of the initial concrete state (this confirms that the function computes).
4. Runs `absArg`, the abstraction function of a block argument, on concrete quadwords.
5. Runs `toFrameExecutable`, the FG frame on abstract values, on the values of that sequence (this
   confirms that the function computes).
6. Runs `toFrameProg` in kraken's semantics on concrete states and checks that the frame output
   holds what `toFrameExecutable` returns for the abstract value of the concrete state.
7. Runs `nodeOnAttestationProg` in kraken's semantics on the inputs of 2 and checks that it returns
   and leaves what `onAttestationProg` does.
8. Runs `attestProg` in kraken's semantics on concrete states and checks the value it returns, the
   attestation output and the record it leaves.
9. Runs `acRestartExecutable`, the restart of the AC on abstract values, on a value with a block for
   each kind of time and on each rejection (this confirms that the function computes).
10. Runs `acRestartProg` in kraken's semantics on a concrete state and checks that each call returns
    and leaves what `acRestartExecutable` says.
11. Runs `nodeRestartExecutable`, the node handler of a restart on abstract values, on the values of
    9 (this confirms that the function computes).
12. Runs `nodeRestartProg` in kraken's semantics on the concrete state of 10 and checks that each
    call returns and leaves what `nodeRestartExecutable` says.
13. Runs `acToFGExecutable`, `ac_to_fg` on abstract values, on the values of 9, with and without
    deep sources, and on each rejection (this confirms that the function computes).
14. Runs `acProposalExecutable`, `ac_proposal` on abstract values, on the values of 9 and on values
    with two chains, with votes, equivocators and locks, and on each rejection (this confirms that
    the function computes).
15. Runs `mkBlockExecutable`, the block of a proposal on abstract values, on the values of 9, with
    attestations that blocks on and off the chain of the parent carried, and on each rejection (this
    confirms that the function computes).
16. Runs `acOnBlockExecutable`, `ac_on_block` on abstract values, on the values of 14, with and
    without a vote, with declared head votes, an unlocking, an optimistic confirmation and a block
    outside the voter block tree, and on each rejection (this confirms that the function computes).
17. Runs `acOnMessageExecutable`, `ac_on_message` on abstract values, on the values of 14, with
    votes of each slot, votes the pools hold, an optimistic confirmation, a vote of the node after
    the admission, and on each rejection (this confirms that the function computes).
18. Runs `acOnTickExecutable`, `ac_on_tick` on abstract values, on the values of 14, at each time of
    a slot, with the voting transition, with a confirmation update with and without a result, a
    veto, a fast lock and a slow lock, and on each rejection (this confirms that the function
    computes).
19. Runs `nodeOnMessageExecutable`, the node handler of an AC message on abstract values, on values
    of 17 (this confirms that the function computes).
20. Runs `nodeOnBlockExecutable`, the node handler of a block on abstract values, on values of 14,
    with a block that is accepted with and without a vote of the node, with attestations and
    declared head votes, and on each rejection (this confirms that the function computes).
21. Runs `nodeOnTickExecutable`, the node handler of a tick on abstract values, on values of 14,
    with and without a proposal, a vote, a confirmation update and an attestation, with each case of
    the record, and on each rejection (this confirms that the function computes).
22. Runs the subroutines of `acSubroutines`, which the calls of the AC share, in kraken's semantics
    on concrete states and checks the block table and the values they return against the functions
    on abstract values (`anc`, `inFrame`, `toFrameExecutable`, `inViableTree`, `ancestorCandidate`,
    `deepestValue`, `viableAncestorValue`).
23. Runs the other subroutines the calls of the AC share (`advanceSlotSubroutine`, `joined`,
    `lockSet`, `anchor`, `fgSource`, with `lockLoad` before the last three) in kraken's semantics on
    concrete states and checks what they leave and return against the functions on abstract values
    (`advanceSlot`, `joinedValue`, `liveLocksValue`, `anchorValue`, `fgSourceValue`).
24. Runs the subroutines the calls of the AC share that work on a view table (`poolView`,
    `viewDeclared`, `viewSeal`, `viewTally`, `viewSupporters`, `viewOpponents`, and `viewAdd` and
    `poolCounted` under them) in kraken's semantics on concrete states and checks the table they
    leave and the numbers they return against the functions on abstract values (`voteViewValue`,
    `confirmationViewValue`, `mergedViewValue`, `equivocatorsValue`, `supportersValue`,
    `opponentsValue`).
25. Runs `unlock`, the unlocking the calls of the AC share, in kraken's semantics on concrete states
    and checks the locks it leaves in the lock table against the functions on abstract values
    (`liveLocksValue`, `unlockValue`).
26. Runs `head`, the walk to a head the calls of the AC share, in kraken's semantics on concrete
    states and checks the block it ends at against the functions on abstract values (`ghostValue`
    with `headScoreValue` and `headEligibleValue`, `headValue`, `headValueIn`).
27. Runs `voteDomain`, the viable tree of the vote domain the calls of the AC share, in kraken's
    semantics on concrete states and checks the set it returns against the functions on abstract
    values (`voterTreeValue`, `voteDomainValue`, `viableIn`).
28. Runs `lockLoad` and `lockStore`, the copies of the locks between a concrete state and a lock
    table, and `optimistic`, the optimistic confirmation the calls of the AC share, in kraken's
    semantics on concrete states and checks the locks and `latest_confirmed` they leave against the
    functions on abstract values (`List.dedup` of the locks, `optimisticValue`).
29. Runs `tryVote`, the voting transition, `confirmation`, the confirmation update, `admitVote`, the
    admission of a vote, and `blockReceipt`, the stamp of a block, which the calls of the AC share,
    in kraken's semantics on concrete states and checks what they return and leave against the
    functions on abstract values (`tryVoteValue`, `updateConfirmationValue`, `admitValue`,
    `blockReceiptValue`).
30. Runs the procedures of the calls of the AC, of the block of a proposal and of the node handler
    of an AC message (`acOnTickProg`, `acProposalProg`, `acToFGProg`, `acOnMessageProg`,
    `acOnBlockProg`, `mkBlockProg`, `nodeOnMessageProg`) in kraken's semantics, one call after the
    other, and checks what they return, what they write to their outputs and what they leave in the
    concrete state against their executable specifications. `nodeOnBlockProg` and `nodeOnTickProg`
    are not run here: they copy a whole block, and the evaluator copies the memory at every
    store. -/

open GoldilocksAsm Consensus Consensus.Goldilocks

open Lean Elab Command in
/-- A `#guard` of one of the long runs: it is checked when the environment variable `AUDIT_SLOW` is
set, and its term is elaborated without being run otherwise. -/
elab "#slow " t:term : command => do
  if (← IO.getEnv "AUDIT_SLOW").isSome then elabCommand (← `(#guard $t))
  else elabCommand (← `(example := $t))

#print axioms GoldilocksAsm.onAttestation_spec
#print axioms GoldilocksAsm.transition_refines
#print axioms GoldilocksAsm.run_refines
#print axioms GoldilocksAsm.onBlockExecutable_spec
#print axioms GoldilocksAsm.onBlock_spec
#print axioms GoldilocksAsm.toFrameExecutable_spec
#print axioms GoldilocksAsm.acRestartExecutable_spec
#print axioms GoldilocksAsm.nodeRestartExecutable_spec
#print axioms GoldilocksAsm.acToFGExecutable_spec
#print axioms GoldilocksAsm.acProposalExecutable_spec
#print axioms GoldilocksAsm.mkBlockExecutable_spec
#print axioms GoldilocksAsm.acOnBlockExecutable_spec
#print axioms GoldilocksAsm.acOnMessageExecutable_spec
#print axioms GoldilocksAsm.acOnTickExecutable_spec
#print axioms GoldilocksAsm.nodeOnMessageExecutable_spec
#print axioms GoldilocksAsm.nodeOnBlockExecutable_spec
#print axioms GoldilocksAsm.nodeOnTickExecutable_spec
#print axioms GoldilocksAsm.nodeOnAttestation_spec
#print axioms GoldilocksAsm.acRestart_spec
#print axioms GoldilocksAsm.nodeRestart_spec
#print axioms GoldilocksAsm.toFrame_spec
#print axioms GoldilocksAsm.attest_spec
#print axioms GoldilocksAsm.fgTransition_refines
#print axioms GoldilocksAsm.fgRun_refines
#print axioms GoldilocksAsm.acToFG_spec
#print axioms GoldilocksAsm.acProposal_spec
#print axioms GoldilocksAsm.mkBlock_spec
#print axioms GoldilocksAsm.acOnBlock_spec
#print axioms GoldilocksAsm.acOnMessage_spec
#print axioms GoldilocksAsm.nodeOnMessage_spec
#print axioms GoldilocksAsm.acOnTick_spec
#print axioms GoldilocksAsm.nodeOnBlock_spec
#print axioms GoldilocksAsm.nodeOnTick_spec
#print axioms GoldilocksAsm.acTransition_refines
#print axioms GoldilocksAsm.acRun_refines
#print axioms GoldilocksAsm.nodeTransition_refines
#print axioms GoldilocksAsm.nodeRun_refines

/-- One call of the procedure `prog`, from its label `entry`, with the concrete state at `0x10000`
in the memory `mem` and the six quadwords `a` as the argument: `rax` at the return address `0x2000`,
and the memory then. The return address is at the top of the stack, `0x8000`, and the sixth quadword
in the slot above it. -/
def call (prog : Program) (entry : String) (mem : Mem 64) (a : List Nat) :
    Except String (Nat × Mem 64) :=
  let exe := Program.fakeLayout prog
  let := exe.labels
  let data : MachineData :=
    { dmem := Mem.storeInt (Mem.storeInt mem 0x8000 8 0x2000) 0x8008 8 a[5]!
      regs := { rdi := 0x10000, rsi := .ofNat a[0]!, rdx := .ofNat a[1]!, rcx := .ofNat a[2]!,
                r8 := .ofNat a[3]!, r9 := .ofNat a[4]!, rsp := 0x8000 } }
  (Executable.eval exe { data, pc := Kraken.Labels.label! entry }
    (fun st => st.pc = 0x2000)).map
    fun s => (s.data.regs.rax.toNat, s.data.dmem)

/-- The calls `l` of the procedure `prog`, from its label `entry`, in order, starting from a
concrete state with no items: the value each call returns, and the first `k` quadwords of the
concrete state at the end. -/
def callsOf (prog : Program) (entry : String) (k : Nat) (l : List (List Nat)) :
    Except String (List Nat × List Nat) := do
  let mut m : Mem 64 := (List.replicate stateBytes (0 : UInt8)).At (0x10000 : BitVec 64)
  let mut rs := []
  for a in l do
    let (r, m') ← call prog entry m a
    m := m'
    rs := rs ++ [r]
  return (rs, (List.range k).map fun i =>
    ((m.loadInt (0x10000 + .ofNat 64 (8 * i)) 8).getD 0).toNat)

/-- The calls `l` of `onAttestation` for `n` validators. -/
def calls (n : Nat) := callsOf (onAttestationProg n) "onAttestation"

/-- The calls `l` of `nodeOnAttestation` for `n` validators. -/
def nodeCalls (n : Nat) := callsOf (nodeOnAttestationProg n) "nodeOnAttestation"

-- A new attestation; the same one written with other quadwords (no finality pair: its two quadwords
-- and the upper bits of the flags are not read); `val ≥ n`; a second new one; and the second one
-- again with other upper bits of the flags.
#guard calls 5 13 [[1, 2, 3, 0, 9, 9], [1, 2, 3, 4, 7, 7], [5, 2, 3, 0, 0, 0], [4, 2, 3, 3, 7, 8],
    [4, 2, 3, 7, 7, 8]] == .ok ([1, 1, 0, 1, 1], [2, 1, 2, 3, 0, 0, 0, 4, 2, 3, 3, 7, 8])
-- More distinct attestations than the capacity: the ones past the capacity are rejected, and one
-- that is already in the full concrete state is still accepted.
#guard (calls 5 1 ((List.range 18).map fun i => [1, i, 3, 0, 0, 0])).map (·.1)
    == .ok (List.replicate 16 1 ++ [0, 0])
#guard (calls 5 1 (((List.range 17).map fun i => [1, i, 3, 0, 0, 0]) ++ [[1, 7, 3, 0, 0, 0]]))
    == .ok (List.replicate 16 1 ++ [0, 1], [16])

/-! ## The node handler of an attestation -/

-- The same calls through the node handler: the same return values and the same concrete state. The
-- second new attestation has a finality pair, whose second quadword is in the stack slot.
#guard nodeCalls 5 13 [[1, 2, 3, 0, 9, 9], [1, 2, 3, 4, 7, 7], [5, 2, 3, 0, 0, 0],
    [4, 2, 3, 3, 7, 8], [4, 2, 3, 7, 7, 8]]
  == .ok ([1, 1, 0, 1, 1], [2, 1, 2, 3, 0, 0, 0, 4, 2, 3, 3, 7, 8])
#guard (nodeCalls 5 1 (((List.range 17).map fun i => [1, i, 3, 0, 0, 0]) ++ [[1, 7, 3, 0, 0, 0]]))
    == .ok (List.replicate 16 1 ++ [0, 1], [16])

/-! ## The block handler on abstract values -/

/-- Parameters of the abstract specification with three validators (so the quorum is two), the
genesis root 100 and the timeout delay 2. The other fields are the simplest values that satisfy
their conditions. -/
abbrev P3 : Params where
  n := 3
  hn := by decide
  Δ := 1
  hΔ := Int.one_pos
  slotTime s := (s : Int)
  slotTime_zero := rfl
  slotTime_strictMono := fun _ _ h => Int.ofNat_lt.mpr h
  slotTime_public := fun _ => Int.one_dvd _
  genesisRoot := 100
  δt := 2

/-- The abstract value of the initial concrete state: genesis alone. -/
def v0 : AbsValue P3.n :=
  { atts := [], blocks := [(100, none, FG.ChainState.init P3.fg)], F := 100, J := 100,
    hj := 0, hmax := 1 }

/-- A block argument that has an abstract value: `root`, `parent`, `slot` and attestations (the
proposer is 0). -/
def blk (root : Nat) (parent : Option Nat) (slot : Nat) (atts : List (FG.Att P3.n)) :
    Option (BlockArg P3.n) :=
  some ⟨root, parent, slot, (0 : Fin 3), atts⟩

/-- An attestation of validator `v` for the height pair `(h, T)`, with the finality pair `fin`. -/
def att (v : Fin 3) (h T : Nat) (fin : Option (Nat × Nat) := none) : FG.Att P3.n :=
  ⟨v, h, T, false, fin⟩

/-- The block arguments `l` in order from the value `v`: whether each is accepted, and the value at
the end. -/
def blocks (v : AbsValue P3.n) : List (Option (BlockArg P3.n)) → List Bool × AbsValue P3.n
  | [] => ([], v)
  | a :: l =>
    match onBlockExecutable P3 v a with
    | none => let r := blocks v l; (false :: r.1, r.2)
    | some v' => let r := blocks v' l; (true :: r.1, r.2)

/-- What is compared of an abstract value: the number of attestations; for each block its `root`,
its `parent`, and `h`, `J`, `hj`, `F`, `hF` and the pending pairs of its chain state; and the roots
of `F` and `J`, `hj` and `hmax`. -/
def summary (v : AbsValue P3.n) :=
  (v.atts.length,
   v.blocks.map fun e => (e.1, e.2.1, e.2.2.h, e.2.2.J, e.2.2.hj, e.2.2.F, e.2.2.hF, e.2.2.pending),
   v.F, v.J, v.hj, v.hmax)

-- An accepted block whose two attestations justify height 1; a held root; a parent that is not
-- held; no parent; an argument that does not have an abstract value; a slot that does not increase;
-- two blocks whose attestations justify heights 2 and 3 and finalize heights 1 and 2, so that `F`
-- moves to the block 101 and `J` to the block 102; a block with no attestations; and a block on
-- genesis, which no longer extends `F`.
#guard
  let r := blocks v0
    [ blk 101 (some 100) 1 [att 0 1 100, att 1 1 100],
      blk 101 (some 100) 2 [],
      blk 102 (some 999) 2 [],
      blk 102 none 2 [],
      none,
      blk 102 (some 101) 1 [],
      blk 102 (some 101) 2 [att 0 2 101 (some (1, 100)), att 1 2 101 (some (1, 100))],
      blk 103 (some 102) 3 [att 0 3 102 (some (2, 101)), att 1 3 102 (some (2, 101))],
      blk 104 (some 103) 4 [],
      blk 105 (some 100) 9 [] ]
  (r.1, summary r.2) ==
    ([true, false, false, false, false, false, true, true, true, false], 6,
     [(100, none, 1, 100, 0, 100, 0, []), (101, some 100, 2, 100, 1, 100, 0, [(1, 100)]),
      (102, some 101, 3, 101, 2, 100, 1, [(2, 101)]),
      (103, some 102, 4, 102, 3, 101, 2, [(3, 102)]),
      (104, some 103, 4, 102, 3, 101, 2, [(3, 102)])],
     101, 102, 3, 4)

/-! ## The FG frame on abstract values -/

/-- What is compared of an FG frame: all its fields. -/
def frameSummary (w : FrameValue) := (w.tree, w.F, w.viableHeads)

-- Genesis alone: the tree is genesis, which is viable.
#guard frameSummary (toFrameExecutable v0) == ([(100, none)], 100, [100])
-- After the blocks 101 to 104 of the sequence above, with `F` at the block 101 and `J` at the block
-- 102: the tree is the four blocks from 101 on, without genesis. The blocks 103 and 104 are viable
-- by their height (`hmax` is 4), the block 102 because its height is 3 and it is `J`; the block 101
-- is not.
#guard
  let r := blocks v0
    [ blk 101 (some 100) 1 [att 0 1 100, att 1 1 100],
      blk 102 (some 101) 2 [att 0 2 101 (some (1, 100)), att 1 2 101 (some (1, 100))],
      blk 103 (some 102) 3 [att 0 3 102 (some (2, 101)), att 1 3 102 (some (2, 101))],
      blk 104 (some 103) 4 [] ]
  frameSummary (toFrameExecutable r.2) ==
    ([(104, some 103), (103, some 102), (102, some 101), (101, some 100)], 101, [102, 103, 104])
-- A second chain from genesis, before anything is finalized: both chains are in the tree. `hmax`
-- is 2, so the block 101 (height 2) is viable. Genesis and the block 105 have the height 1, and
-- `hj + 1 < hmax` is false (`hj` is 1); they are viable because `J`, genesis, is their ancestor.
#guard
  let r := blocks v0 [blk 101 (some 100) 1 [att 0 1 100, att 1 1 100], blk 105 (some 100) 1 []]
  (r.2.hj, r.2.hmax, frameSummary (toFrameExecutable r.2)) ==
    (1, 2, [(105, some 100), (101, some 100), (100, none)], 100, [100, 101, 105])

/-! ## The restart of the AC on abstract values -/

/-- Parameters of the AC over three validators: `Δ` is 1, so the slot `s` starts at the time
`4 s`; the lock window `k` and the fast increment `c` are 2. -/
abbrev SP3 : AC.ACParams where
  toParams :=
    { P3 with
      slotTime := fun s => 4 * 1 * (s : Int)
      slotTime_zero := rfl
      slotTime_strictMono := fun a b h => by
        have := Int.ofNat_lt.mpr h
        show 4 * 1 * (a : Int) < 4 * 1 * (b : Int)
        omega
      slotTime_public := fun _ => Int.one_dvd _ }
  slotTime_eq := fun _ => rfl
  k := 2
  two_le_k := Nat.le_refl 2
  c := 2
  two_le_c := Nat.le_refl 2

/-- A value with all its parts: the part of `Σ` after a block 101, a block 105 beside it and the
blocks 102 to 104 that finalize the block 101, so that the tree of the frame is the blocks 101 to
104; and a part of `𝒜` in the slot `m` with a vote in each pool, a `saved`, a lock, and a
`voted_slot`. Every block was received at the time 7. -/
def node (m : Nat) : AbsNodeValue SP3.n :=
  let sigma := (blocks v0
    [ blk 101 (some 100) 1 [att 0 1 100, att 1 1 100],
      blk 105 (some 100) 1 [],
      blk 102 (some 101) 2 [att 0 2 101 (some (1, 100)), att 1 2 101 (some (1, 100))],
      blk 103 (some 102) 3 [att 0 3 102 (some (2, 101)), att 1 3 102 (some (2, 101))],
      blk 104 (some 103) 4 [] ]).2
  { sigma
    metadata := sigma.blocks.map fun _ =>
      { slot := 1, atts := [], declared := [], stamp := AC.ETime.of 7 }
    record := []
    m
    poolBefore := [(⟨0, m - 1, 101⟩, 5)]
    pool := [(⟨1, m, 102⟩, 9)]
    saved := List.replicate (lockWindowLimit - 1) none ++ [some 101]
    locks := [⟨101, 2, true, 4⟩]
    latestConfirmed := 101
    votedSlot := some m
    restartTime := none }

/-- What is compared of a value with all its parts: the roots of its blocks; for each block the
time it was received, as 0 for −∞, 1 for the time `t` and 2 for any other time; `m`; the numbers
of votes of the two pools; `saved`; the locks; `latest_confirmed`; `voted_slot`; and
`restart_time`. -/
def nodeSummary (t : Nat) (v : AbsNodeValue SP3.n) :=
  (v.sigma.blocks.map (·.1),
   v.metadata.map fun f =>
     if f.stamp = ⊥ then 0 else if f.stamp = AC.ETime.of ((t : Int) : Time) then 1 else 2,
   v.m, v.poolBefore.length, v.pool.length, v.saved, v.locks.map fun l => (l.block, l.slot, l.fast,
   l.expiry), v.latestConfirmed, v.votedSlot, v.restartTime)

-- A restart at the time 16, of the slot 4, from the slot 3: genesis keeps −∞, the blocks 101 to
-- 104 of the tree are stamped with 16, and the block 105, which is not in the tree, with +∞; `m`
-- is 4, the pools and `saved` are empty, there is no `voted_slot`, `restart_time` is 16, and the
-- lock and `latest_confirmed` stay.
#guard (acRestartExecutable SP3 (node 3) 16 4).map (nodeSummary 16) ==
  some ([100, 101, 105, 102, 103, 104], [0, 1, 2, 1, 1, 1], 4, 0, 0,
    List.replicate lockWindowLimit none, [(101, 2, true, 4)], 101, none, some 16)
-- The same in the slot `m` itself, at the last time of the slot.
#guard ((acRestartExecutable SP3 (node 4) 19 4).map (nodeSummary 19)).map (·.2.2.1) == some 4
-- It rejects a time that is not of the slot (before it, after it), a slot before `m`, a time at
-- the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (acRestartExecutable SP3 (node 3) 15 4).isNone
#guard (acRestartExecutable SP3 (node 3) 20 4).isNone
#guard (acRestartExecutable SP3 (node 5) 16 4).isNone
#guard (acRestartExecutable SP3 (node 3) (2 ^ 62) (2 ^ 60)).isNone
#guard (acRestartExecutable SP3 (node 3) (2 ^ 62 - 16) (2 ^ 60 - 4)).isNone
-- The last slot that is not rejected for that bound.
#guard (acRestartExecutable SP3 (node 3) (2 ^ 62 - 20) (2 ^ 60 - 5)).isSome

-- The node handler of a restart on the same values: the same restart from the slot 3, and
-- each case of rejection.
#guard (nodeRestartExecutable SP3 (node 3) 16 4).map (nodeSummary 16) ==
  some ([100, 101, 105, 102, 103, 104], [0, 1, 2, 1, 1, 1], 4, 0, 0,
    List.replicate lockWindowLimit none, [(101, 2, true, 4)], 101, none, some 16)
#guard (nodeRestartExecutable SP3 (node 3) 15 4).isNone
#guard (nodeRestartExecutable SP3 (node 5) 16 4).isNone
#guard (nodeRestartExecutable SP3 (node 3) (2 ^ 62) (2 ^ 60)).isNone
#guard (nodeRestartExecutable SP3 (node 3) (2 ^ 62 - 16) (2 ^ 60 - 4)).isNone

/-- The parameters of `SP3` with deep sources on at the depth of 2 slots. -/
abbrev SP3D : AC.ACParams := { SP3 with deepDepth := some 2 }

/-- What is compared of the result of `acToFGExecutable`: `m`, the numbers of votes of the two pools
and `saved` of the value, and the root. -/
def toFGSummary (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :=
  (acToFGExecutable sp v t s).map fun x =>
    (x.1.m, x.1.poolBefore.length, x.1.pool.length, x.1.saved, x.2)

/-- `saved` with the root 101 at the index `i` alone. -/
def savedAt101 (i : Nat) : List (Option Nat) :=
  (List.range lockWindowLimit).map fun j => if j = i then some 101 else none

-- `ac_to_fg` in the slot `m` = 3 itself: nothing moves, and the root is that of the block 101
-- under the live fast lock of the slot 2.
#guard toFGSummary SP3 (node 3) 12 3 == some (3, 1, 1, savedAt101 7, some 101)
-- In the slot 4: `m` moves to 4, the pool of the slot 3 becomes that of the slot before, and
-- `saved` moves by one slot; the lock is still live and of the slot `s − 2`.
#guard toFGSummary SP3 (node 3) 16 4 == some (4, 1, 0, savedAt101 6, some 101)
-- In the slot 5 the lock has expired: there is no root, and both pools are dropped.
#guard toFGSummary SP3 (node 3) 20 5 == some (5, 0, 0, savedAt101 5, none)
-- With deep sources the block 101, at the anchor `F` and received by the start of the slot 3, is
-- returned in the slot 5; in the slot 10 `saved` of the slot 2 is the oldest that is kept.
#guard toFGSummary SP3D (node 3) 20 5 == some (5, 0, 0, savedAt101 5, some 101)
#guard toFGSummary SP3D (node 3) 40 10 == some (10, 0, 0, savedAt101 0, some 101)
-- With no lock the anchor is `F`, the block 101, received at the time 7: it is returned in the
-- slot 4, whose slot `s − 2` starts at the time 8, and not in the slot 3.
#guard toFGSummary SP3D { node 3 with locks := [] } 16 4 == some (4, 1, 0, savedAt101 6, some 101)
#guard toFGSummary SP3D { node 3 with locks := [] } 12 3 == some (3, 1, 1, savedAt101 7, none)
-- The deepest block under a live fast lock wins: 104 over 101; a lock that is not fast (103) and
-- a lock on a block that is not in the tree of the frame (105) do not count.
#guard toFGSummary SP3
    { node 3 with
      locks := [⟨101, 2, true, 4⟩, ⟨104, 3, true, 5⟩, ⟨103, 3, false, 5⟩, ⟨105, 3, true, 9⟩] }
    16 4 == some (4, 1, 0, savedAt101 6, some 104)
-- A node that restarted after the start of the slot 3 has not joined in the slot 4: no root. One
-- that restarted at that start has.
#guard toFGSummary SP3 { node 3 with restartTime := some 13 } 16 4 ==
  some (4, 1, 0, savedAt101 6, none)
#guard toFGSummary SP3 { node 3 with restartTime := some 12 } 16 4 ==
  some (4, 1, 0, savedAt101 6, some 101)
-- It rejects a time that is not of the slot (before it, after it), a slot before `m`, a time at
-- the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (acToFGExecutable SP3 (node 3) 15 4).isNone
#guard (acToFGExecutable SP3 (node 3) 20 4).isNone
#guard (acToFGExecutable SP3 (node 5) 16 4).isNone
#guard (acToFGExecutable SP3 (node 3) (2 ^ 62) (2 ^ 60)).isNone
#guard (acToFGExecutable SP3 (node 3) (2 ^ 62 - 16) (2 ^ 60 - 4)).isNone

/-! ## `ac_proposal` on abstract values -/

/-- What is compared of the result of `acProposalExecutable`: `m`, the numbers of votes of the two
pools and the number of locks of the value, and the root of the parent with the validator and the
head of each vote of the two lists of the payload. -/
def proposalSummary (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) :=
  (acProposalExecutable sp v t s).map fun x =>
    (x.1.m, x.1.poolBefore.length, x.1.pool.length, x.1.locks.length,
      x.2.map fun r => (r.1, r.2.1.map fun y => (y.val.val, y.head),
        r.2.2.map fun y => (y.val.val, y.head)))

/-- A vote of the validator `val` in the slot `slot` for the head `head`, accepted at the time
`t`. -/
def vt (val : Fin 3) (slot head : Nat) (t : Int) : AC.Vote SP3.n × Time := (⟨val, slot, head⟩, t)

-- `ac_proposal` in the slot `m` = 3 itself: the payload is the vote of the slot 2, which is
-- resolved. The lock on the block 101 is of the slot 2 and is not moved; the walk from it goes to
-- the block 102, whose parent is not a viable head, and stops there: the block 103 has no
-- supporter. The value keeps its lock: the unlocking works on a copy.
#guard proposalSummary SP3 (node 3) 12 3 == some (3, 1, 1, 1, some (102, [(0, 101)], [(0, 101)]))
-- In the slot 4 `m` moves to 4, and the payload is the vote of the slot 3.
#guard proposalSummary SP3 (node 3) 16 4 == some (4, 1, 0, 1, some (102, [(1, 102)], [(1, 102)]))
-- In the slot 5 both pools are dropped and the lock has expired: the walk starts at `F`.
#guard proposalSummary SP3 (node 3) 20 5 == some (5, 0, 0, 1, some (102, [], []))
-- In the slot 0 there is no slot before: the payload is empty whatever the pool holds.
#guard proposalSummary SP3 (node 0) 0 0 == some (0, 1, 1, 1, some (102, [], []))
-- Two of two voters for the block 104: the walk goes on to it.
#guard proposalSummary SP3 { node 3 with poolBefore := [vt 0 2 104 5, vt 1 2 104 6] } 12 3 ==
  some (3, 2, 1, 1, some (104, [(0, 104), (1, 104)], [(0, 104), (1, 104)]))
-- One for the block 104 and one for the block 103: the walk stops at the block 103.
#guard proposalSummary SP3 { node 3 with poolBefore := [vt 0 2 104 5, vt 1 2 103 6] } 12 3 ==
  some (3, 2, 1, 1, some (103, [(0, 104), (1, 103)], [(0, 104), (1, 103)]))
-- A vote whose head is not in the tree of the frame (105) or is not held (999) is in the votes of
-- the payload and not in its support; one supporter of three voters is no majority.
#guard proposalSummary SP3
    { node 3 with poolBefore := [vt 0 2 104 5, vt 1 2 105 6, vt 2 2 999 6] } 12 3 ==
  some (3, 3, 1, 1, some (102, [(0, 104), (1, 105), (2, 999)], [(0, 104)]))
-- An equivocator counts for every block: the walk goes to the block 104.
#guard proposalSummary SP3 { node 3 with poolBefore := [vt 0 2 104 5, vt 0 2 103 6] } 12 3 ==
  some (3, 2, 1, 1, some (104, [(0, 104), (0, 103)], [(0, 104), (0, 103)]))
-- A lock of an earlier slot on the block 104 with no opponents stays: the walk starts there.
#guard proposalSummary SP3 { node 3 with locks := [⟨104, 1, true, 9⟩] } 12 3 ==
  some (3, 1, 1, 1, some (104, [(0, 101)], [(0, 101)]))
-- A node that restarted after the start of the slot 3 has not joined in the slot 4: no proposal.
-- One that restarted at that start has.
#guard proposalSummary SP3 { node 3 with restartTime := some 13 } 16 4 == some (4, 1, 0, 1, none)
#guard proposalSummary SP3 { node 3 with restartTime := some 12 } 16 4 ==
  some (4, 1, 0, 1, some (102, [(1, 102)], [(1, 102)]))
-- It rejects a time that is not of the slot (before it, after it), a slot before `m`, a time at
-- the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (acProposalExecutable SP3 (node 3) 15 4).isNone
#guard (acProposalExecutable SP3 (node 3) 20 4).isNone
#guard (acProposalExecutable SP3 (node 5) 16 4).isNone
#guard (acProposalExecutable SP3 (node 3) (2 ^ 62) (2 ^ 60)).isNone
#guard (acProposalExecutable SP3 (node 3) (2 ^ 62 - 16) (2 ^ 60 - 4)).isNone

/-- A value with two chains from genesis, the blocks 101 and 105, before anything is finalized:
`F` is genesis and the three blocks are viable heads. The block 105 is of the slot `slot105`, the
block 101 of the slot 1; `m` is 3, with the locks `locks` and the pool `poolBefore` of the slot
2. -/
def forkNode (slot105 : Nat) (locks : List AC.Lock) (poolBefore : List (AC.Vote SP3.n × Time)) :
    AbsNodeValue SP3.n :=
  let sigma := (blocks v0
    [blk 101 (some 100) 1 [att 0 1 100, att 1 1 100], blk 105 (some 100) 1 []]).2
  { sigma
    metadata := sigma.blocks.map fun e =>
      { slot := if e.1 = 100 then 0 else if e.1 = 105 then slot105 else 1, atts := [],
        declared := [], stamp := AC.ETime.of 7 }
    record := []
    m := 3
    poolBefore
    pool := []
    saved := List.replicate lockWindowLimit none
    locks
    latestConfirmed := 100
    votedSlot := none
    restartTime := none }

-- The unlocking: two validators vote for the block 105, which conflicts with the block 101, so
-- the lock of the slot 1 on the block 101 moves to genesis, and the walk goes to the block 105.
#guard proposalSummary SP3 (forkNode 1 [⟨101, 1, true, 9⟩] [vt 0 2 105 5, vt 1 2 105 6]) 12 3 ==
  some (3, 2, 0, 1, some (105, [(0, 105), (1, 105)], [(0, 105), (1, 105)]))
-- A lock of the slot 2 is not moved against the votes of the slot 2: the walk stays at 101.
#guard proposalSummary SP3 (forkNode 1 [⟨101, 2, true, 9⟩] [vt 0 2 105 5, vt 1 2 105 6]) 12 3 ==
  some (3, 2, 0, 1, some (101, [(0, 105), (1, 105)], [(0, 105), (1, 105)]))
-- One opponent is fewer than half of the committee of three: the lock stays.
#guard proposalSummary SP3 (forkNode 1 [⟨101, 1, true, 9⟩] [vt 0 2 105 5]) 12 3 ==
  some (3, 1, 0, 1, some (101, [(0, 105)], [(0, 105)]))
-- With no lock the walk starts at genesis, a viable head: a child needs a majority. Two of two
-- voters give it to the block 105; one each gives it to neither; with no votes there is none.
#guard proposalSummary SP3 (forkNode 1 [] [vt 0 2 105 5, vt 1 2 105 6]) 12 3 ==
  some (3, 2, 0, 0, some (105, [(0, 105), (1, 105)], [(0, 105), (1, 105)]))
#guard proposalSummary SP3 (forkNode 1 [] [vt 0 2 105 5, vt 1 2 101 6]) 12 3 ==
  some (3, 2, 0, 0, some (100, [(0, 105), (1, 101)], [(0, 105), (1, 101)]))
#guard proposalSummary SP3 (forkNode 1 [] []) 12 3 == some (3, 0, 0, 0, some (100, [], []))
-- A block of the current slot is eligible without votes: the walk goes to the block 105 of the
-- slot 3; with two votes for the block 101 the greater score wins.
#guard proposalSummary SP3 (forkNode 3 [] []) 12 3 == some (3, 0, 0, 0, some (105, [], []))
#guard proposalSummary SP3 (forkNode 3 [] [vt 0 2 101 5, vt 1 2 101 5]) 12 3 ==
  some (3, 2, 0, 0, some (101, [(0, 101), (1, 101)], [(0, 101), (1, 101)]))
-- A vote of the slot 2 for a block of a later slot is not resolved: it is not in the support.
#guard proposalSummary SP3 (forkNode 4 [] [vt 0 2 105 5, vt 1 2 105 6]) 12 3 ==
  some (3, 2, 0, 0, some (100, [(0, 105), (1, 105)], []))

/-! ## The block of a proposal on abstract values -/

/-- What is compared of the result of `mkBlockExecutable` for the proposer 2 and the digest 777: `m`
of the value, and the `root`, the `parent`, the `slot`, the `proposer` and the attestations of the
block, each attestation as its `val`, `h`, `T` and `fin`. -/
def blockSummary (v : AbsNodeValue SP3.n) (t s h : Nat) :=
  (mkBlockExecutable SP3 v 2 t s h 777).map fun x =>
    (x.1.m, x.2.root, x.2.parent, x.2.slot, x.2.proposer.val,
      x.2.atts.map fun a => (a.val.val, a.h, a.T, a.fin))

/-- The value `v` with the attestations `l` gives as those each block carried: `l` pairs the root
of a block with its attestations, and a block that is not in `l` carried none. -/
def carried (l : List (Nat × List (FG.Att P3.n))) (v : AbsNodeValue SP3.n) : AbsNodeValue SP3.n :=
  { v with metadata := v.sigma.blocks.map fun e =>
      { slot := 1, atts := (l.lookup e.1).getD [], declared := [], stamp := AC.ETime.of 7 } }

/-- The value `v` with the attestations `l` after those it has. -/
def withAtts (l : List (FG.Att P3.n)) (v : AbsNodeValue SP3.n) : AbsNodeValue SP3.n :=
  { v with sigma := { v.sigma with atts := v.sigma.atts ++ l } }

-- A proposal on the block 102 in the slot 4, from the slot 3: `m` moves to 4, and the block has the
-- digest as its root, the parent 102, the slot 4, the proposer 2, and the two attestations of the
-- concrete state that name the entry of the chain state of the block 102 (height 3, target 102).
-- The other four attestations of the concrete state are of other heights.
#guard blockSummary (node 3) 16 4 102 ==
  some (4, 777, some 102, 4, 2, [(0, 3, 102, some (2, 101)), (1, 3, 102, some (2, 101))])
-- An attestation the parent itself carried is left out.
#guard blockSummary (carried [(102, [att 0 3 102 (some (2, 101))])] (node 3)) 12 3 102 ==
  some (3, 777, some 102, 3, 2, [(1, 3, 102, some (2, 101))])
-- One an ancestor of the parent carried is left out.
#guard blockSummary (carried [(100, [att 0 2 101 (some (1, 100))])] (node 3)) 12 3 101 ==
  some (3, 777, some 101, 3, 2, [(1, 2, 101, some (1, 100))])
-- One a block beside the chain of the parent carried (105), or a descendant of the parent (102),
-- stays.
#guard blockSummary (carried [(105, [att 0 2 101 (some (1, 100))])] (node 3)) 12 3 101 ==
  some (3, 777, some 101, 3, 2, [(0, 2, 101, some (1, 100)), (1, 2, 101, some (1, 100))])
#guard blockSummary (carried [(102, [att 0 2 101 (some (1, 100))])] (node 3)) 12 3 101 ==
  some (3, 777, some 101, 3, 2, [(0, 2, 101, some (1, 100)), (1, 2, 101, some (1, 100))])
-- Against the chain state of the block 104 (height 4, entry 103, the pair (3, 102) pending) no
-- attestation of the concrete state is valid.
#guard blockSummary (node 3) 12 3 104 == some (3, 777, some 104, 3, 2, [])
-- With that chain state at the height 6: an older attestation is valid when its finality pair is
-- the pending one and its height is between the height of the pair and 6 (the first of the five
-- added), not at the height of the pair (the second), not at 6 (the third), and not with another
-- pair (the fourth); one that names the entry at the height 6 is valid (the fifth).
#guard blockSummary
    ({ withAtts [att 2 4 55 (some (3, 102)), att 2 3 55 (some (3, 102)),
          att 2 6 55 (some (3, 102)), att 2 4 55 (some (2, 102)), att 2 6 103] (node 3) with
        sigma.blocks := (node 3).sigma.blocks.map fun e =>
          if e.1 = 104 then (e.1, e.2.1, { e.2.2 with h := 6 }) else e }) 12 3 104 ==
  some (3, 777, some 104, 3, 2, [(2, 4, 55, some (3, 102)), (2, 6, 103, none)])

/-- Six more attestations that name the entry of the chain state of the block 102. -/
def six : List (FG.Att P3.n) :=
  [att 2 3 102, att 0 3 102, att 1 3 102, att 2 3 102 (some (9, 9)), att 0 3 102 (some (9, 9)),
    att 1 3 102 (some (9, 9))]

-- Eight attestations are what one block can carry; with nine the function rejects.
#guard (blockSummary (withAtts six (node 3)) 12 3 102).map (·.2.2.2.2.2.length) == some 8
#guard (proposalAttsValue (withAtts (six ++ [att 2 3 102 (some (8, 8))]) (node 3)) 102).map
  (·.length) == some 9
#guard (blockSummary (withAtts (six ++ [att 2 3 102 (some (8, 8))]) (node 3)) 12 3 102).isNone
-- It rejects a root the value has no block with, a time that is not of the slot (before it, after
-- it), a slot before `m`, a time at the upper bound on times, and a slot whose `4Δ·(s + k + 2)`
-- reaches that bound.
#guard (blockSummary (node 3) 12 3 999).isNone
#guard (blockSummary (node 3) 15 4 102).isNone
#guard (blockSummary (node 3) 20 4 102).isNone
#guard (blockSummary (node 5) 16 4 102).isNone
#guard (blockSummary (node 3) (2 ^ 62) (2 ^ 60) 102).isNone
#guard (blockSummary (node 3) (2 ^ 62 - 16) (2 ^ 60 - 4) 102).isNone
-- The last slot that is not rejected for that bound.
#guard (blockSummary (node 3) (2 ^ 62 - 20) (2 ^ 60 - 5) 102).isSome

/-! ## `ac_on_block` on abstract values -/

/-- What is compared of the result of `acOnBlockExecutable` for the validator 2: `m`, the number of
votes of the pool of the slot before, the votes of the pool of the slot `m` with their times, the
locks, `latest_confirmed`, `voted_slot`, for each block whether it is stamped with the time `t`,
and the vote. -/
def onBlockSummary (v : AbsNodeValue SP3.n) (mv : Bool) (t s r : Nat) :=
  (acOnBlockExecutable SP3 v 2 mv t s r).map fun x =>
    (x.1.m, x.1.poolBefore.length, x.1.pool.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)),
      x.1.locks.map (fun l => (l.block, l.slot, l.fast, l.expiry)), x.1.latestConfirmed,
      x.1.votedSlot,
      x.1.metadata.map (fun f => if f.stamp = AC.ETime.of ((t : Int) : Time) then 1 else 0),
      x.2.map fun y => (y.val.val, y.slot, y.head))

/-- The value `v` with the declared head votes `d` for the block with root `r`. -/
def declared (r : Nat) (d : List (AC.Vote SP3.n × Bool)) (v : AbsNodeValue SP3.n) :
    AbsNodeValue SP3.n :=
  { v with
    metadata := List.zipWith (fun e f => if e.1 = r then { f with declared := d } else f)
      v.sigma.blocks v.metadata }

-- The block 105 of the slot 3, received at the start of the slot: it is stamped, and the node
-- votes for it at once, since the head is a block of the slot. The vote enters the pool.
#guard onBlockSummary (forkNode 3 [] []) true 12 3 105 ==
  some (3, 0, [(2, 3, 105, 12)], [], 100, some 3, [0, 0, 1], some (2, 3, 105))
-- With the block 105 of the slot 1 the head is not of the slot: before `4Δ·s + Δ` the block is
-- stamped and nothing else happens. At `4Δ·s + Δ` the node votes for the head, genesis (a root
-- the value does not hold stamps nothing). After `4Δ·s + Δ` it does not vote, even for a block
-- of the slot.
#guard onBlockSummary (forkNode 1 [] []) true 12 3 105 ==
  some (3, 0, [], [], 100, none, [0, 0, 1], none)
#guard onBlockSummary (forkNode 1 [] []) true 13 3 999 ==
  some (3, 0, [(2, 3, 100, 13)], [], 100, some 3, [0, 0, 0], some (2, 3, 100))
#guard onBlockSummary (forkNode 3 [] []) true 14 3 105 ==
  some (3, 0, [], [], 100, none, [0, 0, 1], none)
-- Without the vote permission `voted_slot` is written and no vote is emitted or admitted.
#guard onBlockSummary (forkNode 3 [] []) false 12 3 105 ==
  some (3, 0, [], [], 100, some 3, [0, 0, 1], none)
-- A node that has voted in the slot, or that restarted after the start of the slot 2, does not
-- vote; one that restarted at that start does.
#guard onBlockSummary { forkNode 3 [] [] with votedSlot := some 3 } true 12 3 105 ==
  some (3, 0, [], [], 100, some 3, [0, 0, 1], none)
#guard onBlockSummary { forkNode 3 [] [] with restartTime := some 9 } true 12 3 105 ==
  some (3, 0, [], [], 100, none, [0, 0, 1], none)
#guard onBlockSummary { forkNode 3 [] [] with restartTime := some 8 } true 12 3 105 ==
  some (3, 0, [(2, 3, 105, 12)], [], 100, some 3, [0, 0, 1], some (2, 3, 105))
-- The optimistic confirmation: with the votes of all three validators for the block 105 in the
-- pool, a fast lock of the slot 3 is written on it, with the expiry 3 + c, and the record moves
-- to it; the own vote is in the pool already. With two votes it happens once the own vote is
-- admitted.
#guard onBlockSummary
    { forkNode 3 [] [] with pool := [vt 0 3 105 12, vt 1 3 105 12, vt 2 3 105 12] } true 12 3 105 ==
  some (3, 0, [(0, 3, 105, 12), (1, 3, 105, 12), (2, 3, 105, 12)], [(105, 3, true, 5)], 105,
    some 3, [0, 0, 1], some (2, 3, 105))
#guard onBlockSummary { forkNode 3 [] [] with pool := [vt 0 3 105 12, vt 1 3 105 12] } true 12 3
    105 ==
  some (3, 0, [(0, 3, 105, 12), (1, 3, 105, 12), (2, 3, 105, 12)], [(105, 3, true, 5)], 105,
    some 3, [0, 0, 1], some (2, 3, 105))
-- The merged view: the block 105 of the slot 3 declares two votes of the slot 2 for the block 101,
-- which the pool holds but accepted at the vote freeze, too late for the view. Counted through the
-- declaration, they make the block 101 the head: no vote before `4Δ·s + Δ`, and a vote for it then.
-- A declaration the block does not flag as support counts as a vote and not as support, one the
-- pool does not hold does not count, and without the declarations the votes are not in the view:
-- the head is then the block 105 of the slot.
#guard onBlockSummary (declared 105 [(⟨0, 2, 101⟩, true), (⟨1, 2, 101⟩, true)]
    (forkNode 3 [] [vt 0 2 101 11, vt 1 2 101 11])) true 12 3 999 ==
  some (3, 2, [], [], 100, none, [0, 0, 0], none)
#guard onBlockSummary (declared 105 [(⟨0, 2, 101⟩, true), (⟨1, 2, 101⟩, true)]
    (forkNode 3 [] [vt 0 2 101 11, vt 1 2 101 11])) true 13 3 999 ==
  some (3, 2, [(2, 3, 101, 13)], [], 100, some 3, [0, 0, 0], some (2, 3, 101))
#guard onBlockSummary (declared 105 [(⟨0, 2, 101⟩, false), (⟨1, 2, 101⟩, true)]
    (forkNode 3 [] [vt 0 2 101 11, vt 1 2 101 11])) true 13 3 999 ==
  some (3, 2, [(2, 3, 105, 13)], [], 100, some 3, [0, 0, 0], some (2, 3, 105))
#guard onBlockSummary (declared 105 [(⟨0, 2, 101⟩, true), (⟨1, 2, 101⟩, true)]
    (forkNode 3 [] [])) true 13 3 999 ==
  some (3, 0, [(2, 3, 105, 13)], [], 100, some 3, [0, 0, 0], some (2, 3, 105))
#guard onBlockSummary (forkNode 3 [] [vt 0 2 101 11, vt 1 2 101 11]) true 13 3 999 ==
  some (3, 2, [(2, 3, 105, 13)], [], 100, some 3, [0, 0, 0], some (2, 3, 105))
-- The unlocking: two votes of the slot 2 for the block 105 move the lock of the slot 1 on the
-- block 101 to genesis, the value keeps the moved lock, and the node votes for the block 105.
#guard onBlockSummary (forkNode 1 [⟨101, 1, true, 9⟩] [vt 0 2 105 5, vt 1 2 105 6]) true 13 3 999 ==
  some (3, 2, [(2, 3, 105, 13)], [(100, 1, true, 9)], 100, some 3, [0, 0, 0], some (2, 3, 105))
-- The vote domain: a block received at or after the vote freeze that is not an ancestor of a
-- block of the slot is outside the voter block tree. The block 105, stamped at 13, is not walked
-- to, whatever its votes; with the block 101 stamped instead, the walk goes to the block 105.
#guard onBlockSummary (forkNode 1 [] [vt 0 2 105 5, vt 1 2 105 6]) true 13 3 105 ==
  some (3, 2, [(2, 3, 100, 13)], [], 100, some 3, [0, 0, 1], some (2, 3, 100))
#guard onBlockSummary (forkNode 1 [] [vt 0 2 105 5, vt 1 2 105 6]) true 13 3 101 ==
  some (3, 2, [(2, 3, 105, 13)], [], 100, some 3, [0, 1, 0], some (2, 3, 105))
-- The capacity of a pool: the own vote is the 17th vote of the pool and the call is rejected;
-- as the 16th it is admitted.
#guard (onBlockSummary
  { forkNode 3 [] [] with pool := (List.range 16).map fun i => vt 0 3 (200 + i) 12 } true 12 3
  105).isNone
#guard (onBlockSummary
  { forkNode 3 [] [] with pool := (List.range 15).map fun i => vt 0 3 (200 + i) 12 } true 12 3
  105).map (·.2.2.1.length) == some 16
-- The capacity of the locks: 16 locks on the block 101 veto the block 105, so the optimistic
-- confirmation writes its lock on genesis, the 17th lock, and the call is rejected; with 15
-- locks it is the 16th. A lock listed twice is kept once.
#guard (onBlockSummary
  { forkNode 3 [] [] with
    locks := (List.range 16).map fun i => ⟨101, i, false, 9⟩
    pool := [vt 0 3 105 12, vt 1 3 105 12, vt 2 3 105 12] } false 12 3 999).isNone
#guard (onBlockSummary
  { forkNode 3 [] [] with
    locks := (List.range 15).map fun i => ⟨101, i, false, 9⟩
    pool := [vt 0 3 105 12, vt 1 3 105 12, vt 2 3 105 12] } false 12 3 999).map
  (fun x => (x.2.2.2.1.length, x.2.2.2.1.getLast?)) == some (16, some (100, 3, true, 5))
#guard onBlockSummary
    { forkNode 3 [] [] with locks := [⟨101, 2, false, 9⟩, ⟨101, 2, false, 9⟩] } false 14 3 999 ==
  some (3, 0, [], [(101, 2, false, 9)], 100, none, [0, 0, 0], none)
-- In the slot after `m` the current slot moves, and the pool with it.
#guard onBlockSummary (node 3) true 16 4 104 ==
  some (4, 1, [], [(101, 2, true, 4)], 101, some 3, [0, 0, 0, 0, 0, 1], none)
-- It rejects a time that is not of the slot (before it, after it), a slot before `m`, a time at
-- the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (acOnBlockExecutable SP3 (node 3) 2 true 15 4 104).isNone
#guard (acOnBlockExecutable SP3 (node 3) 2 true 20 4 104).isNone
#guard (acOnBlockExecutable SP3 (node 5) 2 true 16 4 104).isNone
#guard (acOnBlockExecutable SP3 (node 3) 2 true (2 ^ 62) (2 ^ 60) 104).isNone
#guard (acOnBlockExecutable SP3 (node 3) 2 true (2 ^ 62 - 16) (2 ^ 60 - 4) 104).isNone

/-! ## `ac_on_message` on abstract values -/

/-- What is compared of the result of `acOnMessageExecutable` for the validator 2: `m`, the votes of
the pool of the slot before and of the pool of the slot `m` with their times, the locks,
`latest_confirmed`, `voted_slot`, and the vote. -/
def onMessageSummary (v : AbsNodeValue SP3.n) (mv : Bool) (t s : Nat) (x : AC.Vote SP3.n) :=
  (acOnMessageExecutable SP3 v 2 mv t s x).map fun w =>
    (w.1.m, w.1.poolBefore.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)),
      w.1.pool.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)),
      w.1.locks.map (fun l => (l.block, l.slot, l.fast, l.expiry)), w.1.latestConfirmed,
      w.1.votedSlot, w.2.map fun y => (y.val.val, y.slot, y.head))

-- The admission, at a time after `4Δ·s + Δ`, when the node does not vote: a vote of the slot 3
-- enters the pool of the slot `m` with the time of the call, a vote of the slot 2 the pool of
-- the slot before, and a vote of the slot 1 or 4 changes nothing.
#guard onMessageSummary (forkNode 3 [] []) true 14 3 ⟨0, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 14)], [], 100, none, none)
#guard onMessageSummary (forkNode 3 [] []) true 14 3 ⟨0, 2, 105⟩ ==
  some (3, [(0, 2, 105, 14)], [], [], 100, none, none)
#guard onMessageSummary (forkNode 3 [] []) true 14 3 ⟨0, 1, 105⟩ ==
  some (3, [], [], [], 100, none, none)
#guard onMessageSummary (forkNode 3 [] []) true 14 3 ⟨0, 4, 105⟩ ==
  some (3, [], [], [], 100, none, none)
-- A vote the pool holds keeps its first time. A second vote of its validator enters, and a
-- third does not, in the pool of the slot `m` and in the pool of the slot before.
#guard onMessageSummary { forkNode 3 [] [] with pool := [vt 0 3 105 12] } true 14 3 ⟨0, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 12)], [], 100, none, none)
#guard onMessageSummary { forkNode 3 [] [] with pool := [vt 0 3 105 12] } true 14 3 ⟨0, 3, 101⟩ ==
  some (3, [], [(0, 3, 105, 12), (0, 3, 101, 14)], [], 100, none, none)
#guard onMessageSummary { forkNode 3 [] [] with pool := [vt 0 3 105 12, vt 0 3 101 12] } true 14 3
    ⟨0, 3, 100⟩ ==
  some (3, [], [(0, 3, 105, 12), (0, 3, 101, 12)], [], 100, none, none)
#guard onMessageSummary (forkNode 3 [] [vt 0 2 105 5]) true 14 3 ⟨0, 2, 105⟩ ==
  some (3, [(0, 2, 105, 5)], [], [], 100, none, none)
#guard onMessageSummary (forkNode 3 [] [vt 0 2 105 5]) true 14 3 ⟨0, 2, 101⟩ ==
  some (3, [(0, 2, 105, 5), (0, 2, 101, 14)], [], [], 100, none, none)
#guard onMessageSummary (forkNode 3 [] [vt 0 2 105 5, vt 0 2 101 6]) true 14 3 ⟨0, 2, 100⟩ ==
  some (3, [(0, 2, 105, 5), (0, 2, 101, 6)], [], [], 100, none, none)
-- The optimistic confirmation, for a node that has voted in the slot and so does not vote: the
-- vote is the third for the block 105 in the pool. Before `4Δ·s + 2Δ` a fast lock of the slot 3
-- is written on the block and the record moves to it; at `4Δ·s + 2Δ` the vote enters and nothing
-- else happens.
#guard onMessageSummary
    { forkNode 3 [] [] with pool := [vt 0 3 105 12, vt 1 3 105 12], votedSlot := some 3 } true 12 3
    ⟨2, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 12), (1, 3, 105, 12), (2, 3, 105, 12)], [(105, 3, true, 5)], 105,
    some 3, none)
#guard onMessageSummary
    { forkNode 3 [] [] with pool := [vt 0 3 105 12, vt 1 3 105 12], votedSlot := some 3 } true 14 3
    ⟨2, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 12), (1, 3, 105, 12), (2, 3, 105, 14)], [], 100, some 3, none)
-- The voting transition after the admission: at the start of the slot the head is the block 105
-- of the slot, and the node votes for it; its vote enters the pool after the vote of the
-- message. When the message is that vote of the node, the pool holds it once. Without the vote
-- permission `voted_slot` is written and no vote is emitted. With the block 105 of the slot 1
-- the head is not of the slot, and before `4Δ·s + Δ` the node does not vote.
#guard onMessageSummary (forkNode 3 [] []) true 12 3 ⟨0, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 12), (2, 3, 105, 12)], [], 100, some 3, some (2, 3, 105))
#guard onMessageSummary (forkNode 3 [] []) true 12 3 ⟨2, 3, 105⟩ ==
  some (3, [], [(2, 3, 105, 12)], [], 100, some 3, some (2, 3, 105))
#guard onMessageSummary (forkNode 3 [] []) false 12 3 ⟨0, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 12)], [], 100, some 3, none)
#guard onMessageSummary (forkNode 1 [] []) true 12 3 ⟨0, 3, 105⟩ ==
  some (3, [], [(0, 3, 105, 12)], [], 100, none, none)
-- A vote of the slot 2 admitted at `4Δ·s + Δ` is after the vote freeze, too late for the view
-- of the voting transition of the call: the lock of the slot 1 on the block 101 is not moved by
-- the one vote the view has, and the node votes for the block 101.
#guard onMessageSummary (forkNode 1 [⟨101, 1, true, 9⟩] [vt 0 2 105 5]) true 13 3 ⟨1, 2, 105⟩ ==
  some (3, [(0, 2, 105, 5), (1, 2, 105, 13)], [(2, 3, 101, 13)], [(101, 1, true, 9)], 100, some 3,
    some (2, 3, 101))
-- The capacity of a pool: a 17th vote of the pool of the slot before, or of the pool of the
-- slot `m`, is rejected; a 16th is admitted, and a full pool does not reject a vote of another
-- slot.
#guard (onMessageSummary (forkNode 3 [] ((List.range 16).map fun i => vt 0 2 (200 + i) 5)) true 14
  3 ⟨1, 2, 105⟩).isNone
#guard (onMessageSummary (forkNode 3 [] ((List.range 15).map fun i => vt 0 2 (200 + i) 5)) true 14
  3 ⟨1, 2, 105⟩).map (·.2.1.length) == some 16
#guard (onMessageSummary (forkNode 3 [] ((List.range 16).map fun i => vt 0 2 (200 + i) 5)) true 14
  3 ⟨1, 1, 105⟩).map (·.2.1.length) == some 16
#guard (onMessageSummary
  { forkNode 3 [] [] with pool := (List.range 16).map fun i => vt 0 3 (200 + i) 12 } true 14 3
  ⟨1, 3, 105⟩).isNone
#guard (onMessageSummary
  { forkNode 3 [] [] with pool := (List.range 15).map fun i => vt 0 3 (200 + i) 12 } true 14 3
  ⟨1, 3, 105⟩).map (·.2.2.1.length) == some 16
-- The capacity of the locks: with 16 locks on the block 101 the highest live lock vetoes the
-- block 105, so the optimistic confirmation writes its lock on genesis, the 17th lock, and the
-- call is rejected; with 15 locks it is the 16th.
#guard (onMessageSummary
  { forkNode 3 [] [] with
    locks := (List.range 16).map fun i => ⟨101, i, false, 9⟩
    pool := [vt 0 3 105 12, vt 1 3 105 12]
    votedSlot := some 3 } true 12 3 ⟨2, 3, 105⟩).isNone
#guard (onMessageSummary
  { forkNode 3 [] [] with
    locks := (List.range 15).map fun i => ⟨101, i, false, 9⟩
    pool := [vt 0 3 105 12, vt 1 3 105 12]
    votedSlot := some 3 } true 12 3 ⟨2, 3, 105⟩).map
  (fun x => (x.2.2.2.1.length, x.2.2.2.1.getLast?)) == some (16, some (100, 3, true, 5))
-- In the slot 0 there is no slot before, and what the value holds as the pool of the slot
-- before is not tested.
#guard (onMessageSummary
  { node 0 with poolBefore := (List.range 17).map fun i => vt 0 0 (200 + i) 1 } true 3 0
  ⟨2, 0, 102⟩).map (fun x => (x.2.1.length, x.2.2.1)) ==
  some (17, [(1, 0, 102, 9), (2, 0, 102, 3)])
-- In the slot after `m` the current slot moves, and the pool with it: a vote of the slot 3 then
-- enters the pool of the slot before, and a vote of the slot 4 the new pool. Two slots after `m`
-- both pools are dropped, and a vote of the slot 3 is too old.
#guard onMessageSummary (node 3) true 16 4 ⟨2, 3, 102⟩ ==
  some (4, [(1, 3, 102, 9), (2, 3, 102, 16)], [], [(101, 2, true, 4)], 101, some 3, none)
#guard onMessageSummary (node 3) true 16 4 ⟨2, 4, 102⟩ ==
  some (4, [(1, 3, 102, 9)], [(2, 4, 102, 16)], [(101, 2, true, 4)], 101, some 3, none)
#guard onMessageSummary (node 3) true 20 5 ⟨2, 3, 102⟩ ==
  some (5, [], [], [(101, 2, true, 4)], 101, some 3, none)
-- It rejects a time that is not of the slot (before it, after it), a slot before `m`, a time at
-- the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (acOnMessageExecutable SP3 (node 3) 2 true 15 4 ⟨0, 4, 104⟩).isNone
#guard (acOnMessageExecutable SP3 (node 3) 2 true 20 4 ⟨0, 4, 104⟩).isNone
#guard (acOnMessageExecutable SP3 (node 5) 2 true 16 4 ⟨0, 4, 104⟩).isNone
#guard (acOnMessageExecutable SP3 (node 3) 2 true (2 ^ 62) (2 ^ 60) ⟨0, 4, 104⟩).isNone
#guard (acOnMessageExecutable SP3 (node 3) 2 true (2 ^ 62 - 16) (2 ^ 60 - 4) ⟨0, 4, 104⟩).isNone
-- The last slot that is not rejected for that bound.
#guard (acOnMessageExecutable SP3 (node 3) 2 true (2 ^ 62 - 20) (2 ^ 60 - 5) ⟨0, 4, 104⟩).isSome

-- The node handler of an AC message on the same values: the same admission with the vote of the
-- node after it, the same optimistic confirmation, and each case of rejection.
#guard (nodeOnMessageExecutable SP3 (forkNode 3 [] []) 2 true 12 3 ⟨0, 3, 105⟩).map
    (fun w => (w.1.m, w.1.pool.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)),
      w.1.votedSlot, w.2.map fun y => (y.val.val, y.slot, y.head))) ==
  some (3, [(0, 3, 105, 12), (2, 3, 105, 12)], some 3, some (2, 3, 105))
#guard (nodeOnMessageExecutable SP3
    { forkNode 3 [] [] with pool := [vt 0 3 105 12, vt 1 3 105 12], votedSlot := some 3 } 2 true
    12 3 ⟨2, 3, 105⟩).map
    (fun w => (w.1.locks.map (fun l => (l.block, l.slot, l.fast, l.expiry)),
      w.1.latestConfirmed, w.2.isNone)) ==
  some ([(105, 3, true, 5)], 105, true)
#guard (nodeOnMessageExecutable SP3 (node 3) 2 true 15 4 ⟨0, 4, 104⟩).isNone
#guard (nodeOnMessageExecutable SP3 (node 5) 2 true 16 4 ⟨0, 4, 104⟩).isNone
#guard (nodeOnMessageExecutable SP3 (node 3) 2 true (2 ^ 62) (2 ^ 60) ⟨0, 4, 104⟩).isNone
#guard (nodeOnMessageExecutable SP3 (node 3) 2 true (2 ^ 62 - 16) (2 ^ 60 - 4) ⟨0, 4, 104⟩).isNone
#guard (nodeOnMessageExecutable SP3
  (forkNode 3 [] ((List.range 16).map fun i => vt 0 2 (200 + i) 5)) 2 true 14 3
  ⟨1, 2, 105⟩).isNone

/-! ## The node handler of a block on abstract values -/

/-- What is compared of the result of `nodeOnBlockExecutable` for the validator 2 with the vote
permission: `m`, the roots of the blocks, for each block its `slot`, the number of attestations
it carried, its declared head votes and whether it is stamped with the time `t`, the votes of the
pool of the slot `m` with their times, `voted_slot`, and the vote. -/
def nodeOnBlockSummary (v : AbsNodeValue SP3.n) (t s : Nat) (a : Option (BlockArg SP3.n))
    (d : Option (List (AC.Vote SP3.n × Bool))) :=
  (nodeOnBlockExecutable SP3 v 2 true t s a d).map fun x =>
    (x.1.m, x.1.sigma.blocks.map (fun e => e.1),
      x.1.metadata.map (fun f => (f.slot, f.atts.length,
        f.declared.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)),
        if f.stamp = AC.ETime.of ((t : Int) : Time) then 1 else 0)),
      x.1.pool.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)), x.1.votedSlot,
      x.2.map fun y => (y.val.val, y.slot, y.head))

-- A block 106 of the slot 3 on genesis, received at the start of the slot 3: the FG adds it, its
-- metadata is added and stamped, and the node votes for it at once.
#guard nodeOnBlockSummary (forkNode 1 [] []) 12 3 (blk 106 (some 100) 3 []) (some []) ==
  some (3, [100, 101, 105, 106], [(0, 0, [], 0), (1, 0, [], 0), (1, 0, [], 0), (3, 0, [], 1)],
    [(2, 3, 106, 12)], some 3, some (2, 3, 106))
-- The same block received in the slot 4 is of an earlier slot: it is added and stamped, `m` moves
-- to 4, and the node does not vote before `4Δ·s + Δ`.
#guard nodeOnBlockSummary (forkNode 1 [] []) 16 4 (blk 106 (some 100) 3 []) (some []) ==
  some (4, [100, 101, 105, 106], [(0, 0, [], 0), (1, 0, [], 0), (1, 0, [], 0), (3, 0, [], 1)],
    [], none, none)
-- A block on the block 105 with an attestation and two declared head votes of the slot before, one
-- of them in the support: the metadata holds them.
#guard nodeOnBlockSummary (forkNode 1 [] []) 12 3 (blk 106 (some 105) 3 [att 0 1 100])
    (some [(⟨0, 2, 105⟩, true), (⟨1, 2, 999⟩, false)]) ==
  some (3, [100, 101, 105, 106],
    [(0, 0, [], 0), (1, 0, [], 0), (1, 0, [], 0),
      (3, 1, [(0, 2, 105, true), (1, 2, 999, false)], 1)], [], none, none)
-- As many declared head votes as the capacity are accepted; one more is rejected.
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 106 (some 105) 3 [])
  (some ((List.range 16).map fun i => (⟨0, 2, 200 + i⟩, false)))).isSome
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 106 (some 105) 3 [])
  (some ((List.range 17).map fun i => (⟨0, 2, 200 + i⟩, false)))).isNone
-- It rejects an argument that does not have an abstract value (either of the two), a block of a
-- later slot, and a declared head vote that is not of the slot before that of the block.
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 none (some [])).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 106 (some 105) 3 [])
  none).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 106 (some 105) 4 [])
  (some [])).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 106 (some 105) 3 [])
  (some [(⟨0, 3, 105⟩, true)])).isNone
-- It rejects what the block handler of the FG rejects: a held root, a parent that is not held.
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 105 (some 100) 3 [])
  (some [])).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 12 3 (blk 106 (some 999) 3 [])
  (some [])).isNone
-- It rejects what `ac_on_block` rejects: a time that is not of the slot, a slot before `m`, a
-- time at the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 11 3 (blk 106 (some 105) 3 [])
  (some [])).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true 8 2 (blk 106 (some 105) 2 [])
  (some [])).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true (2 ^ 62) (2 ^ 60)
  (blk 106 (some 105) 3 []) (some [])).isNone
#guard (nodeOnBlockExecutable SP3 (forkNode 1 [] []) 2 true (2 ^ 62 - 16) (2 ^ 60 - 4)
  (blk 106 (some 105) 3 []) (some [])).isNone

/-! ## `ac_on_tick` on abstract values -/

/-- What is compared of the result of `acOnTickExecutable` for the validator 2: `m`, the number of
votes of the pool of the slot before, the votes of the pool of the slot `m` with their times,
`saved`, the locks, `latest_confirmed`, `voted_slot`, and the vote. -/
def onTickSummary (v : AbsNodeValue SP3.n) (mv : Bool) (t s : Nat) :=
  (acOnTickExecutable SP3 v 2 mv t s).map fun w =>
    (w.1.m, w.1.poolBefore.length, w.1.pool.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)),
      w.1.saved, w.1.locks.map (fun l => (l.block, l.slot, l.fast, l.expiry)),
      w.1.latestConfirmed, w.1.votedSlot, w.2.map fun y => (y.val.val, y.slot, y.head))

/-- `saved` with the roots `a` and `b` for the slots `m − 2` and `m − 1`, and none before. -/
def savedLast (a b : Option Nat) : List (Option Nat) :=
  List.replicate (lockWindowLimit - 2) none ++ [a, b]

/-- Two votes of the slot 2 for the block 105, accepted before `4Δ·2 + 2Δ`. -/
def votes105 : List (AC.Vote SP3.n × Time) := [vt 0 2 105 5, vt 1 2 105 6]

-- A tick at the start of the slot, or after `4Δ·s + 2Δ`, changes nothing.
#guard onTickSummary (forkNode 1 [] votes105) true 12 3 ==
  some (3, 2, [], savedLast none none, [], 100, none, none)
#guard onTickSummary (forkNode 1 [] votes105) true 15 3 ==
  some (3, 2, [], savedLast none none, [], 100, none, none)
-- At `4Δ·s + Δ` the voting transition runs: the node votes for the head, and its vote enters
-- the pool. Without the vote permission `voted_slot` is written and no vote is emitted, and a
-- node that has voted in the slot does nothing.
#guard onTickSummary (forkNode 3 [] []) true 13 3 ==
  some (3, 0, [(2, 3, 105, 13)], savedLast none none, [], 100, some 3, some (2, 3, 105))
#guard onTickSummary (forkNode 3 [] []) false 13 3 ==
  some (3, 0, [], savedLast none none, [], 100, some 3, none)
#guard onTickSummary { forkNode 3 [] [] with votedSlot := some 3 } true 13 3 ==
  some (3, 0, [], savedLast none none, [], 100, some 3, none)
-- At `4Δ·s + 2Δ` the confirmation update of the slot 2 runs: two of two voters support the
-- block 105, which is the result. It is saved for the slot 2, the record moves to it, and with
-- two of the three of the committee a fast lock of the slot 2 is written on it. The saved result
-- of the slot 1 is none, so there is no slow lock.
#guard onTickSummary (forkNode 1 [] votes105) true 14 3 ==
  some (3, 2, [], savedLast none (some 105), [(105, 2, true, 4)], 105, none, none)
-- One voter is a strict majority of one, and is less than half of the committee: the result is
-- saved and the record moves, with no lock.
#guard onTickSummary (forkNode 1 [] [vt 0 2 105 5]) true 14 3 ==
  some (3, 1, [], savedLast none (some 105), [], 105, none, none)
-- No result: the block 105 is of a later slot than the votes, so they are not resolved; one of
-- the two votes was accepted after `4Δ·2 + 2Δ`; one of the two voters has a second vote. None
-- is saved for the slot 2.
#guard onTickSummary (forkNode 3 [] votes105) true 14 3 ==
  some (3, 2, [], savedLast none none, [], 100, none, none)
#guard onTickSummary (forkNode 1 [] [vt 0 2 105 5, vt 1 2 105 11]) true 14 3 ==
  some (3, 2, [], savedLast none none, [], 100, none, none)
#guard onTickSummary (forkNode 1 [] (votes105 ++ [vt 1 2 101 6])) true 14 3 ==
  some (3, 3, [], savedLast none none, [], 100, none, none)
-- The slow lock: with `k` = 2 the test reads the saved result of the slot 1 alone. When it is
-- the block 105 a slow lock of the slot 2 is written on the block 105, to expire with the slot
-- 4; when it is the block 101, which the block 105 does not extend, or when the block 105 is
-- saved for the slot 0 alone, there is none.
#guard onTickSummary { forkNode 1 [] votes105 with saved := savedLast (some 105) none } true 14 3 ==
  some (3, 2, [], savedLast (some 105) (some 105), [(105, 2, true, 4), (105, 2, false, 4)], 105,
    none, none)
#guard onTickSummary { forkNode 1 [] votes105 with saved := savedLast (some 101) none } true 14 3 ==
  some (3, 2, [], savedLast (some 101) (some 105), [(105, 2, true, 4)], 105, none, none)
#guard (onTickSummary
  { forkNode 1 [] votes105 with saved := List.replicate 5 none ++ [some 105, none, none] } true 14
  3).map (·.2.2.2.2.1) == some [(105, 2, true, 4)]
-- The veto: the highest live lock is on the block 101, which conflicts with the block 105. The
-- result is saved, the record stays, and no lock is written.
#guard onTickSummary (forkNode 1 [⟨101, 1, true, 9⟩] votes105) true 14 3 ==
  some (3, 2, [], savedLast none (some 105), [(101, 1, true, 9)], 100, none, none)
-- The locks after the update are the live locks: a lock that expired with the slot 2 is dropped.
#guard onTickSummary (forkNode 1 [⟨105, 1, true, 4⟩, ⟨101, 0, false, 2⟩] votes105) true 14 3 ==
  some (3, 2, [], savedLast none (some 105), [(105, 1, true, 4), (105, 2, true, 4)], 105, none,
    none)
-- A node that restarted after the start of the slot before has not joined: nothing happens. A
-- restart at that start is early enough.
#guard onTickSummary { forkNode 1 [] votes105 with restartTime := some 9 } true 14 3 ==
  some (3, 2, [], savedLast none none, [], 100, none, none)
#guard onTickSummary { forkNode 1 [] votes105 with restartTime := some 8 } true 14 3 ==
  some (3, 2, [], savedLast none (some 105), [(105, 2, true, 4)], 105, none, none)
-- In the slot after `m` the current slot moves, and the pool and `saved` with it: the update of the
-- slot 3 counts the vote of the slot 3 for the block 102, saves that block, moves the record to it,
-- and writes a slow lock on the block 101, which the saved result of the slot 2 extends. Two slots
-- after `m` the pool of the slot 4 is empty: none is saved.
#guard onTickSummary (node 3) true 18 4 ==
  some (4, 1, [], savedLast (some 101) (some 102), [(101, 2, true, 4), (101, 3, false, 5)], 102,
    some 3, none)
#guard onTickSummary (node 3) true 22 5 ==
  some (5, 0, [], List.replicate 5 none ++ [some 101, none, none], [(101, 2, true, 4)], 101,
    some 3, none)
-- In the slot 0 there is no slot before, and no update.
#guard onTickSummary (node 0) true 2 0 ==
  some (0, 1, [(1, 0, 102, 9)], savedLast none (some 101), [(101, 2, true, 4)], 101, some 0, none)
-- The capacity of the locks: with 16 locks the new fast lock is the 17th, and the call is
-- rejected; with 15 locks it is the 16th.
#guard (onTickSummary (forkNode 1 ((List.range 16).map fun i => ⟨105, i, false, 9⟩) votes105) true
  14 3).isNone
#guard (onTickSummary (forkNode 1 ((List.range 15).map fun i => ⟨105, i, false, 9⟩) votes105) true
  14 3).map (fun x => (x.2.2.2.2.1.length, x.2.2.2.2.1.getLast?)) ==
  some (16, some (105, 2, true, 4))
-- The capacity of a pool: the vote of the node is the 17th of the pool, and the call is
-- rejected; with 15 votes it is the 16th.
#guard (onTickSummary
  { forkNode 3 [] [] with pool := (List.range 16).map fun i => vt 0 3 (200 + i) 12 } true 13
  3).isNone
#guard (onTickSummary
  { forkNode 3 [] [] with pool := (List.range 15).map fun i => vt 0 3 (200 + i) 12 } true 13
  3).map (·.2.2.1.length) == some 16
-- It rejects a time that is not of the slot (before it, after it), a slot before `m`, a time at
-- the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (acOnTickExecutable SP3 (node 3) 2 true 15 4).isNone
#guard (acOnTickExecutable SP3 (node 3) 2 true 20 4).isNone
#guard (acOnTickExecutable SP3 (node 5) 2 true 16 4).isNone
#guard (acOnTickExecutable SP3 (node 3) 2 true (2 ^ 62) (2 ^ 60)).isNone
#guard (acOnTickExecutable SP3 (node 3) 2 true (2 ^ 62 - 16) (2 ^ 60 - 4)).isNone
-- The last slot that is not rejected for that bound.
#guard (acOnTickExecutable SP3 (node 3) 2 true (2 ^ 62 - 20) (2 ^ 60 - 5)).isSome

/-! ## The node handler of a tick on abstract values -/

/-- What is compared of the result of `nodeOnTickExecutable` for the validator 2 and the proposer
`pr` of the slot: `m`, the roots of the blocks, for each block its `slot`, the number of
attestations it carried and the number of its declared head votes, the heights of the record, the
votes of the pool of the slot `m` with their times, `voted_slot`, the locks, the votes, the block
proposed (its `root`, `parent`, `slot`, proposer, the number of its attestations, and the numbers of
the votes of the two lists of its AC payload), the root `ac_to_fg` returned, and the attestation. -/
def tickSummary (v : AbsNodeValue SP3.n) (pr : Fin 3) (mv fd : Bool) (t s d : Nat) :=
  (nodeOnTickExecutable SP3 v 2 pr mv fd t s d).map fun w =>
    (w.1.m, w.1.sigma.blocks.map (fun e => e.1),
      w.1.metadata.map (fun f => (f.slot, f.atts.length, f.declared.length)),
      w.1.record.map (fun it => (it.height, it.target, it.lock, it.timeouts)),
      w.1.pool.map (fun y => (y.1.val.val, y.1.slot, y.1.head, y.2)), w.1.votedSlot,
      w.1.locks.map (fun l => (l.block, l.slot, l.fast, l.expiry)),
      w.2.1.map (fun y => (y.val.val, y.slot, y.head)),
      w.2.2.1.map (fun y => (y.1.root, y.1.parent, y.1.slot, y.1.proposer.val, y.1.atts.length,
        y.2.1.length, y.2.2.length)),
      w.2.2.2.1,
      w.2.2.2.2.map (fun a => (a.val.val, a.h, a.T, a.timeout, a.fin)))

/-- The value of 14 with two votes of the slot 2 for the block 105 and a live fast lock of the
slot 2 on it: `ac_to_fg` returns the block 105. -/
def locked : AbsNodeValue SP3.n := forkNode 1 [⟨105, 2, true, 9⟩] votes105

/-- A value with the heights `l` of the record. -/
def withRecord (l : List RecordItem) (v : AbsNodeValue SP3.n) : AbsNodeValue SP3.n :=
  { v with record := l }

-- At the start of the slot 3 the proposer proposes: `ac_proposal` gives the parent 105 and the two
-- votes as the payload, the block has the digest 777 as its root, the node handler of a block adds
-- it with its metadata, and the node votes for it at once. The FG update is not due.
#guard tickSummary (forkNode 1 [] votes105) 2 true false 12 3 777 ==
  some (3, [100, 101, 105, 777], [(0, 0, 0), (1, 0, 0), (1, 0, 0), (3, 2, 2)], [],
    [(2, 3, 777, 12)], some 3, [], [(2, 3, 777)], some (777, some 105, 3, 2, 2, 2, 2), none, none)
-- A validator that is not the proposer of the slot does nothing at the start of the slot.
#guard tickSummary (forkNode 1 [] votes105) 1 true false 12 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [], [], none, [], [], none, none,
    none)
-- At `4Δ·s + Δ` the tick of the AC votes for the head; nobody proposes after the start of the
-- slot; with no fast lock `ac_to_fg` returns no block.
#guard tickSummary (forkNode 1 [] votes105) 2 true true 13 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [], [(2, 3, 105, 13)], some 3, [],
    [(2, 3, 105)], none, none, none)
-- At `4Δ·s + 2Δ` the confirmation update writes a fast lock on the block 105, `ac_to_fg` returns
-- that block, and the attestation duty signs a target vote at the height 1 and records it.
#guard tickSummary (forkNode 1 [] votes105) 2 true true 14 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [(1, some 100, none, [])], [],
    none, [(105, 2, true, 4)], [], none, some 105, some (2, 1, 100, false, none))
-- All the steps in one tick: the proposal with the vote of the node, and the attestation.
#guard tickSummary locked 2 true true 12 3 777 ==
  some (3, [100, 101, 105, 777], [(0, 0, 0), (1, 0, 0), (1, 0, 0), (3, 2, 2)],
    [(1, some 100, none, [])], [(2, 3, 777, 12)], some 3, [(105, 2, true, 9)], [(2, 3, 777)],
    some (777, some 105, 3, 2, 2, 2, 2), some 105, some (2, 1, 100, false, none))
-- Without the vote permission the node does not vote; the attestation is signed all the same.
#guard tickSummary locked 0 false true 13 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [(1, some 100, none, [])], [],
    some 3, [(105, 2, true, 9)], [], none, some 105, some (2, 1, 100, false, none))
-- The record: with the target of the entry at the height there is no attestation; with another
-- target it is a timeout, whose root is recorded; with another lock there is none.
#guard tickSummary (withRecord [⟨1, some 100, none, []⟩] locked) 0 true true 15 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [(1, some 100, none, [])], [],
    none, [(105, 2, true, 9)], [], none, some 105, none)
#guard tickSummary (withRecord [⟨1, some 999, none, [5]⟩] locked) 0 true true 15 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [(1, some 999, none, [5, 100])],
    [], none, [(105, 2, true, 9)], [], none, some 105, some (2, 1, 100, true, none))
#guard tickSummary (withRecord [⟨1, none, some 999, []⟩] locked) 0 true true 15 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)], [(1, none, some 999, [])], [],
    none, [(105, 2, true, 9)], [], none, some 105, none)
-- The capacities of the record: a timeout at a height with two roots of timeouts is rejected; a
-- new height is the fourth of the record, and is rejected as the fifth.
#guard (nodeOnTickExecutable SP3 (withRecord [⟨1, some 999, none, [5, 6]⟩] locked) 2 0 true true 15
  3 777).isNone
#guard tickSummary (withRecord [⟨5, none, some 1, []⟩, ⟨6, none, some 1, []⟩,
    ⟨7, none, some 1, []⟩] locked) 0 true true 15 3 777 ==
  some (3, [100, 101, 105], [(0, 0, 0), (1, 0, 0), (1, 0, 0)],
    [(5, none, some 1, []), (6, none, some 1, []), (7, none, some 1, []),
      (1, some 100, none, [])], [], none, [(105, 2, true, 9)], [], none, some 105,
    some (2, 1, 100, false, none))
#guard (nodeOnTickExecutable SP3 (withRecord [⟨5, none, some 1, []⟩, ⟨6, none, some 1, []⟩,
  ⟨7, none, some 1, []⟩, ⟨8, none, some 1, []⟩] locked) 2 0 true true 15 3 777).isNone
-- A proposal whose digest is a root the concrete state holds is rejected (the FG refuses the
-- block), and one whose payload declares more head votes than the capacity; as many as the capacity
-- pass.
#guard (nodeOnTickExecutable SP3 locked 2 2 true true 12 3 105).isNone
#guard (nodeOnTickExecutable SP3 (forkNode 1 [] ((List.range 17).map fun i => vt 0 2 (200 + i) 5)) 2
  2 true false 12 3 777).isNone
#guard (nodeOnTickExecutable SP3 (forkNode 1 [] ((List.range 16).map fun i => vt 0 2 (200 + i) 5)) 2
  2 true false 12 3 777).isSome
-- It rejects what `ac_on_tick` rejects: a time that is not of the slot, a slot before `m`, a time
-- at the upper bound on times, and a slot whose `4Δ·(s + k + 2)` reaches that bound.
#guard (nodeOnTickExecutable SP3 locked 2 2 true true 11 3 777).isNone
#guard (nodeOnTickExecutable SP3 locked 2 2 true true 8 2 777).isNone
#guard (nodeOnTickExecutable SP3 locked 2 2 true true (2 ^ 62) (2 ^ 60) 777).isNone
#guard (nodeOnTickExecutable SP3 locked 2 2 true true (2 ^ 62 - 16) (2 ^ 60 - 4) 777).isNone

/-! ## The procedure of the FG frame -/

/-- A concrete state with the blocks `bs`, the oldest first (for each its `root`, its `parent` and
the height `h` of its chain state), the roots `F` and `J`, and `hj` and `hmax`: the initial concrete
state with these quadwords written. -/
def frameState (bs : List (Nat × Option Nat × Nat)) (F J hj hmax : Nat) : List UInt8 :=
  writes (initState 100).bytes <|
    ([(attQwords, bs.length), (attQwords + 1, F), (attQwords + 2, J), (attQwords + 3, hj),
      (attQwords + 4, hmax)] ++
     (bs.zipIdx.flatMap fun (b, i) =>
       [(blockAt i, b.1), (blockAt i + 1, if b.2.1.isSome then 1 else 0),
        (blockAt i + 2, b.2.1.getD 0), (blockAt i + 5, b.2.2)])).map
      fun e => (e.1, BitVec.ofNat 64 e.2)

/-- One call of `toFrame` with the concrete state `B` at `0x10000` and a frame output at `0x900000`
whose bytes are all 7: `rax` at the return address `0x2000`, and the quadwords of the frame output
then. -/
def frameCall (B : List UInt8) : Except String (Nat × List Nat) :=
  let exe := Program.fakeLayout toFrameProg
  let := exe.labels
  let mem := Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
    (List.replicate (8 * frameQwords) (7 : UInt8))
  let data : MachineData :=
    { dmem := Mem.storeInt mem 0x8000 8 0x2000
      regs := { rdi := 0x10000, rsi := 0x900000, rsp := 0x8000 } }
  (Executable.eval exe { data, pc := Kraken.Labels.label! "toFrame" }
    (fun st => st.pc = 0x2000)).map
    fun s => (s.data.regs.rax.toNat, (List.range frameQwords).map fun i =>
      ((s.data.dmem.loadInt (0x900000 + .ofNat 64 (8 * i)) 8).getD 0).toNat)

/-- The quadwords of a frame output that holds the frame `w`, after a call that started from bytes
that are all 7: the quadwords the frame has no item for are not written. -/
def frameQwordsOf (w : FrameValue) : List Nat :=
  let rest := 0x0707070707070707
  let tree := w.tree.flatMap fun e => [e.1, if e.2.isSome then 1 else 0, e.2.getD 0]
  let heads := w.viableHeads
  [w.tree.length, w.F, w.viableHeads.length] ++ tree ++
    List.replicate (frameItemQwords * blockCapacity - tree.length) rest ++ heads ++
    List.replicate (blockCapacity - heads.length) rest

/-- The call of `toFrame` on the concrete state `B` returns 1 and leaves the frame output that holds
`toFrameExecutable` of the abstract value of `B`; that frame is also returned, to be compared. -/
def frameRun (B : List UInt8) : Bool × List (Nat × Option Nat) × Nat × List Nat :=
  let w := toFrameExecutable (absValue 3 B)
  (frameCall B == .ok (1, frameQwordsOf w), frameSummary w)

-- The initial concrete state: the tree is genesis, which is viable.
#guard frameRun (initState 100).bytes == (true, [(100, none)], 100, [100])
-- Two forks, with `F` at the block 101: genesis and the block 105 are not blocks of the tree. The
-- block 103 is viable by its height (`hmax` is 4). The blocks 102, 104 and 106 are one below, and
-- `hj + 1 < hmax` is false: the first two are viable because `J`, the block 102, is their
-- ancestor, and the block 106 is not. The block 101 is two below.
#guard frameRun (frameState [(100, none, 1), (101, some 100, 2), (105, some 100, 1),
    (102, some 101, 3), (103, some 102, 4), (104, some 102, 3), (106, some 101, 3)] 101 102 3 4)
  == (true, [(106, some 101), (104, some 102), (103, some 102), (102, some 101), (101, some 100)],
      101, [102, 103, 104])
-- The same blocks with `hj` 2: now `hj + 1 < hmax`, and the block 106 is viable too.
#guard frameRun (frameState [(100, none, 1), (101, some 100, 2), (105, some 100, 1),
    (102, some 101, 3), (103, some 102, 4), (104, some 102, 3), (106, some 101, 3)] 101 102 2 4)
  == (true, [(106, some 101), (104, some 102), (103, some 102), (102, some 101), (101, some 100)],
      101, [102, 103, 104, 106])

/-! ## The procedure of the attestation duty -/

/-- A concrete state for the attestation duty: the blocks `bs`, the oldest first (for each its
`root`, and of its chain state `h`, `Th`, `J`, `hj` and the pending pair, if it has one), and the
heights `rs` of the record (for each the height, its `target`, its `lock` and the roots of its
timeouts): the initial concrete state with these quadwords written. -/
def attestState (bs : List (Nat × Nat × Nat × Nat × Nat × Option (Nat × Nat)))
    (rs : List (Nat × Option Nat × Option Nat × List Nat)) : List UInt8 :=
  writes (initState 100).bytes <|
    ([(attQwords, bs.length), (recordAt, rs.length)] ++
     (bs.zipIdx.flatMap fun ((root, h, Th, J, hj, p), i) =>
       [(blockAt i, root), (blockAt i + 5, h), (blockAt i + 6, Th), (blockAt i + 8, J),
        (blockAt i + 9, hj), (blockAt i + 12, if p.isSome then 1 else 0),
        (blockAt i + 13, (p.map (·.1)).getD 0), (blockAt i + 14, (p.map (·.2)).getD 0)]) ++
     (rs.zipIdx.flatMap fun ((height, t, l, ts), i) =>
       [(recordItemAt i, height), (recordItemAt i + 1, if t.isSome then 1 else 0),
        (recordItemAt i + 2, t.getD 0), (recordItemAt i + 3, if l.isSome then 1 else 0),
        (recordItemAt i + 4, l.getD 0), (recordItemAt i + 5, ts.length)] ++
       ts.zipIdx.map fun (x, k) => (recordItemAt i + 6 + k, x))).map
      fun e => (e.1, BitVec.ofNat 64 e.2)

/-- The calls `l` of `attest` for three validators (for each the validator and the root of the
source), in order, with the concrete state `B` at `p` and an attestation output at `0x900000` whose
bytes are all 7 before each call: for each call `rax` at the return address `0x2000` and the
quadwords of the attestation output, and at the end the heights of the record of the concrete
state. -/
def attestCalls (B : List UInt8) (l : List (Nat × Nat)) (p : BitVec 64 := 0x10000) :
    Except String (List (Nat × List Nat) × List (Nat × Option Nat × Option Nat × List Nat)) := do
  let exe := Program.fakeLayout (attestProg 3)
  let := exe.labels
  let mut m : Mem 64 := B.At p
  let mut rs := []
  for (v, src) in l do
    let mem := Mem.storeBytes m 0x900000 (List.replicate (8 * itemQwords) (7 : UInt8))
    let data : MachineData :=
      { dmem := Mem.storeInt mem 0x8000 8 0x2000
        regs := { rdi := .ofBitVec p, rsi := .ofNat v, rdx := .ofNat src, rcx := 0x900000,
                  rsp := 0x8000 } }
    let s ← Executable.eval exe { data, pc := Kraken.Labels.label! "attest" }
      (fun st => st.pc = 0x2000)
    m := s.data.dmem
    rs := rs ++ [(s.data.regs.rax.toNat, (List.range itemQwords).map fun i =>
      ((m.loadInt (0x900000 + .ofNat 64 (8 * i)) 8).getD 0).toNat)]
  let q (j : Nat) : Nat := ((m.loadInt (p + .ofNat 64 (8 * j)) 8).getD 0).toNat
  let opt (j : Nat) : Option Nat := if q j = 0 then none else some (q (j + 1))
  return (rs, (List.range (q recordAt)).map fun i =>
    (q (recordItemAt i), opt (recordItemAt i + 1), opt (recordItemAt i + 3),
      (List.range (q (recordItemAt i + 5))).map fun k => q (recordItemAt i + 6 + k)))

/-- The six quadwords of an attestation output no call wrote. -/
def unwritten : List Nat := List.replicate itemQwords 0x0707070707070707

-- A source whose `Th` no block has: rejected. A target vote at a new height whose previous height
-- is justified; the record has the target of the pair there, but also a timeout: no finality
-- pair. A target vote at a height entered by a timeout, with a pending pair at that very height:
-- one new height holds the target and the lock. A vote that needs two new heights when the record
-- has room for one: rejected. A target vote without a finality pair, the fourth height. The
-- rejected call again.
#guard (attestCalls
    (attestState [(100, 1, 100, 100, 0, none), (101, 2, 101, 100, 1, none),
      (102, 2, 555, 100, 1, none), (103, 3, 103, 0, 0, some (3, 77)),
      (104, 5, 104, 101, 4, none)] [(4, some 101, none, [9])])
    [(0, 102), (0, 104), (1, 103), (2, 101), (2, 100), (2, 101)]).toOption
  == some ([(0, unwritten), (2, [0, 5, 104, 0, 0, 0]), (2, [1, 3, 103, 2, 3, 77]), (0, unwritten),
      (2, [2, 1, 100, 0, 0, 0]), (0, unwritten)],
    [(4, some 101, none, [9]), (5, some 104, none, []), (3, some 103, some 77, []),
      (1, some 100, none, [])])
-- A timeout at a height the record has, as the second root, with a finality pair at a new height;
-- then no attestation: the root is among the timeouts.
#guard (attestCalls
    (attestState [(100, 1, 100, 100, 0, none), (101, 2, 101, 100, 1, none)]
      [(2, some 7, none, [8])])
    [(0, 101), (0, 101), (3, 101), (0, 999)]).toOption
  == some ([(2, [0, 2, 101, 3, 1, 100]), (1, unwritten), (0, unwritten), (0, unwritten)],
    [(2, some 7, none, [8, 101]), (1, none, some 100, [])])

-- Two items of the record with the same height, which the representation invariant does not rule
-- out: the `target`, the `lock` and the root of a timeout go into both, and a timeout is rejected
-- when one of the two has no room for its root.
#guard (attestCalls
    (attestState [(100, 1, 100, 100, 0, none), (101, 2, 101, 100, 1, none)]
      [(1, none, none, []), (1, none, none, [])])
    [(0, 100), (0, 101)]).toOption
  == some ([(2, [0, 1, 100, 0, 0, 0]), (2, [0, 2, 101, 2, 1, 100])],
    [(1, some 100, some 100, []), (1, some 100, some 100, []), (2, some 101, none, [])])
#guard (attestCalls
    (attestState [(100, 1, 100, 100, 0, none), (101, 2, 101, 100, 1, none)]
      [(2, some 7, none, [8]), (2, some 7, none, [8])])
    [(0, 101), (0, 101)]).toOption
  == some ([(2, [0, 2, 101, 3, 1, 100]), (1, unwritten)],
    [(2, some 7, none, [8, 101]), (2, some 7, none, [8, 101]), (1, none, some 100, [])])
#guard (attestCalls
    (attestState [(100, 1, 100, 100, 0, none), (101, 2, 101, 100, 1, none)]
      [(2, some 7, none, [8]), (2, some 7, none, [8, 8])])
    [(0, 101)]).toOption
  == some ([(0, unwritten)], [(2, some 7, none, [8]), (2, some 7, none, [8, 8])])
-- The concrete state where the first item of the record is at the address 0: a pointer to an item
-- can be 0.
#guard (attestCalls
    (attestState [(100, 1, 100, 100, 0, none), (101, 2, 101, 100, 1, none)]
      [(2, some 7, none, [8])])
    [(0, 101), (0, 101)] (0 - BitVec.ofNat 64 (8 * recordItemAt 0))).toOption
  == some ([(2, [0, 2, 101, 3, 1, 100]), (1, unwritten)],
    [(2, some 7, none, [8, 101]), (1, none, some 100, [])])

/-! ## The procedure of the restart of the AC -/

/-- A concrete state for the restart: the blocks of the forks above with `F` at the block 101, each
with the slot 1 and received at the time 7; and a part of `𝒜` in the slot `m` with a vote in each
pool, a `saved`, a lock, a `voted_slot` and no `restart_time`. -/
def restartState (m : Nat) : List UInt8 :=
  writes (frameState [(100, none, 1), (101, some 100, 2), (105, some 100, 1), (102, some 101, 3),
      (103, some 102, 4), (104, some 102, 3), (106, some 105, 3)] 101 102 3 4) <|
    ([(acAt, m), (poolAt 0, 1), (poolAt 0 + 1, 0), (poolAt 0 + 2, 101), (poolAt 0 + 3, 5),
      (poolAt 1, 1), (poolAt 1 + 1, 1), (poolAt 1 + 2, 102), (poolAt 1 + 3, 9),
      (savedAt + 14, 1), (savedAt + 15, 101), (locksAt, 1), (locksAt + 1, 101), (locksAt + 2, 2),
      (locksAt + 3, 1), (locksAt + 4, 4), (latestConfirmedAt, 101), (votedSlotAt, 1),
      (votedSlotAt + 1, m)] ++
     (List.range 7).flatMap fun i =>
       [(metaAt i, 1), (metaAt i + metaStampAt, 1), (metaAt i + metaStampAt + 1, 7)]).map
      fun (e : Nat × Nat) => (e.1, BitVec.ofNat 64 e.2)

/-- What is compared of a value with all its parts after a restart at the time `t`: what
`nodeSummary` gives, the slots of the blocks, and the number of heights of the record. -/
def restartSummary (t : Nat) (v : AbsNodeValue SP3.n) :=
  (nodeSummary t v, v.metadata.map (·.slot), v.record.length)

/-- The calls `l` of the procedure `prog`, from its label `entry` (for each the time `t` and the
slot `s`), in order, with the concrete state `B` at `0x10000`: for each call `rax` at the return
address `0x2000`, and whether the concrete state then is what the function `value` says for the
concrete state before, the value it returns when `rax` is 1 and the same concrete state when it
rejects and `rax` is 0. Only the parts after the part of `Σ` are read back from the memory (the
procedure has no instruction that writes before them; on real hardware the caller compares the whole
concrete state). -/
def restartCallsOf (prog : Program) (entry : String)
    (value : AbsNodeValue SP3.n → Nat → Nat → Option (AbsNodeValue SP3.n)) (B : List UInt8)
    (l : List (Nat × Nat)) : Except String (List (Nat × Bool)) := do
  let exe := Program.fakeLayout prog
  let := exe.labels
  let mut m : Mem 64 := Mem.storeInt (B.At (0x10000 : BitVec 64)) 0x8000 8 0x2000
  let mut B := B
  let mut rs := []
  for (t, s) in l do
    let data : MachineData :=
      { dmem := m, regs := { rdi := 0x10000, rsi := .ofNat t, rdx := .ofNat s, rsp := 0x8000 } }
    let st ← Executable.eval exe { data, pc := Kraken.Labels.label! entry }
      (fun st => st.pc = 0x2000)
    m := st.data.dmem
    let B' := B.take (8 * sigmaQwords) ++
      (List.range (stateBytes - 8 * sigmaQwords)).map fun i =>
        (m[(0x10000 + BitVec.ofNat 64 (8 * sigmaQwords + i) : BitVec 64)]?).getD 0
    let r := st.data.regs.rax.toNat
    let ok := match r, value (absNodeValue 3 B) t s with
      | 1, some v => restartSummary t (absNodeValue 3 B') == restartSummary t v
      | 0, none => B'.drop (8 * sigmaQwords) == B.drop (8 * sigmaQwords)
      | _, _ => false
    B := B'
    rs := rs ++ [(r, ok)]
  return rs

/-- The calls `l` of `acRestart` for the parameters of `SP3`, checked against `acRestartExecutable`.
-/
def restartCalls :=
  restartCallsOf (acRestartProg 1 SP3.k SP3.genesisRoot) "acRestart" (acRestartExecutable SP3)

/-- The calls `l` of `nodeRestart` for the parameters of `SP3`, checked against
`nodeRestartExecutable`. -/
def nodeRestartCalls :=
  restartCallsOf (nodeRestartProg 1 SP3.k SP3.genesisRoot) "nodeRestart" (nodeRestartExecutable SP3)

-- From the slot 3. Rejected: a time that is not of the slot 4 (before it, after it), a slot before
-- `m`, a time at the upper bound on times, a slot whose `4Δ·(s + k + 2)` reaches that bound, and
-- the 64-bit maximum as the slot and as the time. Then a restart at the time 16, of the slot 4, and
-- one more in the slot `m` itself, at the last time of the slot; a slot before `m` again; and the
-- last slot that is not rejected for the upper bound on times.
#guard restartCalls (restartState 3)
    [(15, 4), (20, 4), (8, 2), (2 ^ 62, 2 ^ 60), (2 ^ 62 - 16, 2 ^ 60 - 4),
      (2 ^ 64 - 4, 2 ^ 64 - 1), (2 ^ 64 - 1, 4), (16, 4), (19, 4), (15, 3),
      (2 ^ 62 - 20, 2 ^ 60 - 5)]
  == .ok [(0, true), (0, true), (0, true), (0, true), (0, true), (0, true), (0, true), (1, true),
    (1, true), (0, true), (1, true)]
-- What the restart at the time 16 leaves: genesis gets −∞, the blocks 101 to 104 of the tree the
-- time 16, and the blocks 105 and 106, which are not in the tree, +∞.
#guard (acRestartExecutable SP3 (absNodeValue 3 (restartState 3)) 16 4).map (restartSummary 16) ==
  some (([100, 101, 105, 102, 103, 104, 106], [0, 1, 2, 1, 1, 1, 2], 4, 0, 0,
    List.replicate lockWindowLimit none, [(101, 2, true, 4)], 101, none, some 16),
    List.replicate 7 1, 0)

/-! ## The procedure of the node handler of a restart -/

-- The same concrete state through the node handler. Rejected: a time that is not of the slot 4, a
-- slot before `m`, and a slot whose `4Δ·(s + k + 2)` reaches the upper bound on times. Then a
-- restart at the time 16, of the slot 4, and one more in the slot `m` itself.
#guard nodeRestartCalls (restartState 3)
    [(15, 4), (8, 2), (2 ^ 62 - 16, 2 ^ 60 - 4), (16, 4), (19, 4)]
  == .ok [(0, true), (0, true), (0, true), (1, true), (1, true)]

/-! ## The subroutines the calls of the AC share -/

/-- One call of a subroutine of `acSubroutines`, from its label `entry`, with the concrete state at
`0x10000`, a block table at `0x900000` and `d` in `rdx`, in the memory `m`: `rax` at the return
address `0x2000`, and the memory then. The stack has room for the return address of one more call.
The call fails when `rdi`, `rsi` or `rsp` is not what the convention of these subroutines says. -/
def subroutineCall (entry : String) (m : Mem 64) (d : Nat) : Except String (Nat × Mem 64) := do
  let exe := Program.fakeLayout acSubroutines
  let := exe.labels
  let data : MachineData :=
    { dmem := Mem.storeInt (Mem.storeInt m 0x7ff8 8 0) 0x8000 8 0x2000
      regs := { rdi := 0x10000, rsi := 0x900000, rdx := .ofNat d, rsp := 0x8000 } }
  let s ← Executable.eval exe { data, pc := Kraken.Labels.label! entry } (fun st => st.pc = 0x2000)
  if s.data.regs.rdi.toNat = 0x10000 ∧ s.data.regs.rsi.toNat = 0x900000 ∧
      s.data.regs.rsp.toNat = 0x8008 then
    return (s.data.regs.rax.toNat, s.data.dmem)
  else throw "a register the subroutines keep was written"

/-- The set of the blocks of the value `v` whose root satisfies `p`, as a quadword of a block
table: the bit `i` for the block at index `i`. -/
def blockSet (v : AbsValue 3) (p : Nat → Bool) : Nat :=
  (v.blocks.zipIdx.map fun e => if p e.1.1 then 2 ^ e.2 else 0).sum

/-- The quadwords of the block table of the value `v`, from the functions on abstract values: for
each block the set of its ancestors (`anc`), the empty sets up to the index that stands for no
block, the tree of the frame (`inFrame`), the viable heads (`toFrameExecutable`), the viable tree
(`inViableTree`) and the ancestor candidates (`ancestorCandidate`). -/
def tableValue (v : AbsValue 3) : List Nat :=
  let own := v.blocks.map fun e => blockSet v fun r => anc v.tree r e.1
  own ++ List.replicate (blockCapacity + 1 - own.length) 0 ++
    [blockSet v (inFrame v), blockSet v fun r => (toFrameExecutable v).viableHeads.contains r,
      blockSet v (inViableTree v), blockSet v (ancestorCandidate v)]

/-- The index of the block of the value `v` with the root `r?`, and `blockCapacity` when there is
no root or no such block. -/
def indexValue (v : AbsValue 3) (r? : Option Nat) : Nat :=
  match r? with
  | some r =>
    let i := (v.blocks.map fun e => e.1).idxOf r
    if i < v.blocks.length then i else blockCapacity
  | none => blockCapacity

/-- The subroutines of `acSubroutines` in kraken's semantics on the concrete state `B`, against the
functions on abstract values for the abstract value of `B`. `blockTable` fills a block table whose
bytes are all 7; its quadwords are returned, with whether they are those of `tableValue`. Then, with
that table: whether `blockIndex` returns the index of the block for each of the roots `roots`;
whether `deepest` returns the index of the block `deepestValue` gives for each of the sets `sets`;
and whether `viableAncestor` returns the index of the block `viableAncestorValue` gives for each
block and for the index that stands for no block. -/
def subroutinesRun (B : List UInt8) (roots sets : List Nat) :
    Except String (List Nat × Bool × Bool × Bool × Bool) := do
  let v := absValue 3 B
  let (_, m) ← subroutineCall ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tableQwords) (7 : UInt8))) 0
  let table := (List.range tableQwords).map fun i =>
    ((m.loadInt (0x900000 + .ofNat 64 (8 * i)) 8).getD 0).toNat
  let mut okIndex := true
  for r in roots do
    let (i, _) ← subroutineCall ".LblockIndex" m r
    okIndex := okIndex && i == indexValue v (some r)
  let mut okDeepest := true
  for S in sets do
    let (i, _) ← subroutineCall ".Ldeepest" m S
    let R := (v.blocks.zipIdx.filter fun e => S.testBit e.2).map fun e => e.1.1
    okDeepest := okDeepest && i == indexValue v (deepestValue v R)
  let mut okAncestor := true
  for j in List.range v.blocks.length ++ [blockCapacity] do
    let (i, _) ← subroutineCall ".LviableAncestor" m j
    okAncestor := okAncestor &&
      i == indexValue v ((v.blocks[j]?).bind fun e => viableAncestorValue v e.1)
  return (table, table == tableValue v, okIndex, okDeepest, okAncestor)

/-- The blocks of two forks, the oldest first: for each its `root`, its `parent` and `h`. -/
def forkBlocks : List (Nat × Option Nat × Nat) :=
  [(100, none, 1), (101, some 100, 2), (105, some 100, 1), (102, some 101, 3),
    (103, some 102, 4), (104, some 102, 3), (106, some 101, 3)]

-- Two forks, with `F` at the block 101, `J` at the block 102, `hj` 3 and `hmax` 4, as for
-- `toFrameProg` above. The set of each block is the block and its ancestors: the block 103, at
-- the index 4, has the blocks at the indices 0, 1, 3 and 4. The tree of the frame is all but
-- genesis and the block 105; the viable heads are the blocks 102, 103 and 104; the viable tree
-- adds the block 101; the ancestor candidates add genesis, an ancestor of `F`. Every set of
-- blocks is given to `deepest`: the blocks 102 and 106 are as deep, and the block 102 has the
-- smaller root; a block outside the tree of the frame has the depth 0. The viable ancestor of the
-- block 106 is the block 101, that of the block 105 is genesis.
#guard subroutinesRun (frameState forkBlocks 101 102 3 4)
  [100, 101, 102, 103, 104, 105, 106, 999, 0]
    (List.range 128)
  == .ok ([1, 3, 5, 11, 27, 43, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122, 56, 58, 59],
    true, true, true, true)
-- The same blocks with `hj` 2: the block 106 is a viable head too.
#guard subroutinesRun (frameState forkBlocks 101 102 2 4) [106] (List.range 128)
  == .ok ([1, 3, 5, 11, 27, 43, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122, 120, 122, 123],
    true, true, true, true)
-- `F` at a root no block has: no block is in the tree of the frame, there is no viable head and
-- no ancestor candidate, each depth is 0, and no block has a viable ancestor.
#guard subroutinesRun (frameState forkBlocks 999 102 3 4) [999] (List.range 128)
  == .ok ([1, 3, 5, 11, 27, 43, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    true, true, true, true)
-- `J` at a root no block has, and `F` at genesis: the blocks 102, 104 and 106, one below `hmax`,
-- are not viable; the viable tree is the chain of the block 103.
#guard subroutinesRun (frameState forkBlocks 100 999 3 4) [] [8, 64, 72, 127]
  == .ok ([1, 3, 5, 11, 27, 43, 67, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 16, 27, 27],
    true, true, true, true)
-- A block whose parent no older block has (the root 555): it has no ancestor but itself, and is
-- not in the tree of the frame. The newer of two siblings has the smaller root: `deepest` returns
-- it for the two. Genesis is one below `hmax` with `hj` below its height: a viable head.
#guard subroutinesRun (frameState [(100, none, 1), (107, some 100, 2), (103, some 100, 2),
    (108, some 555, 2)] 100 100 0 2) [103, 107, 108, 555] (List.range 16)
  == .ok ([1, 3, 5, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7],
    true, true, true, true)
-- The initial concrete state: genesis alone, a viable head.
#guard subroutinesRun (initState 100).bytes [100, 101] [0, 1]
  == .ok ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], true, true, true, true)
-- A concrete state that is full: one chain of sixteen blocks, with `F` at the third and the last
-- block the one viable head. The set of the last block is all the blocks, and its depth is 14.
#guard ((subroutinesRun
    (frameState ((List.range 16).map fun i => (100 + i, if i = 0 then none else some (99 + i),
      i + 1)) 102 999 15 16) [100, 115, 116] [2 ^ 16 - 1, 2 ^ 15, 3, 2 ^ 15 - 1, 7]).map
    fun r => (r.1.take 3 ++ r.1.drop 15, r.2))
  == .ok ([1, 3, 7, 2 ^ 16 - 1, 0, 2 ^ 16 - 4, 2 ^ 15, 2 ^ 16 - 4, 2 ^ 16 - 1],
    true, true, true, true)

/-! ## The subroutines the calls of the AC share: the slot, the locks and the block of `ac_to_fg` -/

/-- The number of quadwords of a block table with the view table and the lock table after it. -/
def tablesQwords : Nat := tableQwords + viewQwords + lockTableQwords

/-- One call of a subroutine of `prog`, from its label `entry`, the concrete state at `0x10000`,
a block table at `0x900000`, `d` in `rdx` and `c` in `rcx`, in the memory `m`: `rax` and `rdx` at
the return address `0x2000`, and the memory then. The stack has room for eight more quadwords below
the return address. The call fails when `rdi`, `rsi`, `rsp`, `rbx` or `r12` is not what the
convention of these subroutines says. -/
def subroutineCallOf (prog : Program) (entry : String) (m : Mem 64) (d c : Nat) :
    Except String (Nat × Nat × Mem 64) := do
  let exe := Program.fakeLayout prog
  let := exe.labels
  let stack := (List.range 8).foldl
    (fun m i => Mem.storeInt m (0x7ff8 - .ofNat 64 (8 * i)) 8 0) m
  let data : MachineData :=
    { dmem := Mem.storeInt stack 0x8000 8 0x2000
      regs := { rdi := 0x10000, rsi := 0x900000, rdx := .ofNat d, rcx := .ofNat c, rsp := 0x8000,
                rbx := 0xb, r12 := 0xc } }
  let s ← Executable.eval exe { data, pc := Kraken.Labels.label! entry } (fun st => st.pc = 0x2000)
  if s.data.regs.rdi.toNat = 0x10000 ∧ s.data.regs.rsi.toNat = 0x900000 ∧
      s.data.regs.rsp.toNat = 0x8008 ∧ s.data.regs.rbx.toNat = 0xb ∧
      s.data.regs.r12.toNat = 0xc then
    return (s.data.regs.rax.toNat, s.data.regs.rdx.toNat, s.data.dmem)
  else throw "a register the subroutines keep was written"

/-- The concrete state `B` with the parts after the part of `Σ` read back from the memory `m`. -/
def stateOf (B : List UInt8) (m : Mem 64) : List UInt8 :=
  B.take (8 * sigmaQwords) ++
    (List.range (stateBytes - 8 * sigmaQwords)).map fun i =>
      (m[(0x10000 + BitVec.ofNat 64 (8 * sigmaQwords + i) : BitVec 64)]?).getD 0

/-- What is compared of a value with all its parts around the move of `m`: `m`, the votes of the
two pools with their times, `saved`, the locks, `latest_confirmed`, `voted_slot` and
`restart_time`. -/
def advanceSummary (v : AbsNodeValue 3) :=
  let votes := fun (l : List (AC.Vote 3 × Time)) => l.map fun x => (x.1.val.val, x.1.slot,
    x.1.head, x.2)
  (v.m, votes v.poolBefore, votes v.pool, v.saved, v.locks.map fun l => (l.block, l.slot, l.fast,
    l.expiry), v.latestConfirmed, v.votedSlot, v.restartTime)

/-- A concrete state in the slot `m` with a vote in the pool of the slot `m − 1`, two in that of the
slot `m`, and `saved` at the places 0, 3 and 7. -/
def advanceState (m : Nat) : List UInt8 :=
  writes (restartState m) <|
    [(poolAt 1, 2), (poolAt 1 + 4, 2), (poolAt 1 + 5, 103), (poolAt 1 + 6, 11),
      (savedAt, 1), (savedAt + 1, 100), (savedAt + 6, 1), (savedAt + 7, 103)].map
      fun (e : Nat × Nat) => (e.1, BitVec.ofNat 64 e.2)

/-- `advanceSlotSubroutine` in kraken's semantics on the concrete state `B` with each of the slots
`l`, each time from `B`: whether it keeps `rdx`, leaves the metadata and the part of `Λ` as they
are, and leaves a part of `𝒜` whose abstract value is what `advanceSlot` gives for the abstract
value of `B`. -/
def advanceRun (B : List UInt8) (l : List Nat) : Except String (List Bool) := do
  let m0 := B.At (0x10000 : BitVec 64)
  let v := absNodeValue 3 B
  let mut rs := []
  for s in l do
    let (_, d, m) ← subroutineCallOf acSubroutines ".LadvanceSlot" m0 s 0
    let B' := stateOf B m
    rs := rs ++ [d == s &&
      (B'.take (8 * acAt)).drop (8 * sigmaQwords) == (B.take (8 * acAt)).drop (8 * sigmaQwords) &&
      advanceSummary (absNodeValue 3 B') == advanceSummary (advanceSlot v s)]
  return rs

-- From the slot 3: the slot 3 itself, where nothing moves; the slot 4, where the pool of the slot
-- 3 becomes that of the slot before and `saved` moves by one place; later slots, where both
-- pools are dropped and `saved` moves by 2, 3, 7, 8 and 9 places; and the last slot below the
-- upper bound on times.
#slow advanceRun (advanceState 3) [3, 4, 5, 6, 10, 11, 12, 2 ^ 62 - 1]
  == .ok (List.replicate 8 true)
-- What the move to the slot 4 leaves, and `saved` after the move to the slot 6.
#slow
  let v := absNodeValue 3 (advanceState 3)
  let w := advanceSummary (advanceSlot v 4)
  (w.1, w.2.1, w.2.2.1, w.2.2.2.1, (advanceSummary (advanceSlot v 6)).2.2.2.1) ==
    (4, [(1, 3, 102, 9), (2, 3, 103, 11)], [],
      [none, none, some 103, none, none, none, some 101, none],
      [some 103, none, none, none, some 101, none, none, none])

/-- The parameters of `SP3` with deep sources as `deep` says. -/
abbrev spOf (deep : Option Nat) : AC.ACParams := { SP3 with deepDepth := deep }

/-- The subroutines of a call of the AC that depend on its parameters, for the parameters of `spOf
deep`, after those that do not. -/
def subroutinesOf (deep : Option Nat) : Program := acSubroutines ++ joined 1 ++ fgSource 1 100 deep

/-- `joined` in kraken's semantics on the concrete state `B` with each of the slots `l`: whether it
keeps `rdx` and returns 1 exactly when `joinedValue` holds for the abstract value of `B`. -/
def joinedRun (B : List UInt8) (l : List Nat) : Except String Bool := do
  let v := absNodeValue 3 B
  let m := B.At (0x10000 : BitVec 64)
  let mut ok := true
  for s in l do
    let (r, d, _) ← subroutineCallOf (subroutinesOf none) ".Ljoined" m s 0
    ok := ok && d == s && r == if joinedValue SP3 v s then 1 else 0
  return ok

/-- The concrete state of the restart with the `restart_time` `r`. -/
def restartedState (r : Nat) : List UInt8 :=
  writes (restartState 3) [(restartTimeAt, 1#64), (restartTimeAt + 1, BitVec.ofNat 64 r)]

-- No `restart_time`: joined in every slot. A restart at the time 12, the start of the slot 3:
-- joined from the slot 4 on. One at the time 13: from the slot 5 on. One at the time 0: from the
-- slot 1 on, and not in the slot 0. One at the 64-bit maximum: in no slot.
#slow joinedRun (restartState 3) [0, 1, 4, 2 ^ 60 - 5] == .ok true
#slow joinedRun (restartedState 12) [0, 1, 3, 4, 5, 2 ^ 60 - 5] == .ok true
#slow joinedRun (restartedState 13) [3, 4, 5] == .ok true
#slow joinedRun (restartedState 0) [0, 1, 2] == .ok true
#slow joinedRun (restartedState (2 ^ 64 - 1)) [0, 1, 2 ^ 60 - 5] == .ok true
#slow [3, 4, 5].map (joinedValue SP3 (absNodeValue 3 (restartedState 12))) == [false, true, true]

/-- A concrete state with the blocks `bs`, the oldest first, the roots `F` and `J`, `hj` and `hmax`
as for `frameState`; for each block the kind and the quadword of the time it was received, `stamps`;
and the locks `locks`, for each its `block`, `slot`, `fast` and `expiry`. -/
def lockState (bs : List (Nat × Option Nat × Nat)) (F J hj hmax : Nat)
    (stamps : List (Nat × Nat)) (locks : List (Nat × Nat × Nat × Nat)) : List UInt8 :=
  writes (frameState bs F J hj hmax) <|
    ((stamps.zipIdx.flatMap fun (e, i) =>
       [(metaAt i + metaStampAt, e.1), (metaAt i + metaStampAt + 1, e.2)]) ++
     [(locksAt, locks.length)] ++
     (locks.zipIdx.flatMap fun (l, i) =>
       [(locksAt + 1 + lockQwords * i, l.1), (locksAt + 1 + lockQwords * i + 1, l.2.1),
        (locksAt + 1 + lockQwords * i + 2, l.2.2.1),
        (locksAt + 1 + lockQwords * i + 3, l.2.2.2)])).map
      fun (e : Nat × Nat) => (e.1, BitVec.ofNat 64 e.2)

/-- `lockSet`, `anchor` and `fgSource` in kraken's semantics on the concrete state `B`, with the
block table `blockTable` fills and the lock table `lockLoad` fills, for each of the slots `l`,
against the functions on abstract values for the abstract value of `B`. For each slot: the set
`lockSet` returns for every lock and the one for the fast locks, the index `anchor` returns, and the
indices `fgSource` returns without deep sources and with deep sources at the depth `D`; and whether
these are the blocks of `liveLocksValue`, those of its fast locks of the slot `s − 2` or later, the
block of `anchorValue`, and the blocks of `fgSourceValue`. -/
def sourceRun (B : List UInt8) (D : Nat) (l : List Nat) :
    Except String (List (List Nat) × Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let (_, _, m) ← subroutineCallOf acSubroutines ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) 0 0
  let (_, _, m) ← subroutineCallOf acSubroutines ".LlockLoad" m 0 0
  let mut rs := []
  let mut ok := true
  for s in l do
    let live := liveLocksValue v.sigma v.locks s
    let (all, _, _) ← subroutineCallOf acSubroutines ".LlockSet" m s 0
    let (fast, _, _) ← subroutineCallOf acSubroutines ".LlockSet" m s 7
    let (a, _, _) ← subroutineCallOf acSubroutines ".Lanchor" m s 0
    let (x, _, _) ← subroutineCallOf (subroutinesOf none) ".LfgSource" m s 0
    let (y, _, _) ← subroutineCallOf (subroutinesOf (some D)) ".LfgSource" m s 0
    ok := ok && all == blockSet v.sigma (fun r => (live.map fun k => k.block).contains r) &&
      fast == blockSet v.sigma (fun r =>
        ((live.filter fun k => k.fast && decide (s ≤ k.slot + 2)).map fun k => k.block).contains
          r) &&
      a == indexValue v.sigma (some (anchorValue v.sigma v.locks s)) &&
      x == indexValue v.sigma (fgSourceValue (spOf none) v s) &&
      y == indexValue v.sigma (fgSourceValue (spOf (some D)) v s)
    rs := rs ++ [[all, fast, a, x, y]]
  return (rs, ok)

-- The two forks of `forkBlocks`, with `F` at the block 101, every block received at the time 7.
-- The locks: a fast one of the slot 2 on the block 101 that expires after the slot 4; a fast one
-- of the slot 3 on the block 104; one that is not fast on the block 103; a fast one on the block
-- 106, which is not viable and is moved back to the block 101; one on the block 105, outside the
-- tree of the frame; and one on a root no block has. In the slot 4 the live locks are on the
-- blocks 101, 103 and 104, the anchor is the block 103, as deep as the block 104 and with the
-- smaller root, and `ac_to_fg` considers the block 104, the deepest under a fast lock. In the
-- slot 6 the one fast lock that is not too old is the one moved back to the block 101. In the
-- slot 7 the lock on the block 103 has expired too, and the anchor is the block 104. In the slot
-- 10 one lock is left, the anchor is the block 101, and in the slot 11 none: the anchor is `F`,
-- which deep sources return. Each line is the two sets of `lockSet` and the three indices.
#slow sourceRun (lockState forkBlocks 101 102 3 4 (List.replicate 7 (1, 7))
    [(101, 2, 1, 4), (104, 3, 1, 9), (103, 3, 0, 6), (106, 8, 1, 10), (105, 3, 1, 99),
      (999, 3, 1, 99)]) 2 [4, 6, 7, 10, 11]
  == .ok ([[50, 34, 4, 5, 5], [50, 2, 4, 1, 1], [34, 2, 5, 1, 1], [2, 2, 1, 1, 1],
    [0, 0, 1, 16, 1]], true)
-- Deep sources at the depth 2, with `F` at genesis and one lock, not fast, on the block 103: the
-- blocks at or below the anchor are the blocks 101, 102 and 103, as genesis does not count. The
-- block 101 was received at the time 8, the block 103 at the time 12, and the block 102 at +∞.
-- In the slots 1 to 3 none was received by the start of the slot `s − 2`; in the slot 4 the
-- block 101 was, and in the slot 5 the block 103.
#slow sourceRun (lockState forkBlocks 100 999 3 4
    [(0, 0), (1, 8), (0, 0), (2, 5), (1, 12), (1, 0), (1, 0)] [(103, 1, 0, 99)]) 2 [1, 2, 3, 4, 5]
  == .ok ([[16, 0, 4, 16, 16], [16, 0, 4, 16, 16], [16, 0, 4, 16, 16], [16, 0, 4, 16, 1],
    [16, 0, 4, 16, 4]], true)
-- The same with the block 101 received at −∞, the block 102 at the time 0 and the block 103 at
-- +∞: in the slots 0 and 1, before the slot 2, the block 101 alone counts; in the slot 2 the
-- block 102 does too.
#slow sourceRun (lockState forkBlocks 100 999 3 4
    [(0, 0), (0, 77), (0, 0), (1, 0), (2, 0), (1, 0), (1, 0)] [(103, 1, 0, 99)]) 2 [0, 1, 2]
  == .ok ([[16, 0, 4, 16, 1], [16, 0, 4, 16, 1], [16, 0, 4, 16, 3]], true)
-- A fast lock of the last slot of 64 bits, and one whose slot + 2 is the 64-bit maximum: both
-- count as fast locks of the slot `s − 2` or later.
#slow sourceRun (lockState forkBlocks 101 102 3 4 (List.replicate 7 (1, 7))
    [(106, 2 ^ 64 - 1, 1, 2 ^ 64 - 1), (104, 2 ^ 64 - 3, 1, 5)]) 2 [5, 2 ^ 60 - 5]
  == .ok ([[34, 34, 5, 5, 5], [2, 2, 1, 1, 1]], true)
-- `F` at a root no block has: the viable tree is empty, no lock is live and there is no block.
#slow sourceRun (lockState forkBlocks 999 102 3 4 (List.replicate 7 (0, 0))
    [(101, 2, 1, 9)]) 2 [4]
  == .ok ([[0, 0, 16, 16, 16]], true)
-- A concrete state that is full: one chain of sixteen blocks with `F` at the third, each received
-- at +∞ but the second, received at −∞; and sixteen locks, the lock `i` on the block at the index
-- `i`, of the slot `i`, live to the slot `i + 2`. In the slot 10 the locks 8 to 15 are live; in the
-- slot 18 none is, the anchor is `F`, and there is no block: the second block is an ancestor of `F`
-- outside the tree of the frame.
#slow sourceRun (lockState ((List.range 16).map fun i =>
      (100 + i, if i = 0 then none else some (99 + i), i + 1)) 102 999 15 16
    ((List.range 16).map fun i => if i = 1 then (0, 0) else (2, 0))
    ((List.range 16).map fun i => (100 + i, i, 1, i + 2))) 2 [10, 18]
  == .ok ([[65280, 65280, 15, 15, 15], [0, 0, 2, 16, 16]], true)

/-! ## The subroutines the calls of the AC share: the view table -/

/-- The subroutines of a call of the AC that work on a view table, for three validators. -/
def viewSubroutines : Program := acSubroutines ++ poolView 3 ++ viewDeclared 3

/-- One call of a subroutine of `prog`, from its label `entry`, the concrete state at `0x10000`,
a block table and the tables after it at `0x900000`, and the four quadwords `a` in `rdx`, `rcx`,
`r8` and `r9`, in the memory `m`: `rax` and `rdx` at the return address `0x2000`, and the memory
then. `rax`, `r10` and `r11` start with other quadwords than 0. The stack has room for `room` more
quadwords below the return address. The call fails when `rdi`, `rsi`, `rsp`, `rbx`, `rbp` or one of
`r12` to `r15` is not what the convention of these subroutines says. -/
def viewCallOn (room : Nat) (prog : Program) (entry : String) (m : Mem 64) (a : List Nat) :
    Except String (Nat × Nat × Mem 64) := do
  let exe := Program.fakeLayout prog
  let := exe.labels
  let stack := (List.range room).foldl
    (fun m i => Mem.storeInt m (0x7ff8 - .ofNat 64 (8 * i)) 8 0) m
  let data : MachineData :=
    { dmem := Mem.storeInt stack 0x8000 8 0x2000
      regs := { rdi := 0x10000, rsi := 0x900000, rdx := .ofNat a[0]!, rcx := .ofNat a[1]!,
                r8 := .ofNat a[2]!, r9 := .ofNat a[3]!, rsp := 0x8000, rbx := 0xb, rbp := 0x5,
                r12 := 0xc, r13 := 0xd, r14 := 0xe, r15 := 0xf, rax := 0xa0a0, r10 := 0xa1a1,
                r11 := 0xb1b1 } }
  let s ← Executable.eval exe { data, pc := Kraken.Labels.label! entry } (fun st => st.pc = 0x2000)
  if s.data.regs.rdi.toNat = 0x10000 ∧ s.data.regs.rsi.toNat = 0x900000 ∧
      s.data.regs.rsp.toNat = 0x8008 ∧ s.data.regs.rbx.toNat = 0xb ∧
      s.data.regs.r12.toNat = 0xc ∧ s.data.regs.r13.toNat = 0xd ∧ s.data.regs.r14.toNat = 0xe ∧
      s.data.regs.r15.toNat = 0xf ∧ s.data.regs.rbp.toNat = 0x5 then
    return (s.data.regs.rax.toNat, s.data.regs.rdx.toNat, s.data.dmem)
  else throw "a register the subroutines keep was written"

/-- `viewCallOn` with room for twelve quadwords of stack. -/
def viewCall : Program → String → Mem 64 → List Nat → Except String (Nat × Nat × Mem 64) :=
  viewCallOn 12

/-- The votes of the view table after the block table at `0x900000` in the memory `m`: for each its
`val`, its `head`, the index of the block of its head, and its flags. -/
def viewTable (m : Mem 64) : List (Nat × Nat × Nat × Nat) :=
  let q := fun (i : Nat) =>
    ((m.loadInt (0x900000 + .ofNat 64 (8 * (viewAt + i))) 8).getD 0).toNat
  (List.range (q 0)).map fun i =>
    (q (1 + viewItemQwords * i), q (2 + viewItemQwords * i), q (3 + viewItemQwords * i),
      q (4 + viewItemQwords * i))

/-- A concrete state in the slot `m` with the blocks `bs`, the oldest first, the roots `F` and `J`,
`hj` and `hmax` as for `frameState`; for each block its slot, and the kind and the quadword of the
time it was received (`metadata`); the votes `pool` of the pool of the slot `m − 1`, for each its
`val`, its `head` and the time it was accepted; and the declared head votes `decls`, for each the
index of its block and its `val`, `slot`, `head` and support flag. -/
def viewState (bs : List (Nat × Option Nat × Nat)) (F J hj hmax m : Nat)
    (metadata : List (Nat × Nat × Nat)) (pool : List (Nat × Nat × Nat))
    (decls : List (Nat × List (Nat × Nat × Nat × Nat))) : List UInt8 :=
  writes (frameState bs F J hj hmax) <|
    ((metadata.zipIdx.flatMap fun (e, i) =>
       [(metaAt i, e.1), (metaAt i + metaStampAt, e.2.1), (metaAt i + metaStampAt + 1, e.2.2)]) ++
     [(acAt, m), (poolAt 0, pool.length)] ++
     (pool.zipIdx.flatMap fun (x, i) =>
       [(poolAt 0 + 1 + voteQwords * i, x.1), (poolAt 0 + 1 + voteQwords * i + 1, x.2.1),
        (poolAt 0 + 1 + voteQwords * i + 2, x.2.2)]) ++
     (decls.flatMap fun (b, l) =>
       (metaAt b + metaDeclAt, l.length) ::
         l.zipIdx.flatMap fun (x, k) =>
           [(metaAt b + metaDeclAt + 1 + declQwords * k, x.1),
            (metaAt b + metaDeclAt + 1 + declQwords * k + 1, x.2.1),
            (metaAt b + metaDeclAt + 1 + declQwords * k + 2, x.2.2.1),
            (metaAt b + metaDeclAt + 1 + declQwords * k + 3, x.2.2.2)])).map
      fun (e : Nat × Nat) => (e.1, BitVec.ofNat 64 e.2)

/-- Whether two lists hold the same elements. -/
def sameElements {α : Type} [BEq α] (a b : List α) : Bool :=
  a.all b.contains && b.all a.contains

/-- The view the subroutines are checked against, for the value `v` of a concrete state in the slot
`s`: the votes of the pool of the slot `s − 1` accepted before `c₁`, with those of them resolved
before `c₂` as support (`voteStampValue`, `resolutionValue`), where the bit 0 of `choice` puts +∞
for `c₁` and the bit 1 for `c₂`; or, with `declared`, the merged view (`mergedViewValue`). -/
def viewValue (v : AbsNodeValue 3) (s c₁ c₂ choice : Nat) (declared : Bool) :
    List (AC.Vote 3) × List (AC.Vote 3) :=
  let entries := if s = 0 then [] else v.poolBefore
  let C₁ : AC.ETime := if choice.testBit 0 then ⊤ else AC.ETime.of ((c₁ : Int) : Time)
  let C₂ : AC.ETime := if choice.testBit 1 then ⊤ else AC.ETime.of ((c₂ : Int) : Time)
  let votes := (entries.map Prod.fst).filter fun x => decide (voteStampValue entries x < C₁)
  if declared then mergedViewValue SP3 v s
  else (votes, votes.filter fun x => decide (resolutionValue v entries x < C₂))

/-- The validator and the head of each vote of the two lists of a view. -/
def viewPairs (V : List (AC.Vote 3) × List (AC.Vote 3)) :=
  (V.1.map fun x => (x.val.val, x.head), V.2.map fun x => (x.val.val, x.head))

/-- The subroutines of `prog` that work on a view table in kraken's semantics on the concrete state
`B`, whose current slot is `s`, with the block table `blockTable` fills and a view table whose bytes
are all 7, against the functions on abstract values for the abstract value of `B`. `poolView` runs
with the times `c₁` and `c₂` and the choice `choice`, then `viewDeclared` when `declared` says so,
then `viewSeal`. Returned are the votes of the table then, the numbers `viewTally` returns, and for
each block the numbers `viewSupporters` and `viewOpponents` return; and whether the table holds each
vote of `viewValue` once, with the block of its head, the bit 0 for those of the support, the bit 1
for the votes of the equivocators (`equivocatorsValue`) and the bit 2 for the first vote of each
validator, the numbers are those of the voters and of the equivocators, and those of each block are
those of `supportersValue` and `opponentsValue` at the slot `s − 1`. -/
def viewRun (prog : Program) (B : List UInt8) (s c₁ c₂ choice : Nat) (declared : Bool) :
    Except String (List (Nat × Nat × Nat × Nat) × Nat × Nat × List Nat × List Nat × Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let V := viewValue v s c₁ c₂ choice declared
  let j : Int := (s : Int) - 1
  let (_, _, m) ← viewCall prog ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) [0, 0, 0, 0]
  let (_, _, m) ← viewCall prog ".LpoolView" m [s, c₁, c₂, choice]
  let (_, _, m) ← if declared then viewCall prog ".LviewDeclared" m [s, 0, 0, 0] else pure (0, 0, m)
  let before := viewTable m
  let (_, _, m) ← viewCall prog ".LviewSeal" m [0, 0, 0, 0]
  let table := viewTable m
  let pairs := table.map fun e => (e.1, e.2.1)
  let eq := (equivocatorsValue V.1).map fun x => x.val
  let mut ok := pairs.eraseDups.length == pairs.length &&
    sameElements pairs (viewPairs V).1 &&
    sameElements ((table.filter fun e => e.2.2.2.testBit 0).map fun e => (e.1, e.2.1))
      (viewPairs V).2 &&
    table.all (fun e => e.2.2.1 == indexValue v.sigma (some e.2.1)) &&
    before == table.map (fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2 % 2)) &&
    table.zipIdx.all (fun (e, i) => e.2.2.2 < 8 && e.2.2.2.testBit 1 == eq.contains e.1 &&
      e.2.2.2.testBit 2 == !((table.take i).map fun e => e.1).contains e.1)
  let (voters, equivocators, _) ← viewCall prog ".LviewTally" m [0, 0, 0, 0]
  ok := ok && voters == (V.1.map fun x => x.val).dedup.length && equivocators == eq.dedup.length
  let mut sup := []
  let mut opp := []
  for (e, i) in v.sigma.blocks.zipIdx do
    let (x, d, _) ← viewCall prog ".LviewSupporters" m [i, 0, 0, 0]
    let (y, _, _) ← viewCall prog ".LviewOpponents" m [i, 0, 0, 0]
    ok := ok && d == i && x == (supportersValue v V j e.1).dedup.length &&
      y == (opponentsValue v V j e.1).dedup.length
    sup := sup ++ [x]
    opp := opp ++ [y]
  return (table, voters, equivocators, sup, opp, ok)

/-- The slots of the blocks of `forkBlocks` and the times they were received, for the concrete
states of the view tables: genesis of the slot 0, received at −∞; the blocks 101 and 105 of the slot
1, received at the time 7; the block 102 of the slot 2, at the time 9; the block 103 of the slot 3,
at the time 10; the block 104 of the slot 2, at +∞; and the block 106 of the slot `slot106`, at the
time 7. -/
def forkMetadata (slot106 : Nat) : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 1, 7), (1, 1, 7), (2, 1, 9), (3, 1, 10), (2, 2, 0), (slot106, 1, 7)]

/-- The votes of a pool of the slot 2: one of the validator 0 for the block 102, twice; two of the
validator 1, for the blocks 105 and 103; two of the validator 2, for a root no block has and for
the block 104; and one whose `val` is no validator. -/
def forkPool : List (Nat × Nat × Nat) :=
  [(0, 102, 5), (1, 105, 6), (2, 999, 6), (3, 101, 5), (0, 102, 12), (1, 103, 6), (2, 104, 7)]

/-- The votes of a pool of the slot 2 with their times: the validator 0 for the block 102 at the
time 9 and for the block 106 at the time 11; the validator 1 for the block 103 at the time 12 and
again at the time 5, and for the block 102 at the time 10; the validator 2 for the block 104 at
the time 4, and after them the validator 1 for the block 101 at the time 10, and a vote for the
block 102 whose `val` is no validator. -/
def timedPool : List (Nat × Nat × Nat) :=
  [(0, 102, 9), (1, 103, 12), (1, 103, 5), (2, 104, 4), (1, 102, 10), (0, 106, 11), (1, 101, 10),
    (3, 102, 1)]

/-- The slots and the times of `forkMetadata` with the blocks 105 and 106 of the slot 3, and the
block 102 received at the time 10. -/
def declMetadata : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 1, 7), (3, 1, 7), (2, 1, 10), (3, 1, 10), (2, 2, 0), (3, 1, 7)]

/-- A concrete state in the slot 3 with `F` at the block 101, the pool `timedPool`, and declared
head votes in the blocks 103 and 106, of the slot 3 and of the tree of the frame, in the block 105,
of the slot 3 and outside that tree, and in the block 102, of the slot 2. -/
def declState : List UInt8 :=
  viewState forkBlocks 101 999 3 4 3 declMetadata timedPool
    [(4, [(0, 2, 102, 1), (1, 2, 103, 1), (2, 2, 102, 1), (0, 2, 104, 1), (0, 2, 999, 1),
          (0, 2, 100, 0), (3, 2, 102, 1), (0, 2, 105, 1), (2, 2, 104, 1), (0, 2, 101, 0)]),
     (6, [(1, 2, 102, 0), (1, 2, 100, 1)]), (2, [(0, 2, 101, 1)]), (3, [(1, 1, 106, 1)])]

/-- A concrete state that is full, in the slot 5: one chain of sixteen blocks with `F` at the third,
the block `i` of the slot `i % 5`, but the last one, of the slot 5, each received at the time `i`; a
pool of sixteen votes, the vote `i` of the validator `i % 3` for the block `i`; and sixteen declared
head votes in the last block, the vote `i` of the validator `i % 3` for the block `15 − i`, every
second one in the support. -/
def fullViewState : List UInt8 :=
  viewState ((List.range 16).map fun i =>
      (100 + i, if i = 0 then none else some (99 + i), i + 1)) 102 999 15 16 5
    ((List.range 16).map fun i => (if i = 15 then 5 else i % 5, 1, i))
    ((List.range 16).map fun i => (i % 3, 100 + i, i))
    [(15, (List.range 16).map fun i => (i % 3, 4, 115 - i, i % 2))]

-- The two forks of `forkBlocks` with `F` at genesis, in the slot 3, and the whole pool `forkPool`
-- as the view (both times +∞). The vote of the validator 0 is there once, and the vote whose `val`
-- is no validator is not. The validators 1 and 2 are equivocators (the flags 2 and 4 are the bits 1
-- and 2). The vote for the block 105 is in the support; the one for the block 103, of the slot 3,
-- the one for the block 104, received at +∞, and the one for a root no block has are not. The
-- supporter of the blocks 100, 101 and 102 is the validator 0, which is an opponent of the blocks
-- 105 and 106 besides the two equivocators. Each line is the votes of the table, the voters, the
-- equivocators, and the supporters and the opponents of each block.
#slow (viewRun viewSubroutines (viewState forkBlocks 100 999 3 4 3 (forkMetadata 2) forkPool [])
  3 0 0 3
    false).toOption
  == some ([(0, 102, 3, 5), (1, 105, 2, 7), (2, 999, 16, 6), (1, 103, 4, 2), (2, 104, 5, 2)], 3, 2,
    [1, 1, 0, 1, 0, 0, 0], [2, 2, 3, 2, 2, 2, 3], true)
-- The same with `F` at the block 101: the block 105 is outside the tree of the frame, and the
-- vote for it is not in the support.
#slow (viewRun viewSubroutines (viewState forkBlocks 101 999 3 4 3 (forkMetadata 2) forkPool [])
  3 0 0 3
    false).toOption
  == some ([(0, 102, 3, 5), (1, 105, 2, 6), (2, 999, 16, 6), (1, 103, 4, 2), (2, 104, 5, 2)], 3, 2,
    [1, 1, 0, 1, 0, 0, 0], [2, 2, 3, 2, 2, 2, 3], true)
-- The pool `timedPool` before the time 11, the vote freeze of the slot 2. The vote for the block
-- 103 counts with the time 12 of its first copy and is not in the view, as the one accepted at
-- the time 11. The block 102 was received at the time 10: the votes for it are in the support.
#slow (viewRun viewSubroutines declState 3 11 11 0 false).toOption
  == some ([(0, 102, 3, 5), (2, 104, 5, 4), (1, 102, 3, 7), (1, 101, 1, 3)], 3, 1,
    [1, 1, 0, 1, 0, 0, 0], [1, 1, 2, 1, 1, 1, 2], true)
-- The view of the confirmation update of the slot 2: every vote of the pool, with those resolved
-- before the time 10 as support. The block 102 was received at the time 10, and the vote for the
-- block 101 was accepted at the time 10: no vote is in the support.
#slow (viewRun viewSubroutines declState 3 0 10 1 false).toOption
  == some ([(0, 102, 3, 6), (1, 103, 4, 6), (2, 104, 5, 4), (1, 102, 3, 2), (0, 106, 6, 2),
    (1, 101, 1, 2)], 3, 2, [0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2], true)
-- The votes accepted before the time 10, with those of them resolved at any time as support.
#slow (viewRun viewSubroutines declState 3 10 0 2 false).toOption
  == some ([(0, 102, 3, 5), (2, 104, 5, 4)], 2, 0, [1, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1],
    true)
-- The merged view of the slot 3. The declared head votes of the blocks 103 and 106 add: the vote of
-- the validator 1 for the block 103, which the pool holds after the freeze; votes of the validator
-- 0, which has two votes in the pool, for the block 104 (in the support), for a root no block has,
-- for genesis, for the block 105 and for the block 101 (not in the support); and one of the
-- validator 1 for genesis, in the support, whose head is outside the tree of the frame. The vote of
-- the validator 2 for the block 104, which the pool holds, is now in the support; its vote for the
-- block 102 is not counted, as the pool has one vote of it. A vote whose `val` is no validator, the
-- vote of the block 105, outside the tree of the frame, and the vote of the block 102, of the slot
-- 2, are not added.
#slow (viewRun viewSubroutines declState 3 11 11 0 true).toOption
  == some ([(0, 102, 3, 7), (2, 104, 5, 5), (1, 102, 3, 7), (1, 101, 1, 3), (1, 103, 4, 2),
    (0, 104, 5, 3), (0, 999, 16, 2), (0, 100, 0, 2), (0, 105, 2, 2), (0, 101, 1, 2),
    (1, 100, 0, 2)], 3, 2, [1, 1, 0, 1, 0, 1, 0], [2, 2, 3, 2, 3, 2, 3], true)
-- The slot 0: the view is empty whatever the pool holds.
#slow (viewRun viewSubroutines (viewState forkBlocks 100 999 3 4 0 (forkMetadata 2) forkPool [])
  0 0 0 3
    true).toOption
  == some ([], 0, 0, List.replicate 7 0, List.replicate 7 0, true)
-- A concrete state that is full: the merged view of the slot 5 has the sixteen votes of the pool
-- and ten more of the declared head votes; the other six are votes the pool holds. Eighteen votes
-- are in the support (given are the two numbers). Every validator is an equivocator: no block has a
-- supporter, and each has the three as opponents.
#slow ((viewRun viewSubroutines fullViewState 5 19 19 0 true).toOption.map
    fun r => (r.1.length, (r.1.filter fun e => e.2.2.2.testBit 0).length, r.2))
  == some (26, 18, 3, 3, List.replicate 16 0, List.replicate 16 3, true)
-- The view the subroutines are checked against is `voteViewValue` when the two times are the same,
-- and `confirmationViewValue` with all the votes; the vote freeze of the slots 2 and 4 is at the
-- times 11 and 19.
#slow
  let v := absNodeValue 3 declState
  (viewPairs (viewValue v 3 11 11 0 false) ==
      viewPairs (voteViewValue v v.poolBefore (AC.ETime.of 11)),
    viewPairs (viewValue v 3 0 0 3 false) == viewPairs (voteViewValue v v.poolBefore ⊤),
    viewPairs (viewValue v 3 0 10 1 false) == viewPairs (confirmationViewValue SP3 v 2),
    freezeValue SP3 3 == AC.ETime.of 11, freezeValue SP3 5 == AC.ETime.of 19) ==
  (true, true, true, true, true)

/-! ## The subroutines the calls of the AC share: the unlocking -/

/-- The subroutines of a call of the AC that work on a view table, for three validators, with the
unlocking for a committee of `c`. -/
def unlockSubroutines (c : Nat) : Program := viewSubroutines ++ unlock c

/-- The parameters of `SP3` with a committee of `c`. -/
abbrev spWith (c : Nat) : AC.ACParams := { SP3 with committeeSize := c }

/-- The concrete state `B` with the locks `locks`, for each its `block`, `slot`, `fast` and
`expiry`. -/
def withLocks (B : List UInt8) (locks : List (Nat × Nat × Nat × Nat)) : List UInt8 :=
  writes B <|
    ((locksAt, locks.length) ::
      locks.zipIdx.flatMap fun (l, i) =>
        [(locksAt + 1 + lockQwords * i, l.1), (locksAt + 1 + lockQwords * i + 1, l.2.1),
         (locksAt + 1 + lockQwords * i + 2, l.2.2.1),
         (locksAt + 1 + lockQwords * i + 3, l.2.2.2)]).map
      fun (e : Nat × Nat) => (e.1, BitVec.ofNat 64 e.2)

/-- The `block`, `slot`, `fast` and `expiry` of each lock of a list. -/
def lockList (l : List AC.Lock) : List (Nat × Nat × Bool × Nat) :=
  l.map fun k => (k.block, k.slot, k.fast, k.expiry)

/-- The four quadwords of each lock of a list, as a lock table holds them. -/
def lockListQwords (l : List AC.Lock) : List (Nat × Nat × Nat × Nat) :=
  l.map fun k => (k.block, k.slot, if k.fast then 1 else 0, k.expiry)

/-- The four quadwords of each lock of the lock table after the view table at `0x900000` in the
memory `m`. -/
def lockTable (m : Mem 64) : List (Nat × Nat × Nat × Nat) :=
  let q := fun (i : Nat) =>
    ((m.loadInt (0x900000 + .ofNat 64 (8 * (lockTableAt + i))) 8).getD 0).toNat
  (List.range (q 0)).map fun i =>
    (q (1 + lockQwords * i), q (2 + lockQwords * i), q (3 + lockQwords * i),
      q (4 + lockQwords * i))

/-- The quadwords of the block table and of the view table at `0x900000` in the memory `m`. -/
def viewTables (m : Mem 64) : List Nat :=
  (List.range (tableQwords + viewQwords)).map fun i =>
    ((m.loadInt (0x900000 + .ofNat 64 (8 * i)) 8).getD 0).toNat

/-- `unlock` of `prog` in kraken's semantics on the concrete state `B`, whose current slot is `s`,
against the functions on abstract values for the abstract value of `B` and a committee of `c`. The
view table is filled as for `viewRun`, and the lock table by `lockLoad`. Then `unlock` runs twice
from that memory: for the live locks alone, and with the unlocking. Returned are the locks of the
lock table after each, and whether `lockLoad` left the locks of the concrete state there, the locks
after each run are those of `liveLocksValue` and of `unlockValue` at the slot `s − 1` of the view,
and nothing of the concrete state, of the block table and of the view table is written. -/
def unlockRun (prog : Program) (c : Nat) (B : List UInt8) (s c₁ c₂ choice : Nat)
    (declared : Bool) :
    Except String (List (Nat × Nat × Bool × Nat) × List (Nat × Nat × Bool × Nat) × Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let V := viewValue v s c₁ c₂ choice declared
  let (_, _, m) ← viewCall prog ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) [0, 0, 0, 0]
  let (_, _, m) ← viewCall prog ".LpoolView" m [s, c₁, c₂, choice]
  let (_, _, m) ← if declared then viewCall prog ".LviewDeclared" m [s, 0, 0, 0] else pure (0, 0, m)
  let (_, _, m) ← viewCall prog ".LviewSeal" m [0, 0, 0, 0]
  let (_, _, m₁) ← viewCall prog ".LlockLoad" m [0, 0, 0, 0]
  let mut ok := lockTable m₁ == lockListQwords v.locks && viewTables m₁ == viewTables m &&
    stateOf B m₁ == stateOf B m
  let mut rs := []
  for (pick, want) in [(0, liveLocksValue v.sigma v.locks s),
      (1, unlockValue (spWith c) v v.locks s ((s : Int) - 1) V)] do
    let (_, _, m') ← viewCall prog ".Lunlock" m₁ [s, pick, 0, 0]
    ok := ok && lockTable m' == lockListQwords want && viewTables m' == viewTables m &&
      stateOf B m' == stateOf B m
    rs := rs ++ [lockList want]
  return (rs[0]!, rs[1]!, ok)

/-- A concrete state in the slot `m` with the two forks of `forkBlocks`, `F` at the block 101 and
the block 103 the one viable head; every block but genesis of a slot before 3 and received at the
time 7; in the pool of the slot before, a vote of the validator 2 for the block 104, one of the
validator 0 for the block 106 and one of the validator 1 for the block 103; and ten locks. -/
def unlockState (m : Nat) : List UInt8 :=
  withLocks
    (viewState forkBlocks 101 999 3 4 m
      [(0, 0, 0), (1, 1, 7), (1, 1, 7), (2, 1, 7), (2, 1, 7), (2, 1, 7), (2, 1, 7)]
      [(2, 104, 5), (0, 106, 5), (1, 103, 5)] [])
    [(103, 0, 1, 9), (103, 2, 0, 9), (104, 1, 1, 5), (106, 1, 0, 3), (105, 0, 1, 99),
      (102, 1, 1, 2), (999, 0, 1, 99), (101, 2 ^ 64 - 1, 1, 2 ^ 64 - 1), (100, 0, 0, 9),
      (103, 1, 0, 3)]

/-- A concrete state that is full, `fullViewState`, with sixteen locks: the lock `i` on the block
`i`, of the slot `i % 6`, fast for an odd `i`, and live to the slot `5 + i % 2`. -/
def fullUnlockState : List UInt8 :=
  withLocks fullViewState ((List.range 16).map fun i => (100 + i, i % 6, i % 2, 5 + i % 2))

-- The concrete state `unlockState` in the slot 3, with the whole pool as the view and a committee
-- of 3. The first line is the live locks: the lock on the block 104 is moved back to the block 102
-- and the one on the block 106 to the block 101, their viable ancestors; the lock on the block 105,
-- outside the tree of the frame, the one that expired in the slot 2, the one on a root no block has
-- and the one on genesis are dropped. The second line is the locks after the unlocking. The block
-- 103 has two opponents, the validators 2 and 0, and the block 102 one: the two locks on the block
-- 103 of a slot before 2 go to the block 102, and the one of the slot 2 stays, as does the one of
-- the last slot of 64 bits.
#slow (unlockRun (unlockSubroutines 3) 3 (unlockState 3) 3 0 0 3 false).toOption
  == some ([(103, 0, true, 9), (103, 2, false, 9), (102, 1, true, 5), (101, 1, false, 3),
      (101, 2 ^ 64 - 1, true, 2 ^ 64 - 1), (103, 1, false, 3)],
    [(102, 0, true, 9), (103, 2, false, 9), (102, 1, true, 5), (101, 1, false, 3),
      (101, 2 ^ 64 - 1, true, 2 ^ 64 - 1), (102, 1, false, 3)], true)
-- The same with a committee of 2, where one opponent is half of it and the locks go to the block
-- 101; with a committee of 0, where no block has few opponents and they go to `F`, the same
-- block; and with a committee of 5, where two opponents are few and no lock moves.
#slow [2, 0, 5].map (fun c =>
    (unlockRun (unlockSubroutines c) c (unlockState 3) 3 0 0 3 false).toOption.map (·.2))
  == [some ([(101, 0, true, 9), (103, 2, false, 9), (101, 1, true, 5), (101, 1, false, 3),
        (101, 2 ^ 64 - 1, true, 2 ^ 64 - 1), (101, 1, false, 3)], true),
      some ([(101, 0, true, 9), (103, 2, false, 9), (101, 1, true, 5), (101, 1, false, 3),
        (101, 2 ^ 64 - 1, true, 2 ^ 64 - 1), (101, 1, false, 3)], true),
      some ([(103, 0, true, 9), (103, 2, false, 9), (102, 1, true, 5), (101, 1, false, 3),
        (101, 2 ^ 64 - 1, true, 2 ^ 64 - 1), (103, 1, false, 3)], true)]
-- The same concrete state in the slot 0, with a committee of 0: the lock that expires after the
-- slot 2 is live too, and no lock is moved, as no slot is before the slot 0.
#slow (unlockRun (unlockSubroutines 0) 0 (unlockState 0) 0 0 0 3 false).toOption.map
    (fun r => (r.1.length, r.1 == r.2.1, r.2.2))
  == some (7, true, true)
-- The merged view of `declState` in the slot 3, where the block 103 has three opponents and the
-- block 102 two, with a committee of 5: the lock of the slot 0 on the block 103 goes to the block
-- 102, the one of the slot 2 stays, the one on the block 104 is on the block 102 already, and the
-- one that expired is dropped.
#slow (unlockRun (unlockSubroutines 5) 5
    (withLocks declState [(103, 0, 1, 9), (104, 1, 0, 9), (103, 2, 1, 9), (106, 0, 1, 2)])
    3 11 11 0 true).toOption
  == some ([(103, 0, true, 9), (102, 1, false, 9), (103, 2, true, 9)],
    [(102, 0, true, 9), (102, 1, false, 9), (103, 2, true, 9)], true)
-- A concrete state that is full, in the slot 5, with the merged view, where each block has the
-- three validators as opponents. The locks on the first two blocks, ancestors of `F` outside the
-- tree of the frame, are dropped, and fourteen are live. With a committee of 7 none moves; with a
-- committee of 6 the ten of a slot before 4 are on `F`, the block 102.
#slow [7, 6].map (fun c =>
    (unlockRun (unlockSubroutines c) c fullUnlockState 5 19 19 0 true).toOption.map
      fun r => (r.1.length, r.1 == r.2.1, (r.2.1.filter fun l => l.1 == 102).length, r.2.2))
  == [some (14, true, 1, true), some (14, false, 10, true)]
-- `F` at a root no block has: no lock is live.
#slow (unlockRun (unlockSubroutines 3) 3
    (withLocks (viewState forkBlocks 999 102 3 4 3 (forkMetadata 2) forkPool [])
      [(101, 2, 1, 9), (100, 0, 0, 9)]) 3 0 0 3 false).toOption
  == some ([], [], true)

/-! ## The subroutines the calls of the AC share: the walk to a head -/

/-- The subroutines of a call of the AC that work on a view table, for three validators, with the
walk to a head. -/
def headSubroutines : Program := viewSubroutines ++ head

/-- The root of the block the walk (`ghostValue`) from the block with root `h` ends at, through
the blocks `inT` accepts, with the head score and the eligibility of the view `V` at the slots `j`
and `s`: `headValueIn` from any block. -/
def walkValue (v : AbsNodeValue 3) (inT : Nat → Bool) (V : List (AC.Vote 3) × List (AC.Vote 3))
    (j : Int) (s h : Nat) : Nat :=
  ghostValue
    (fun h => (v.sigma.tree.filter fun e =>
      inT e.1 && e.2 == some h && headEligibleValue v V j s e).map Prod.fst)
    (headScoreValue v V j) (toFrameExecutable v.sigma).tree.length h

/-- `head` of `prog` in kraken's semantics on the concrete state `B`, whose current slot is `s`,
against the functions on abstract values for the abstract value of `B`. The view table is filled as
for `viewRun`. Then `head` runs from each block of the concrete state, and from the index that
stands for no block, through each of the sets of blocks `sets`; and from the block `anchor` returns
for the locks `lockLoad` leaves, through the viable tree of the block table. Returned are, for each
set, the indices of the blocks the walks end at, and the index for the anchor; and whether these are
the blocks of `walkValue`, the index that stands for no block for that index, and the block of
`headValue` for the anchor, with nothing of the concrete state, of the block table and of the view
table written. -/
def headRun (prog : Program) (B : List UInt8) (s c₁ c₂ choice : Nat) (declared : Bool)
    (sets : List Nat) : Except String (List (List Nat) × Nat × Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let V := viewValue v s c₁ c₂ choice declared
  let j : Int := (s : Int) - 1
  let (_, _, m) ← viewCall prog ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) [0, 0, 0, 0]
  let (_, _, m) ← viewCall prog ".LpoolView" m [s, c₁, c₂, choice]
  let (_, _, m) ← if declared then viewCall prog ".LviewDeclared" m [s, 0, 0, 0] else pure (0, 0, m)
  let (_, _, m) ← viewCall prog ".LviewSeal" m [0, 0, 0, 0]
  let tables := fun (m : Mem 64) => (List.range (tableQwords + viewQwords)).map fun i =>
    ((m.loadInt (0x900000 + .ofNat 64 (8 * i)) 8).getD 0).toNat
  let same := fun (m' : Mem 64) => tables m' == tables m && stateOf B m' == stateOf B m
  let mut ok := true
  let mut rs := []
  for T in sets do
    let inT := fun r => T.testBit (indexValue v.sigma (some r))
    let mut row := []
    for (e, i) in v.sigma.blocks.zipIdx do
      let (x, _, m') ← viewCall prog ".Lhead" m [i, T, s, 0]
      ok := ok && x == indexValue v.sigma (some (walkValue v inT V j s e.1)) && same m'
      row := row ++ [x]
    let (x, _, m') ← viewCall prog ".Lhead" m [blockCapacity, T, s, 0]
    ok := ok && x == blockCapacity && same m'
    rs := rs ++ [row]
  let (_, _, m) ← viewCall prog ".LlockLoad" m [0, 0, 0, 0]
  let (a, _, _) ← viewCall prog ".Lanchor" m [s, 0, 0, 0]
  let (x, _, m') ← viewCall prog ".Lhead" m [a, (tables m)[tableViableAt]!, s, 0]
  ok := ok && x == indexValue v.sigma (some (headValue v v.locks V j s)) && same m'
  return (rs, x, ok)

/-- A concrete state in the slot `m` with the two forks of `forkBlocks`, `F` at the block 101 and
`J` at the block 102, so that the blocks 102, 103 and 104 are viable heads; every block received at
the time 7, the blocks 103 and 104 of the slots `slot103` and `slot104` and the others of a slot
before 2; and the votes `pool` in the pool of the slot before. -/
def headState (m slot103 slot104 : Nat) (pool : List (Nat × Nat × Nat)) : List UInt8 :=
  viewState forkBlocks 101 102 3 4 m
    [(0, 0, 0), (1, 1, 7), (1, 1, 7), (1, 1, 7), (slot103, 1, 7), (slot104, 1, 7), (1, 1, 7)]
    pool []

/-- A concrete state in the slot 3 with genesis and two children of it, the newer with the smaller
root, `F` at genesis and all three viable heads; the two children of the slot `slot`, and the votes
`pool` in the pool of the slot before. -/
def siblingState (pool : List (Nat × Nat × Nat)) (slot : Nat) : List UInt8 :=
  viewState [(100, none, 1), (107, some 100, 2), (103, some 100, 2)] 100 100 0 2 3
    [(0, 0, 0), (slot, 1, 7), (slot, 1, 7)] pool []

-- The concrete state `headState` in the slot 3 with the block 103 of the slot 3 and the block 104
-- of the slot 2, and the whole pool as the view: two votes for the block 104 and one for the block
-- 103, which is not in the support. The walk goes from the block 101 to the block 102, its one
-- child in the viable tree (the set 58), and to the block 106 in no set here. At the block 102, a
-- viable head, the block 103 is eligible as a block of the slot, and the block 104 as twice its
-- head score, 4, is above the three voters; the block 104 has the greater score. Each line is the
-- index of the block the walk from each block ends at; the second set is every block, where the
-- walk from genesis goes on to the block 101, of the two children with the score 0 the one with the
-- smaller root. Last is the block of the walk from the anchor, `F`.
#slow (headRun headSubroutines (headState 3 3 2 [(0, 104, 5), (1, 104, 5), (2, 103, 5)])
  3 0 0 3 false
    [58, 127]).toOption
  == some ([[5, 5, 2, 5, 4, 5, 6], [5, 5, 2, 5, 4, 5, 6]], 5, true)
-- The same in the slot 4, where the block 103 is not of the slot and has the score 1: the block
-- 104 alone is eligible. With one vote for each of the blocks 103 and 104, both of the slot 2,
-- neither is eligible at the block 102, where the walk ends. With both of the slot 3 and no vote
-- for them, both are eligible with the score 0, and the block 103 has the smaller root.
#slow [(4, 3, 2, [(0, 104, 5), (1, 104, 5), (2, 103, 5)]), (3, 2, 2, [(0, 104, 5), (1, 103, 5)]),
      (3, 3, 3, [(0, 102, 5)])].map (fun (s, a, b, pool) =>
    (headRun headSubroutines (headState s a b pool) s 0 0 3 false [58]).toOption)
  == [some ([[5, 5, 2, 5, 4, 5, 6]], 5, true), some ([[3, 3, 2, 3, 4, 5, 6]], 3, true),
      some ([[4, 4, 2, 4, 4, 5, 6]], 4, true)]
-- Two children of genesis, a viable head, the newer with the smaller root. Both of the slot 3:
-- the walk goes to the newer one. Both of the slot 1, with no vote: neither is eligible. With an
-- equivocator, each has the score 1, above half of the one voter: the newer one again. With one
-- vote for the older one, it alone is eligible; in the set without it (5) the walk stays at
-- genesis. With two more votes for the newer one, it alone is eligible.
#slow [(([] : List (Nat × Nat × Nat)), 3, [7]), ([], 1, [7]), ([(0, 107, 5), (0, 103, 5)], 1, [7]),
      ([(0, 107, 5)], 1, [7, 5]), ([(0, 107, 5), (1, 103, 5), (2, 103, 5)], 1, [7])].map
    (fun (pool, slot, sets) =>
      (headRun headSubroutines (siblingState pool slot) 3 0 0 3 false sets).toOption)
  == [some ([[2, 1, 2]], 2, true), some ([[0, 1, 2]], 0, true), some ([[2, 1, 2]], 2, true),
      some ([[1, 1, 2], [0, 1, 2]], 1, true), some ([[2, 1, 2]], 2, true)]
-- `F` at the block 103, the one block of the tree of the frame: a walk takes one step, from
-- genesis to the block 101 and from the block 101 to the block 102. And `F` at a root no block
-- has: no walk takes a step, and the anchor is no block.
#slow [(103, 999), (999, 102)].map (fun (F, J) =>
    (headRun headSubroutines (viewState forkBlocks F J 3 4 3 (forkMetadata 2) forkPool [])
      3 0 0 3 false
      [127]).toOption)
  == [some ([[1, 3, 2, 4, 4, 5, 6]], 4, true), some ([[0, 1, 2, 3, 4, 5, 6]], 16, true)]
-- The merged view of `declState` in the slot 3, with two equivocators and the validator 2 a
-- supporter of the block 104; the block 103 is the one viable head, so every child is eligible. In
-- the set of the blocks 101, 105 and 102 (14) the walk ends at the block 102; in the tree of the
-- frame (122) it goes on to the block 104, with the score 3. The anchor is the block 103, under two
-- live locks, and the walk through the viable tree ends there.
#slow (headRun headSubroutines
    (withLocks declState [(103, 0, 1, 9), (104, 1, 0, 9), (103, 2, 1, 9), (106, 0, 1, 2)])
    3 11 11 0 true [14, 122]).toOption
  == some ([[3, 3, 2, 3, 4, 5, 6], [5, 5, 2, 5, 4, 5, 6]], 4, true)
-- A concrete state that is full, in the slot 5, with the merged view and every block in the set:
-- the tree of the frame has fourteen blocks, so the walk from genesis ends after fourteen steps, at
-- the block before the last; the others reach the last block, as the one from the anchor does.
#slow (headRun headSubroutines fullUnlockState 5 19 19 0 true [2 ^ 16 - 1]).toOption
  == some ([14 :: List.replicate 15 15], 15, true)
-- A chain of seven blocks with `F` at the third and a sibling of the fourth that is not viable:
-- the tree of the frame has six blocks, one more than the viable tree, and the walk from the
-- first block takes six steps, to the last one.
#slow (headRun headSubroutines
    (viewState [(98, none, 1), (99, some 98, 2), (100, some 99, 3), (101, some 100, 4),
        (102, some 101, 5), (103, some 102, 6), (104, some 103, 7), (110, some 100, 4)]
      100 999 6 7 3 (List.replicate 8 (1, 1, 7)) [] []) 3 0 0 3 false [255]).toOption
  == some ([[6, 6, 6, 6, 6, 6, 6, 7]], 6, true)
-- The two forks with the block 103 the one viable head, no vote and no block of the slot 3: the
-- blocks 101 and 102 are in the tree of the frame and are no viable heads, so their children are
-- eligible, and the walk ends at the block 103, of the smaller root than the block 104.
#slow (headRun headSubroutines
    (viewState forkBlocks 101 999 3 4 3 (List.replicate 7 (1, 1, 7)) [] []) 3 0 0 3 false
      [58]).toOption
  == some ([[4, 4, 2, 4, 4, 5, 6]], 4, true)
-- Genesis, a viable head, with a child of the slot 3 that is in the tree of the frame and is no
-- viable head, and one of the slot 1: the first is eligible. It is not in the viable tree, where
-- the walk from the anchor stays at genesis.
#slow (headRun headSubroutines
    (viewState [(100, none, 1), (107, some 100, 0), (103, some 100, 2)] 100 100 0 2 3
      [(0, 0, 0), (3, 1, 7), (1, 1, 7)] [] []) 3 0 0 3 false [7]).toOption
  == some ([[1, 1, 2]], 0, true)
-- Genesis with the root 0 and one child: the walk from the index that stands for no block does
-- not go to that child.
#slow (headRun headSubroutines
    (viewState [(0, none, 1), (5, some 0, 2)] 0 999 1 2 3 [(0, 0, 0), (1, 1, 7)] [] [])
    3 0 0 3 false [3]).toOption
  == some ([[1, 1]], 1, true)
-- The concrete state `headState` with two votes for the block 103, of the slot 2, and the block 104
-- of the slot 3: both are eligible, and the block 103, the older one, has the greater score.
#slow (headRun headSubroutines (headState 3 2 3 [(0, 103, 5), (1, 103, 5), (2, 104, 5)])
  3 0 0 3 false
    [58]).toOption
  == some ([[4, 4, 2, 4, 4, 5, 6]], 4, true)
-- `walkValue` from the anchor is `headValue` through the viable tree, and `headValueIn` through
-- the set it is given.
#slow
  let v := absNodeValue 3 (withLocks declState [(103, 0, 1, 9)])
  let V := mergedViewValue SP3 v 3
  let inT := fun r => (122).testBit (indexValue v.sigma (some r))
  (headValue v v.locks V 2 3 == walkValue v (inViableTree v.sigma) V 2 3
      (anchorValue v.sigma v.locks 3),
    headValueIn v inT v.locks V 2 3 == walkValue v inT V 2 3 (anchorValue v.sigma v.locks 3)) ==
  (true, true)

/-! ## The subroutines the calls of the AC share: the vote domain -/

/-- The subroutines of a call of the AC that work on a view table, for three validators, with the
walk to a head and the viable tree of the vote domain for the parameter `Δ`. -/
def domainSubroutines (Δ : Nat) : Program := headSubroutines ++ voteDomain Δ

/-- The parameters of `SP3` with `Δ` at 3, so that the slot `s` starts at the time `12 s`. -/
abbrev SPWide : AC.ACParams where
  toParams :=
    { P3 with
      Δ := 3
      hΔ := by decide
      slotTime := fun s => 4 * 3 * (s : Int)
      slotTime_zero := rfl
      slotTime_strictMono := fun a b h => by
        have := Int.ofNat_lt.mpr h
        show 4 * 3 * (a : Int) < 4 * 3 * (b : Int)
        omega
      slotTime_public := fun s => ⟨4 * (s : Int), by omega⟩ }
  slotTime_eq := fun _ => rfl
  k := 2
  two_le_k := Nat.le_refl 2
  c := 2
  two_le_c := Nat.le_refl 2

/-- The voter block tree and the viable tree of the vote domain of the value `v` at the slot `s`, as
sets of blocks, from the functions on abstract values (`voterTreeValue`, `voteDomainValue`,
`viableIn`): for `Δ` at 3 when `wide` says so, and at 1 otherwise. -/
def domainValue (wide : Bool) (v : AbsNodeValue 3) (s : Nat) : Nat × Nat :=
  if wide then
    (blockSet v.sigma fun r => (voterTreeValue SPWide v s).contains r,
      blockSet v.sigma (viableIn v.sigma (voteDomainValue SPWide v s)))
  else
    (blockSet v.sigma fun r => (voterTreeValue SP3 v s).contains r,
      blockSet v.sigma (viableIn v.sigma (voteDomainValue SP3 v s)))

/-- `voteDomain` in kraken's semantics on the concrete state `B`, with the block table `blockTable`
fills, at each of the slots `l`, against the functions on abstract values for the abstract value of
`B`: for `Δ` at 3 when `wide` says so, and at 1 otherwise. Returned are, for each slot, the voter
block tree of `domainValue` and the set the subroutine returns; and whether that set is the viable
tree of the vote domain of `domainValue`, with nothing of the concrete state, of the block table and
of the memory after it written. The registers the subroutine writes start with other quadwords than
0. -/
def domainRun (wide : Bool) (B : List UInt8) (l : List Nat) :
    Except String (List (Nat × Nat) × Bool) := do
  let prog := domainSubroutines (if wide then 3 else 1)
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let (_, _, m) ← viewCall prog ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) [0, 0, 0, 0]
  let tables := fun (m : Mem 64) => (List.range (tableQwords + viewQwords)).map fun i =>
    ((m.loadInt (0x900000 + .ofNat 64 (8 * i)) 8).getD 0).toNat
  let mut ok := true
  let mut rs := []
  for s in l do
    let (x, _, m') ← viewCall prog ".LvoteDomain" m [s, 2 ^ 64 - 1, 5, 2 ^ 63 + 9]
    let want := domainValue wide v s
    ok := ok && x == want.2 && tables m' == tables m && stateOf B m' == stateOf B m
    rs := rs ++ [(want.1, x)]
  return (rs, ok)

/-- A concrete state with the two forks of `forkBlocks`, `F` at the block 101 and `J` at the block
102, so that the blocks 102, 103 and 104 are viable heads, and the slots of the blocks and the times
they were received `metadata`. -/
def domainState (metadata : List (Nat × Nat × Nat)) : List UInt8 :=
  viewState forkBlocks 101 102 3 4 0 metadata [] []

/-- Slots and times for `domainState`: genesis of the slot 0, received at −∞; the blocks 101 and 105
of the slot 1, received at the time 7; the block 102 of the slot 2, at the time 10; the block 103 of
the slot 3, at the time 12; the block 104 of the slot 2, at the time 11; and the block 106 of the
slot 2, at +∞. -/
def domainMetadata : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (1, 1, 7), (1, 1, 7), (2, 1, 10), (3, 1, 12), (2, 1, 11), (2, 2, 0)]

-- The concrete state of `domainMetadata` at five slots; each pair is the voter block tree and the
-- set the subroutine returns. In the slot 3 the vote freeze is the time 11: the blocks 101 and 102
-- were received before it, the block 104 at it; the block 103, of the slot, is there with its
-- ancestors in the tree of the frame, and the set is these three blocks (26). In the slot 4 the
-- block 104 is there too, and the block 106, received at +∞, is not (58). In the slot 2 the vote
-- freeze is the time 7, and the voter block tree is the blocks of the slot, 102, 104 and 106, and
-- their ancestor 101 (106); the block 106 is under no viable head, and the set is the others (42).
-- In the slot 1 the voter block tree is the block 101 alone, the one block of the slot in the tree
-- of the frame: it has no viable head, the vote domain is the tree of the frame, and the set is its
-- viable tree (58). In the slot 0 no block was received before the vote freeze, and genesis, of the
-- slot, is not in the tree of the frame: the same set.
#slow (domainRun false (domainState domainMetadata) [3, 4, 2, 1, 0]).toOption
  == some ([(26, 26), (58, 58), (106, 42), (2, 58), (0, 58)], true)
-- In the slot 0, where no time is before the vote freeze: the block 101, received at the time 0,
-- and the block 103, of the slot 3, are not in the voter block tree; the block 102, received at
-- −∞, and the block 106, of the slot 0, with its ancestor 101, are (74). The one viable head of
-- it is the block 102, and the set is that block and the block 101 (10). The same in the slot 5,
-- with the vote freeze at the time 19: every block of the tree of the frame but the block 104,
-- received at +∞.
#slow (domainRun false
    (domainState [(0, 0, 0), (1, 1, 0), (1, 1, 7), (2, 0, 0), (3, 1, 0), (2, 2, 0), (0, 1, 0)])
    [0, 5]).toOption
  == some ([(74, 10), (90, 26)], true)
-- With `Δ` at 3 the vote freeze of the slot 3 is the time 33: the blocks 101, 103 and 106 were
-- received before it, the block 102 at it and the block 104 after it, and no block is of the
-- slot. The voter block tree is these three blocks (82), and the set is the viable head 103 and
-- its ancestor in the vote domain, the block 101 (18). With `Δ` at 1, where the vote freeze is
-- the time 11, the block 106 was received at it, and the vote domain is the tree of the frame.
#slow [true, false].map (fun wide => (domainRun wide
    (domainState
      [(0, 0, 0), (1, 1, 32), (1, 1, 0), (2, 1, 33), (2, 1, 32), (2, 1, 34), (2, 1, 11)])
    [3]).toOption)
  == [some ([(82, 18)], true), some ([(0, 58)], true)]
-- A concrete state that is full, a chain of sixteen blocks with `F` at the third and the last block
-- the one viable head. In the slot 5 every block of the tree of the frame was received before the
-- vote freeze, and the set is that tree. In the slot 1 the voter block tree is the blocks up to the
-- twelfth, of the slot 1; it has no viable head, and the set is the tree of the frame again. And
-- `F` at a root no block has: the tree of the frame, the vote domain and the set are empty.
#slow ((domainRun false fullViewState [5, 1]).toOption,
    (domainRun false (viewState forkBlocks 999 102 3 4 3 domainMetadata [] []) [3, 0]).toOption)
  == (some ([(2 ^ 16 - 4, 2 ^ 16 - 4), (2 ^ 12 - 4, 2 ^ 16 - 4)], true),
    some ([(0, 0), (0, 0)], true))
-- A block that is no viable head and is older than the viable heads: the block 106, a child of
-- `F` beside the block 102, with `J` at the block 102. Every block of the tree of the frame was
-- received before the vote freeze (30); the set is the viable heads 102 and 103 and their
-- ancestor 101 (26), without the block 106.
#slow (domainRun false
    (viewState [(100, none, 1), (101, some 100, 2), (106, some 101, 3), (102, some 101, 3),
        (103, some 102, 4)] 101 102 3 4 3 (List.replicate 5 (1, 1, 0)) [] []) [3]).toOption
  == some ([(30, 26)], true)
-- The walk to the head of a vote: `head` through the set `voteDomain` returns for the concrete
-- state of `domainMetadata` in the slot 2 (42), with a vote for each of the blocks 104 and 106 in
-- the pool of the slot before. From the block 101 the walk goes to the block 102 and on to the
-- block 104, of the slot; it does not go to the block 106, outside the set. And `headValueIn`
-- through the viable tree of the vote domain is `walkValue` through that set from the anchor.
#slow
  let B := viewState forkBlocks 101 102 3 4 2 domainMetadata [(0, 104, 5), (1, 106, 5)] []
  let v := absNodeValue 3 B
  let V := viewValue v 2 0 0 3 false
  let inT := fun r => (42).testBit (indexValue v.sigma (some r))
  ((domainRun false B [2]).toOption, (headRun headSubroutines B 2 0 0 3 false [42]).toOption,
    headValueIn v (viableIn v.sigma (voteDomainValue SP3 v 2)) v.locks V 1 2 ==
      walkValue v inT V 1 2 (anchorValue v.sigma v.locks 2)) ==
  (some ([(106, 42)], true), some ([[5, 5, 2, 5, 4, 5, 6]], 5, true), true)

/-! ## The subroutines the calls of the AC share: the lock table and the optimistic confirmation -/

/-- The memory `m` with the locks `l` in the lock table after the view table at `0x900000`. -/
def withLockTable (m : Mem 64) (l : List (Nat × Nat × Nat × Nat)) : Mem 64 :=
  let w := fun (m : Mem 64) (e : Nat × Nat) =>
    Mem.storeInt m (0x900000 + .ofNat 64 (8 * (lockTableAt + e.1))) 8 (e.2 : Int)
  ((0, l.length) :: l.zipIdx.flatMap fun (k, i) =>
    [(1 + lockQwords * i, k.1), (2 + lockQwords * i, k.2.1), (3 + lockQwords * i, k.2.2.1),
      (4 + lockQwords * i, k.2.2.2)]).foldl w m

/-- `lockLoad` and `lockStore` of `prog` in kraken's semantics on the concrete state `B`, with the
locks `extra`, with 1 or 0 for a fast one or not, put after those `lockLoad` leaves in the lock
table. Returned are what `lockStore` returns and the locks of the lock table after it; and whether
`lockLoad` left the locks of the concrete state, the locks after `lockStore` are `List.dedup` of all
of them, it returns 1 and leaves them in the concrete state when they are at most `lockCapacity`,
and returns 0 and leaves the concrete state as it is otherwise, with nothing else of the concrete
state, of the block table and of the view table written. The registers the subroutines write start
with other quadwords than 0. -/
def storeRun (prog : Program) (B : List UInt8) (extra : List (Nat × Nat × Nat × Nat)) :
    Except String (Nat × List (Nat × Nat × Nat × Nat) × Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let m := Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
    (List.replicate (8 * tablesQwords) (7 : UInt8))
  let (_, _, m₁) ← viewCall prog ".LlockLoad" m [2 ^ 64 - 1, 5, 2 ^ 63 + 9, 7]
  let want := (v.locks ++ extra.map fun k =>
    ({ block := k.1, slot := k.2.1, fast := k.2.2.1 != 0, expiry := k.2.2.2 } : AC.Lock)).dedup
  let (x, _, m') ← viewCall prog ".LlockStore" (withLockTable m₁ (lockTable m₁ ++ extra))
    [2 ^ 64 - 1, 5, 2 ^ 63 + 9, 7]
  let B' := stateOf B m'
  let lo := 8 * locksAt
  let hi := 8 * latestConfirmedAt
  let ok := lockTable m₁ == lockListQwords v.locks && stateOf B m₁ == stateOf B m &&
    lockTable m' == lockListQwords want && viewTables m' == viewTables m &&
    (if want.length ≤ lockCapacity then
      x == 1 && lockListQwords (absNodeValue 3 B').locks == lockListQwords want &&
        B'.take lo == (stateOf B m).take lo && B'.drop hi == (stateOf B m).drop hi
    else x == 0 && B' == stateOf B m)
  return (x, lockTable m', ok)

-- The ten locks of `unlockState`, where the last is the second again with 7 for a fast lock, and
-- three more in the lock table: the first lock again, a new one, and the new one again. Each stays
-- once, at the place of its last copy: the lock on the block 103 of the slot 2 where the tenth lock
-- was, with 1 for a fast lock, the first lock after the locks of the concrete state, and the new
-- one last.
#slow (storeRun acSubroutines
    (withLocks (viewState forkBlocks 101 999 3 4 3 (forkMetadata 2) [] [])
      [(103, 0, 1, 9), (103, 2, 7, 9), (104, 1, 1, 5), (106, 1, 0, 3), (105, 0, 1, 99),
        (102, 1, 1, 2), (999, 0, 1, 99), (101, 2 ^ 64 - 1, 1, 2 ^ 64 - 1), (100, 0, 0, 9),
        (103, 2, 1, 9)])
    [(103, 0, 1, 9), (107, 3, 0, 4), (107, 3, 0, 4)]).toOption
  == some (1, [(104, 1, 1, 5), (106, 1, 0, 3), (105, 0, 1, 99), (102, 1, 1, 2), (999, 0, 1, 99),
      (101, 2 ^ 64 - 1, 1, 2 ^ 64 - 1), (100, 0, 0, 9), (103, 2, 1, 9), (103, 0, 1, 9),
      (107, 3, 0, 4)], true)
-- The sixteen locks of `fullUnlockState`. With no lock more, and with the last two again, they fit;
-- with one new lock, and with two, they are seventeen and eighteen, and the concrete state is left
-- as it is; with fifteen locks in the concrete state and two new ones that are the same lock,
-- sixteen. And no lock at all.
#slow [(fullUnlockState, ([] : List (Nat × Nat × Nat × Nat))),
      (fullUnlockState, [(114, 2, 0, 5), (115, 3, 1, 6)]),
      (fullUnlockState, [(114, 2, 1, 5)]), (fullUnlockState, [(1, 2, 1, 4), (114, 2, 0, 6)]),
      (withLocks fullViewState ((List.range 15).map fun i => (100 + i, i % 6, i % 2, 5 + i % 2)),
        [(1, 2, 1, 4), (1, 2, 1, 4)]),
      (fullViewState, [])].map (fun (B, extra) =>
    (storeRun acSubroutines B extra).toOption.map fun r => (r.1, r.2.1.length, r.2.2))
  == [some (1, 16, true), some (1, 16, true), some (0, 17, true), some (0, 18, true),
      some (1, 16, true), some (1, 0, true)]

/-- The subroutines of a call of the AC with the optimistic confirmation, for three validators and
the parameters `Δ`, `k`, `c` and `committee`, with the switch `on`. -/
def optimisticSubroutines (Δ k c committee : Nat) (on : Bool) : Program :=
  acSubroutines ++ joined Δ ++ unlock committee ++ fastLock k c ++ optimistic Δ 3 committee on

/-- The concrete state `B` with the votes `pool` in the pool of the slot `m`, for each its `val`,
its `head` and the time it was accepted, and the root `latest` as `latest_confirmed`. -/
def withPool (B : List UInt8) (pool : List (Nat × Nat × Nat)) (latest : Nat) : List UInt8 :=
  writes B <|
    ((poolAt 1, pool.length) :: (latestConfirmedAt, latest) ::
      pool.zipIdx.flatMap fun (x, i) =>
        [(poolAt 1 + 1 + voteQwords * i, x.1), (poolAt 1 + 1 + voteQwords * i + 1, x.2.1),
         (poolAt 1 + 1 + voteQwords * i + 2, x.2.2)]).map
      fun (e : Nat × Nat) => (e.1, BitVec.ofNat 64 e.2)

/-- `optimistic` of `prog` in kraken's semantics on the concrete state `B`, with the block table
`blockTable` fills and the lock table `lockLoad` fills, for each slot and time of `calls`, each time
from that memory, against `want`, the optimistic confirmation on abstract values for the parameters
of `prog`. Returned are, for each call, the locks of the lock table and `latest_confirmed` of the
concrete state after it; and whether these are those of the value `want` gives for the abstract
value of `B`, with nothing else of the concrete state, of the block table and of the view table
written. -/
def optimisticRun (prog : Program) (want : AbsNodeValue 3 → Nat → Nat → AbsNodeValue 3)
    (B : List UInt8) (calls : List (Nat × Nat)) :
    Except String (List (List (Nat × Nat × Nat × Nat) × Nat) × Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let (_, _, m) ← viewCall prog ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) [0, 0, 0, 0]
  let (_, _, m) ← viewCall prog ".LlockLoad" m [0, 0, 0, 0]
  let lo := 8 * latestConfirmedAt
  let mut ok := true
  let mut rs := []
  for (s, t) in calls do
    let (_, _, m') ← viewCallOn 40 prog ".Loptimistic" m [s, t, 2 ^ 64 - 1, 2 ^ 63 + 9]
    let w := want v t s
    let B' := stateOf B m'
    let latest := (absNodeValue 3 B').latestConfirmed
    ok := ok && lockTable m' == lockListQwords w.locks && latest == w.latestConfirmed &&
      viewTables m' == viewTables m && B'.take lo == (stateOf B m).take lo &&
      B'.drop (lo + 8) == (stateOf B m).drop (lo + 8)
    rs := rs ++ [(lockTable m', latest)]
  return (rs, ok)

/-- A concrete state in the slot 3 with the two forks of `forkBlocks` and `F` at the block 101; in
the pool of the slot, the votes `pool`; the locks `locks`; and `latest` as `latest_confirmed`. -/
def optimisticState (pool : List (Nat × Nat × Nat)) (locks : List (Nat × Nat × Nat × Nat))
    (latest : Nat) : List UInt8 :=
  withPool (withLocks (viewState forkBlocks 101 102 3 4 3 (forkMetadata 2) [] []) locks) pool latest

/-- Votes of the three validators: the validator 0 for the block 103, after it a vote for that
block with a `val` that is no validator, the validator 1 for the block 104 and again for the block
102, and the validator 2 for the block 106, for the block 105, outside the tree of the frame, and
for a root no block has. -/
def optimisticPool : List (Nat × Nat × Nat) :=
  [(0, 103, 12), (3, 103, 12), (1, 104, 12), (1, 102, 13), (2, 106, 12), (2, 105, 12),
    (2, 999, 12)]

-- With a committee of 3 the threshold is three voters: the block 101 alone has the three
-- validators, through the blocks 103, 104 and 106. No lock is there: the new lock is on the
-- block 101, expires `c` slots after the slot 3, and `latest_confirmed`, genesis, outside the
-- tree of the frame, moves to the block 101. At the time 14, which is not before `4Δ·s + 2Δ`,
-- and in the slot 0, nothing happens.
#slow (optimisticRun (optimisticSubroutines 1 2 2 3 true) (optimisticValue (spWith 3))
    (optimisticState optimisticPool [] 100) [(3, 13), (3, 14), (0, 1)]).toOption
  == some ([([(101, 3, 1, 5)], 101), ([], 100), ([], 100)], true)
-- With a committee of 2 the threshold is two voters, and the block 102 has the validators 0 and
-- 1: the deepest. The locks: a fast one of the slot 2 on the block 104, moved back to nothing
-- else than itself, a viable head, that expires after the slot 9; one that is not fast; one of
-- the slot 3; one that expired; and one on the block 106, which is not viable and is moved back
-- to the block 101. The highest live lock is on the block 104, of which the block 102 is an
-- ancestor. The new lock expires at `s + k`, below 9 + `c`. `latest_confirmed` at the block 103,
-- of which the block 102 is an ancestor, stays; at the block 106 it moves. With a committee of
-- 3, the block 101 is selected, with the same locks.
#slow
  let locks := [(104, 2, 1, 9), (102, 1, 0, 50), (101, 3, 1, 60), (103, 0, 1, 2), (106, 1, 0, 3)]
  let live := [(104, 2, 1, 9), (102, 1, 0, 50), (101, 3, 1, 60), (101, 1, 0, 3)]
  ((optimisticRun (optimisticSubroutines 1 2 2 2 true) (optimisticValue (spWith 2))
      (optimisticState optimisticPool locks 103) [(3, 12)]).toOption,
    (optimisticRun (optimisticSubroutines 1 2 2 2 true) (optimisticValue (spWith 2))
      (optimisticState optimisticPool locks 106) [(3, 12)]).toOption,
    (optimisticRun (optimisticSubroutines 1 2 2 3 true) (optimisticValue (spWith 3))
      (optimisticState optimisticPool locks 999) [(3, 12)]).toOption)
  == (some ([(live ++ [(102, 3, 1, 5)], 103)], true),
    some ([(live ++ [(102, 3, 1, 5)], 102)], true),
    some ([(live ++ [(101, 3, 1, 5)], 101)], true))

/-- The parameters of `SP3` with a lock window `k` of 5 and a committee of `c`. -/
abbrev spWindow (c : Nat) : AC.ACParams :=
  { SP3 with k := 5, two_le_k := by decide, committeeSize := c }

/-- The parameters of `SP3` with a committee of 0 and the optimistic confirmation switched off. -/
abbrev spOff : AC.ACParams := { SP3 with committeeSize := 0, optimistic := false }

/-- The concrete state `B` with the time `r` as `restart_time`. -/
def withRestart (B : List UInt8) (r : Nat) : List UInt8 :=
  writes B [(restartTimeAt, 1#64), (restartTimeAt + 1, BitVec.ofNat 64 r)]

-- The veto, with a committee of 1, where one voter is enough, and a lock window of 5. With no
-- lock the blocks 103 and 104 are the deepest with a voter, and the block 103 has the smaller
-- root; the new lock expires `c` slots after the slot 3. With a live lock on the block 104 the
-- block 103, which is neither an ancestor of it nor has it as an ancestor, is not selected, and
-- the block 104 is; the lock is fast, of the slot 2, and expires after the slot 4: the new one
-- expires after the slot 6. With that lock not fast and a fast one on the block 101 that expires
-- after the last slot of 64 bits, the new lock expires at `s + k`. With the lock on the block
-- 102, an ancestor of the block 103, that block is selected. And with a committee of 3, where
-- the block 101 is selected, the fast lock that counts for the expiry is the second of two.
#slow [([] : List (Nat × Nat × Nat × Nat)), [(104, 2, 1, 4)],
      [(104, 1, 0, 2 ^ 64 - 1), (101, 0, 1, 2 ^ 64 - 1)], [(102, 2, 0, 4)]].map (fun locks =>
    (optimisticRun (optimisticSubroutines 1 5 2 1 true) (optimisticValue (spWindow 1))
      (optimisticState optimisticPool locks 100) [(3, 12)]).toOption)
  == [some ([([(103, 3, 1, 5)], 103)], true),
      some ([([(104, 2, 1, 4), (104, 3, 1, 6)], 104)], true),
      some ([([(104, 1, 0, 2 ^ 64 - 1), (101, 0, 1, 2 ^ 64 - 1), (104, 3, 1, 8)], 104)], true),
      some ([([(102, 2, 0, 4), (103, 3, 1, 5)], 103)], true)]
#slow (optimisticRun (optimisticSubroutines 1 5 2 3 true) (optimisticValue (spWindow 3))
    (optimisticState optimisticPool [(102, 1, 0, 50), (104, 2, 1, 4)] 100) [(3, 12)]).toOption
  == some ([([(102, 1, 0, 50), (104, 2, 1, 4), (101, 3, 1, 6)], 101)], true)
-- The latest expiry is that of the first of two fast locks of a slot before the slot 3; a fast
-- lock of the slot 3 itself, which expires later, does not count.
#slow (optimisticRun (optimisticSubroutines 1 5 2 3 true) (optimisticValue (spWindow 3))
    (optimisticState optimisticPool [(104, 2, 1, 5), (102, 1, 1, 4), (101, 3, 1, 6)] 100)
    [(3, 12)]).toOption
  == some ([([(104, 2, 1, 5), (102, 1, 1, 4), (101, 3, 1, 6), (101, 3, 1, 7)], 101)], true)
-- One vote, for the block 106, with a committee of 1: the block 106, which is not viable, is
-- selected; the new lock goes to its viable ancestor, the block 101, and `latest_confirmed` to
-- the block 106 itself. With a committee of 0 and no vote every block of the tree of the frame
-- is selected, and the block 103 is the deepest. With the switch off nothing happens. And with
-- votes for the block 105 and for genesis alone, outside the tree of the frame, no block has a
-- voter, and nothing happens. With a committee of 2, two votes for the block 102 and a lock on
-- the block 101, an ancestor of it, the block 102 is selected.
#slow ((optimisticRun (optimisticSubroutines 1 2 2 1 true) (optimisticValue (spWith 1))
      (optimisticState [(2, 106, 12)] [] 100) [(3, 12)]).toOption,
    (optimisticRun (optimisticSubroutines 1 2 2 0 true) (optimisticValue (spWith 0))
      (optimisticState [] [] 100) [(3, 12)]).toOption,
    (optimisticRun (optimisticSubroutines 1 2 2 0 false) (optimisticValue spOff)
      (optimisticState [] [] 100) [(3, 12)]).toOption,
    (optimisticRun (optimisticSubroutines 1 2 2 1 true) (optimisticValue (spWith 1))
      (optimisticState [(0, 105, 12), (1, 100, 12)] [] 100) [(3, 12)]).toOption,
    (optimisticRun (optimisticSubroutines 1 2 2 2 true) (optimisticValue (spWith 2))
      (optimisticState [(0, 102, 12), (1, 102, 12)] [(101, 2, 0, 9)] 100) [(3, 12)]).toOption)
  == (some ([([(101, 3, 1, 5)], 106)], true), some ([([(103, 3, 1, 5)], 103)], true),
    some ([([], 100)], true), some ([([], 100)], true),
    some ([([(101, 2, 0, 9), (102, 3, 1, 5)], 102)], true))
-- A node that restarted at the time 9, after the start of the slot 2, has not joined in the slot
-- 3, and nothing happens; one that restarted at the time 8 has. With `Δ` at 3, in the slot 3 the
-- time 41 is before `4Δ·s + 2Δ` and the time 42 is not.
#slow ([9, 8].map (fun r =>
      (optimisticRun (optimisticSubroutines 1 2 2 0 true) (optimisticValue (spWith 0))
        (withRestart (optimisticState [] [] 100) r) [(3, 12)]).toOption),
    (optimisticRun (optimisticSubroutines 3 2 2 0 true)
      (optimisticValue { SPWide with committeeSize := 0 })
      (optimisticState [] [] 100) [(3, 41), (3, 42)]).toOption)
  == ([some ([([], 100)], true), some ([([(103, 3, 1, 5)], 103)], true)],
    some ([([(103, 3, 1, 5)], 103), ([], 100)], true))

/-- A concrete state that is full, `fullViewState`, in the slot 5, with sixteen votes in the pool of
the slot, the vote `i` of the validator `i % 3` for the block `i`, the locks `locks`, and the last
block as `latest_confirmed`. -/
def fullOptimisticState (locks : List (Nat × Nat × Nat × Nat)) : List UInt8 :=
  withPool (withLocks fullViewState locks) ((List.range 16).map fun i => (i % 3, 100 + i, 17)) 115

-- A concrete state that is full, with a committee of 3: the three validators vote for a block at or
-- after the fourteenth, which is selected. With the sixteen locks of `fullUnlockState`, fourteen
-- are live, and the new one is the fifteenth; `latest_confirmed`, the last block, stays. With
-- sixteen live locks the lock table holds seventeen after it, one more than a concrete state.
#slow [(List.range 16).map (fun i => (100 + i, i % 6, i % 2, 5 + i % 2)),
      (List.range 16).map (fun i => (102 + i % 14, i, i % 2, 9))].map (fun locks =>
    (optimisticRun (optimisticSubroutines 1 2 2 3 true) (optimisticValue (spWith 3))
      (fullOptimisticState locks) [(5, 21)]).toOption.map
        fun r => (r.1.map fun x => (x.1.length, x.1.getLast?, x.2), r.2))
  == [some ([(15, some (113, 5, 1, 7), 115)], true), some ([(17, some (113, 5, 1, 7), 115)], true)]

/-! ## The subroutines the calls of the AC share: the voting transition and the confirmation
update -/

/-- All the subroutines the calls of the AC share but `fgSource`, for three validators and the
parameters `Δ`, `k`, `c` and `committee`, with genesis at the root 100. -/
def transitionSubroutines (Δ k c committee : Nat) : Program :=
  headSubroutines ++ joined Δ ++ unlock committee ++ voteDomain Δ ++ fastLock k c ++
    optimistic Δ 3 committee true ++ tryVote Δ ++ confirmation Δ k 100 committee

/-- The quadwords of the metadata of the blocks, but the times they were received, and those of the
part of `Λ`, of a concrete state. -/
def metadataQwords (B : List UInt8) : List (BitVec 64) :=
  let L := B.drop (8 * sigmaQwords)
  ((List.range (acAt - sigmaQwords)).filter fun i =>
    i % metaQwords < metaStampAt || metaQwords * blockCapacity ≤ i).map (qwordAt L)

/-- The subroutine of `prog` at the label `entry` in kraken's semantics on the concrete state `B`,
with the block table `blockTable` fills and the lock table `lockLoad` fills, for each of the
arguments `calls` (`rdx`, `rcx`, `r8`, `r9`), each time from that memory, against `want`: what the
subroutine returns in `rax` and in `rdx`, where that counts, and the value after it, for the
abstract value of `B`. Returned are, for each call, `rax` where it counts, the locks of the lock
table, and of the concrete state the last place of `saved`, `latest_confirmed` and `voted_slot`; and
whether `rax` and `rdx` are right, the abstract value of the concrete state is the one of `want` but
for the locks, which are in the lock table, and nothing else of the concrete state and of the block
table is written. After 0 in `rax`, where the call is to be rejected, the value is not compared. -/
def transitionRun (prog : Program) (entry : String)
    (want : AbsNodeValue 3 → List Nat → (Option Nat × Option Nat) × AbsNodeValue 3) (B : List UInt8)
    (calls : List (List Nat)) :
    Except String
      (List (Option Nat × List (Nat × Nat × Nat × Nat) × Option Nat × Nat × Option Nat) ×
        Bool) := do
  let v : AbsNodeValue 3 := absNodeValue 3 B
  let (_, _, m) ← viewCall prog ".LblockTable"
    (Mem.storeBytes (B.At (0x10000 : BitVec 64)) 0x900000
      (List.replicate (8 * tablesQwords) (7 : UInt8))) [0, 0, 0, 0]
  let (_, _, m) ← viewCall prog ".LlockLoad" m [0, 0, 0, 0]
  let mut ok := true
  let mut rs := []
  for a in calls do
    let (x, d, m') ← viewCallOn 110 prog entry m a
    let ((x', d'), w) := want v a
    let B' := stateOf B m'
    let v' : AbsNodeValue 3 := absNodeValue 3 B'
    ok := ok && (x'.all fun r => x == r) && (d'.all fun r => d == r) &&
      metadataQwords B' == metadataQwords B &&
      (viewTables m').take tableQwords == (viewTables m).take tableQwords &&
      (x' == some 0 || (advanceSummary v' == advanceSummary { w with locks := v.locks } &&
        lockTable m' == lockListQwords w.locks &&
        (v'.metadata.zip w.metadata).all fun e => decide (e.1.stamp = e.2.stamp)))
    rs := rs ++ [(x', lockTable m', v'.saved.getLast?.join, v'.latestConfirmed, v'.votedSlot)]
  return (rs, ok)

/-- What `tryVote` should return and leave for the arguments `a`, the slot, the time, the validator
and its permission: 2 and the root of the head for a vote, 1 for none, and 0 when the pool has no
room for the vote (`tryVoteValue`). -/
def tryVoteWant (sp : AC.ACParams) (h : sp.n = 3) (v : AbsNodeValue 3) (a : List Nat) :
    (Option Nat × Option Nat) × AbsNodeValue 3 :=
  let r := tryVoteValue sp (h ▸ v) (h ▸ Fin.ofNat 3 a[2]!) (a[3]! != 0) a[1]! a[0]!
  ((some (if voteCapacity < r.1.pool.length then 0 else if r.2.isSome then 2 else 1),
    if voteCapacity < r.1.pool.length then none else r.2.map fun x => x.head), h ▸ r.1)

/-- `transitionRun` for `tryVote` with the parameters of `SP3` and a committee of `committee`. -/
def tryVoteRun (committee : Nat) (B : List UInt8) (calls : List (List Nat)) :=
  transitionRun (transitionSubroutines 1 2 2 committee) ".LtryVote"
    (tryVoteWant (spWith committee) rfl) B
    calls

/-- The concrete state `B` with the slot `s` as `voted_slot`. -/
def withVoted (B : List UInt8) (s : Nat) : List UInt8 :=
  writes B [(votedSlotAt, 1#64), (votedSlotAt + 1, BitVec.ofNat 64 s)]

/-- A concrete state in the slot 3 with the two forks of `forkBlocks`, `F` at the block 101 and the
blocks 102, 103 and 104 the viable heads, the block 103 of the slot `slot103`; in the pool of the
slot 2, the votes `before`; a lock on the block 103 of the slot 0; and in the pool of the slot 3 the
votes `pool`. -/
def tryVoteState (slot103 : Nat) (before pool : List (Nat × Nat × Nat)) : List UInt8 :=
  withPool (withLocks (viewState forkBlocks 101 102 3 4 3
    [(0, 0, 0), (1, 1, 7), (1, 1, 7), (2, 1, 9), (slot103, 1, 10), (2, 1, 9), (2, 1, 9)] before [])
    [(103, 0, 0, 9)]) pool 100

/-- A vote of each of the three validators for the block 104. -/
def threeFor104 : List (Nat × Nat × Nat) := [(0, 104, 5), (1, 104, 5), (2, 104, 5)]

-- The three validators voted for the block 104 in the slot 2, which is the head from the block
-- 102. At the time 13, `4Δ·s + Δ`: the lock on the block 103, which has three opponents, moves to
-- the block 102, the vote for the block 104 enters the pool as the third, and the optimistic
-- confirmation locks that block and moves `latest_confirmed`. Without the permission there is no
-- vote, and the locks and `voted_slot` change all the same. At the time 12 the head is not of the
-- slot 3: the lock goes back to the block 103, and nothing else happens. At the time 14 nothing
-- happens.
#slow (tryVoteRun 3 (tryVoteState 3 threeFor104 [(0, 104, 12), (1, 104, 12)])
    [[3, 13, 2, 1], [3, 13, 2, 0], [3, 12, 2, 1], [3, 14, 2, 1]]).toOption
  == some ([(some 2, [(102, 0, 0, 9), (104, 3, 1, 5)], none, 104, some 3),
      (some 1, [(102, 0, 0, 9)], none, 100, some 3), (some 1, [(103, 0, 0, 9)], none, 100, none),
      (some 1, [(103, 0, 0, 9)], none, 100, none)], true)
-- The head is the block 103, of the slot 3: the node votes at the time 12 already. And at the
-- time 13, where every quadword but 0 is a permission. One vote is not enough for the optimistic
-- confirmation.
#slow (tryVoteRun 3 (tryVoteState 3 [(0, 103, 5), (1, 102, 5)] [])
    [[3, 12, 2, 1], [3, 13, 0, 2 ^ 63]]).toOption
  == some ([(some 2, [(103, 0, 0, 9)], none, 100, some 3), (some 2, [(103, 0, 0, 9)],
      none, 100, some 3)], true)
-- A `voted_slot` 2 does not keep the node from voting, and 3 does; a restart at the time 8 does
-- not, and one at the time 9, after the start of the slot 2, does.
#slow
  let B := tryVoteState 3 threeFor104 []
  ([withVoted B 2, withVoted B 3, withRestart B 8, withRestart B 9].map fun B =>
      (tryVoteRun 3 B [[3, 13, 2, 1]]).toOption)
  == [some ([(some 2, [(102, 0, 0, 9)], none, 100, some 3)], true),
      some ([(some 1, [(103, 0, 0, 9)], none, 100, some 3)], true),
      some ([(some 2, [(102, 0, 0, 9)], none, 100, some 3)], true),
      some ([(some 1, [(103, 0, 0, 9)], none, 100, none)], true)]
-- The room in the pool of the slot 3. With sixteen votes the vote does not fit, and the call is
-- to be rejected; with fifteen it does. With sixteen votes of which one is the vote itself, and
-- with sixteen of which two are of the validator, the vote does not enter, and the node votes.
#slow [(List.range 16).map (fun i => (i % 2, 104, i)),
      (List.range 15).map (fun i => (i % 2, 104, i)),
      (List.range 16).map (fun i => (if i = 9 then 2 else i % 2, 104, i)),
      (List.range 16).map (fun i => (2, 102 + i % 2, i))].map (fun pool =>
    (tryVoteRun 3 (tryVoteState 3 threeFor104 pool) [[3, 13, 2, 1]]).toOption)
  == [some ([(some 0, [(102, 0, 0, 9)], none, 100, some 3)], true),
      some ([(some 2, [(102, 0, 0, 9), (104, 3, 1, 5)], none, 104, some 3)], true),
      some ([(some 2, [(102, 0, 0, 9), (104, 3, 1, 5)], none, 104, some 3)], true),
      some ([(some 2, [(102, 0, 0, 9)], none, 100, some 3)], true)]
-- In the slot 0, where the view is empty: no vote at the time 0, though the head, the block 103,
-- is of the slot; a vote at the time 1, with the locks as they were, also one that is not live.
#slow (tryVoteRun 1 (withLocks (viewState forkBlocks 101 102 3 4 0
      ((0, 0, 0) :: List.replicate 6 (0, 1, 0)) [] [])
      [(103, 0, 0, 9), (106, 0, 1, 0), (105, 0, 1, 4)])
    [[0, 0, 1, 1], [0, 1, 1, 1], [0, 1, 1, 0]]).toOption
  == some ([(some 1, [(103, 0, 0, 9), (106, 0, 1, 0), (105, 0, 1, 4)], none, 100, none),
      (some 2, [(103, 0, 0, 9), (106, 0, 1, 0), (105, 0, 1, 4)], none, 100, some 0),
      (some 1, [(103, 0, 0, 9), (106, 0, 1, 0), (105, 0, 1, 4)], none, 100, some 0)], true)

/-- `transitionRun` for `confirmation` on the concrete state `B`, whose current slot is `s`, with
the parameters `sp`, those of `SP3` but for a lock window of `k` and a committee of `committee`: the
update of the slot `s − 1` (`updateConfirmationValue`). -/
def confirmationRun (sp : AC.ACParams) (h : sp.n = 3) (B : List UInt8) (s : Nat) :=
  transitionRun (transitionSubroutines 1 sp.k 2 sp.committeeSize) ".Lconfirmation"
    (fun v a => ((none, none), h ▸ updateConfirmationValue sp (h ▸ v) (a[0]! - 1))) B
    [[s, 5, 2 ^ 64 - 1, 2]]

/-- A concrete state in the slot 3 with the two forks of `forkBlocks`, the root `F`, and the blocks
102, 103 and 104 viable heads when `F` is an ancestor of them; every block but genesis of the slot 2
and received at the time 9, but the block 103 at the time `time103`; in the pool of the slot 2, the
votes `pool`; `saved` at the places 3 to 7, the slots −2 to 2, the roots `saved`, where 0 stands for
none; the locks `locks`; and the block 106 as `latest_confirmed`. -/
def confirmationState (F time103 : Nat) (pool : List (Nat × Nat × Nat)) (saved : List Nat)
    (locks : List (Nat × Nat × Nat × Nat)) : List UInt8 :=
  writes (withPool (withLocks (viewState forkBlocks F 102 3 4 3
      [(0, 0, 0), (2, 1, 9), (2, 1, 9), (2, 1, 9), (2, 1, time103), (2, 1, 9), (2, 1, 9)] pool [])
      locks) [] 106) <|
    saved.zipIdx.flatMap fun (r, i) =>
      [(savedAt + 2 * (3 + i), if r = 0 then 0#64 else 1#64),
        (savedAt + 2 * (3 + i) + 1, BitVec.ofNat 64 r)]

/-- Two votes for the block 103 and one for the block 104. -/
def confirmationPool : List (Nat × Nat × Nat) := [(0, 103, 8), (1, 103, 8), (2, 104, 8)]

-- Three supporters of the block 102 and two of the block 103, which is the result. With a
-- committee of 3, a fast lock goes on the block 103: it expires `c` slots after the live fast
-- lock of the slot 1, which is cut to `k` slots after the slot 2. The block 104 is saved for the
-- slot 1, and the lock that is not fast goes on the block 102, the deepest ancestor of both. The
-- lock that expired is dropped, the highest live lock is on the block 102, and `latest_confirmed`
-- moves to the block 103.
#slow (confirmationRun (spWith 3) rfl (confirmationState 101 9 confirmationPool
    [0, 0, 0, 104, 101] [(102, 1, 1, 3), (101, 0, 0, 2)]) 3).toOption
  == some ([(none, [(102, 1, 1, 3), (103, 2, 1, 4), (102, 2, 0, 4)], some 103, 103, none)], true)
-- With a lock window of 5, the slots −2 to 1 have to be saved: with the blocks 103, 102, 106 and
-- 104 the block 101 is the deepest ancestor of them all; with one missing there is no such lock.
-- With a committee of 5 the fast lock goes on the block 102, and it expires `c` slots after the
-- slot 2; with a committee of 7 there is none.
#slow [(5, [103, 102, 106, 104, 0]), (5, [103, 0, 102, 104, 0]),
      (7, [0, 0, 0, 0, 0])].map (fun (c, saved) =>
    (confirmationRun (spWindow c) rfl (confirmationState 101 9 confirmationPool saved [])
      3).toOption)
  == [some ([(none, [(102, 2, 1, 4), (101, 2, 0, 7)], some 103, 103, none)], true),
      some ([(none, [(102, 2, 1, 4)], some 103, 103, none)], true), some ([(none, [],
      some 103, 103, none)], true)]
-- A lock on the block 104 vetoes the block 103: `latest_confirmed` stays, and the new locks go on
-- the block 102.
#slow (confirmationRun (spWith 3) rfl (confirmationState 101 9 confirmationPool [0, 0, 0, 103, 0]
    [(104, 2, 0, 9)]) 3).toOption
  == some ([(none, [(104, 2, 0, 9), (102, 2, 1, 4), (102, 2, 0, 4)], some 103, 106, none)], true)
-- Votes that are resolved at `4Δ·2 + 2Δ` or later count as votes, not as support: the block 103,
-- received at the time 10, has no supporter, and the block 101 has one of three voters. Nothing
-- is saved, though the place held a root, and the locks stay, also the one that expired. The same
-- without a vote.
#slow [confirmationPool, []].map (fun pool =>
    (confirmationRun (spWith 3) rfl (confirmationState 101 10 pool [0, 0, 0, 104, 104]
      [(102, 1, 1, 2)]) 3).toOption)
  == [some ([(none, [(102, 1, 1, 2)], none, 106, none)], true), some ([(none, [(102, 1, 1, 2)],
      none, 106, none)], true)]
-- With `F` at genesis and a vote for each of the blocks 105 and 102, the result is genesis: it is
-- saved, no lock goes on it, and `latest_confirmed`, the block 106 after it, stays. The same with
-- genesis the second block of a concrete state, and the first one a block without a child.
#slow [confirmationState 100 9 [(0, 105, 8), (1, 102, 8)] [0, 0, 0, 103, 0] [],
      viewState [(107, none, 1), (100, none, 1), (101, some 100, 2)] 100 100 1 2 3
        [(0, 0, 0), (0, 0, 0), (1, 1, 7)] [(0, 100, 5)] []].map (fun B =>
    (confirmationRun (spWith 3) rfl B 3).toOption)
  == [some ([(none, [], some 100, 106, none)], true), some ([(none, [], some 100, 100, none)],
      true)]
-- A concrete state that is full, in the slot 5, with sixteen live locks and one vote for the
-- fifteenth block: the two new locks are the seventeenth and the eighteenth of the lock table.
#slow (confirmationRun (spWith 2) rfl (writes (withLocks (viewState ((List.range 16).map fun i =>
        (100 + i, if i = 0 then none else some (99 + i), i + 1)) 102 999 15 16 5
      ((List.range 16).map fun i => (i % 5, 1, i)) [(0, 114, 16)] [])
      ((List.range 16).map fun i => (102 + i % 14, i, i % 2, 9)))
      [(savedAt + 12, 1#64), (savedAt + 13, 110#64)]) 5).toOption.map
    (fun r => (r.1.map fun x => (x.2.1.length, x.2.1.drop 16, x.2.2), r.2))
  == some ([(18, [(114, 4, 1, 6), (110, 4, 0, 6)], some 114, 114, none)], true)

/-- `transitionRun` for `admitVote` on the concrete state `B`, for votes with their `val`, `head`,
time and slot, against `admitValue`: 0 when the vote enters a pool with no room, and 1 otherwise. -/
def admitRun (B : List UInt8) (calls : List (List Nat)) :=
  transitionRun acSubroutines ".LadmitVote" (fun v a =>
    let w := admitValue v ⟨Fin.ofNat 3 a[0]!, a[3]!, a[1]!⟩ a[2]!
    ((some (if max w.pool.length w.poolBefore.length ≤ voteCapacity then 1 else 0), none), w)) B
    calls

/-- What each call of a `transitionRun` returns in `rax`, and whether all is right. -/
def returned {α : Type} (r : List (Option Nat × α) × Bool) : List (Option Nat) × Bool :=
  (r.1.map (·.1), r.2)

-- Votes at the time 20 in the slot 3: a new one of the slot 3 and one of the slot 2; the same
-- votes as the pools hold; a vote of the validator 1, with two in the pool of the slot 2, and
-- with one in that of the slot 3; and votes of the slots 1 and 4. Then in the slot 0, where the
-- slot `2 ^ 64 − 1` is not the slot before; and with full pools, where a new vote does not fit in
-- either and one the pool holds enters no more.
#slow
  let full := (List.range 16).map fun i => (i % 2, 200 + i % 2, i)
  (((admitRun (tryVoteState 3 [(0, 104, 5), (1, 104, 5), (1, 103, 5)] [(0, 102, 12), (1, 103, 12)])
        [[2, 103, 20, 3], [2, 999, 20, 2], [0, 102, 20, 3], [0, 104, 20, 2], [1, 102, 20, 2],
          [1, 104, 20, 3], [2, 103, 20, 1], [2, 103, 20, 4]]).toOption.map returned,
      (admitRun (initState 100).bytes [[1, 100, 2, 2 ^ 64 - 1], [1, 100, 2, 0]]).toOption.map
        returned,
      (admitRun (tryVoteState 3 full full)
        [[2, 103, 20, 3], [2, 103, 20, 2], [1, 201, 20, 3], [1, 201, 20, 2]]).toOption.map
        returned))
  == (some ([some 1, some 1, some 1, some 1, some 1, some 1, some 1, some 1], true),
      some ([some 1, some 1], true), some ([some 0, some 0, some 1, some 1], true))
-- `blockReceipt`: the block 103, received at the time 10, and the block 104, at +∞, are received
-- at the time 20; no block has the root 999.
#slow (transitionRun acSubroutines ".LblockReceipt"
    (fun v a => ((none, none), blockReceiptValue v a[0]! a[1]!))
    (viewState forkBlocks 101 999 3 4 3 (forkMetadata 2) [] [])
    [[103, 20, 0, 0], [104, 20, 0, 0], [999, 20, 0, 0]]).toOption.map returned
  == some ([none, none, none], true)

/-! ## The abstraction function of a block argument -/

/-- A block argument with the quadwords `l` from its first one on, and zeros after them. -/
def arg (l : List Nat) : List UInt8 :=
  writes (List.replicate argBytes 0) ((List.range l.length).zip (l.map (BitVec.ofNat 64)))

/-- What is compared of the abstract value of a block argument: all its fields. -/
def argSummary (a : Option (BlockArg P3.n)) :=
  a.map fun a => (a.root, a.parent, a.slot, a.proposer.val, a.atts)

-- A block with a parent that carries two attestations, the second a timeout with a finality pair.
#guard argSummary (absArg 3
  (arg [101, 1, 100, 7, 2, 2, 0, 1, 100, 0, 9, 9, 1, 1, 100, 3, 1, 100]))
    == some (101, some 100, 7, 2, [att 0 1 100, ⟨1, 1, 100, true, some (1, 100)⟩])
-- No parent: the quadword of the parent is not read.
#guard argSummary (absArg 3 (arg [101, 0, 55, 7, 2, 0])) == some (101, none, 7, 2, [])
-- `proposer ≥ n`, and `val ≥ n` in an attestation the block carries: no value.
#guard argSummary (absArg 3 (arg [101, 1, 100, 7, 3, 0])) == none
#guard argSummary (absArg 3 (arg [101, 1, 100, 7, 0, 1, 3, 1, 100, 0, 0, 0])) == none
-- `val ≥ n` in an item past the number of attestations is not read.
#guard argSummary (absArg 3 (arg [101, 1, 100, 7, 0, 0, 3, 1, 100, 0, 0, 0])) == some (101,
  some 100, 7, 0, [])
-- A number of attestations above the capacity: the items the argument has room for are read.
#guard (absArg 3 (arg [101, 1, 100, 7, 0, 9])).map (·.atts.length) == some blockAttCapacity

/-! ## The procedures of the calls of the AC and of the node handlers -/

/-- One call of the procedure `prog`, from its label `entry`, in the memory `m`, with the concrete
state at `0x10000`, the arguments `a` in `rsi`, `rdx`, `rcx`, `r8` and `r9`, and the arguments
`stack` above the return address: `rax` and `rdx` at the return address `0x2000`, and the memory
then. The stack starts at `0x2000000`; `m` has room below it. The call fails when `rsp` or a
callee-saved register is not what the calling convention says. -/
def procedureCall (prog : Program) (entry : String) (m : Mem 64) (a stack : List Nat) :
    Except String (Nat × Nat × Mem 64) := do
  let exe := Program.fakeLayout prog
  let := exe.labels
  let mem := (0x2000 :: stack).zipIdx.foldl
    (fun m (x, i) => Mem.storeInt m (0x2000000 + .ofNat 64 (8 * i)) 8 (x : Int)) m
  let r := fun (i : Nat) => UInt64.ofNat (a.getD i 0xbad)
  let data : MachineData :=
    { dmem := mem
      regs := { rdi := 0x10000, rsi := r 0, rdx := r 1, rcx := r 2, r8 := r 3, r9 := r 4,
                rsp := 0x2000000, rbx := 0xb, rbp := 0x5, r12 := 0xc, r13 := 0xd, r14 := 0xe,
                r15 := 0xf, rax := 0xa0a0, r10 := 0xa1a1, r11 := 0xb1b1 } }
  let s ← Executable.eval exe { data, pc := Kraken.Labels.label! entry } (fun st => st.pc = 0x2000)
  let g := s.data.regs
  if g.rsp.toNat = 0x2000008 ∧ g.rbx.toNat = 0xb ∧ g.rbp.toNat = 0x5 ∧ g.r12.toNat = 0xc ∧
      g.r13.toNat = 0xd ∧ g.r14.toNat = 0xe ∧ g.r15.toNat = 0xf then
    return (g.rax.toNat, g.rdx.toNat, s.data.dmem)
  else throw "a register the convention keeps was written"

/-- The `k` quadwords from the address `a` on in the memory `m`. -/
def quadwordsAt (m : Mem 64) (a k : Nat) : List Nat :=
  (List.range k).map fun i => ((m.loadInt (.ofNat 64 (a + 8 * i)) 8).getD 0).toNat

/-- The part of `𝒜` of the concrete state at `0x10000` in the memory `m` and the kind and the time
of each of its blocks: the slot `m`, the two pools, `saved`, the locks, `latest_confirmed`,
`voted_slot`, `restart_time` and the times, with zeros for what is not there. -/
def acOfMemory (m : Mem 64) : List (List Nat) :=
  let q := fun (i k : Nat) => quadwordsAt m (0x10000 + 8 * i) k
  let one := fun (i : Nat) => (q i 1).headD 0
  let pair := fun (i : Nat) => if one i = 0 then [0, 0] else [1, one (i + 1)]
  [q acAt 1, q (poolAt 0 + 1) (voteQwords * one (poolAt 0)),
    q (poolAt 1 + 1) (voteQwords * one (poolAt 1)),
    (List.range lockWindowLimit).flatMap fun i => pair (savedAt + 2 * i),
    q (locksAt + 1) (lockQwords * one locksAt), q latestConfirmedAt 1, pair votedSlotAt,
    pair restartTimeAt,
    (List.range (one attQwords)).flatMap fun i =>
      let k := metaAt i + metaStampAt
      if one k = 1 then [1, one (k + 1)] else [one k, 0]]

/-- The same of a value. -/
def acOfValue (v : AbsNodeValue 3) : List (List Nat) :=
  let pair := fun (x : Option Nat) => match x with
    | none => [0, 0]
    | some y => [1, y]
  let pool := fun (l : List (AC.Vote 3 × Time)) =>
    l.flatMap fun x => [x.1.val.val, x.1.head, x.2.toNat]
  [[v.m], pool v.poolBefore, pool v.pool, v.saved.flatMap pair,
    v.locks.flatMap fun l => [l.block, l.slot, if l.fast then 1 else 0, l.expiry],
    [v.latestConfirmed], pair v.votedSlot, pair v.restartTime,
    v.metadata.flatMap fun f => match (f.stamp : Option (Option Int)) with
      | none => [0, 0]
      | some none => [2, 0]
      | some (some x) => [1, x.toNat]]

/-- What the concrete state at `0x10000` in the memory `m` has outside the part of `𝒜` and the
times: the quadwords before the blocks; for each block, and for the place after the last one, its
first fifteen quadwords, which end before its sets of validators, and its metadata but for the time;
and the record. -/
def restOfMemory (m : Mem 64) : List (List Nat) :=
  let q := fun (i k : Nat) => quadwordsAt m (0x10000 + 8 * i) k
  q 0 (attQwords + 5) :: q recordAt (1 + recordQwords * recordCapacity) ::
    (List.range (min blockCapacity ((q attQwords 1).headD 0 + 1))).flatMap fun i =>
      [q (attQwords + 5 + blockQwords * i) 15, q (metaAt i) metaStampAt]

/-- What can be read of these parts in a value: the numbers of attestations and of blocks, the roots
of `F` and `J`, `hj` and `hmax`; the height, the `target` and the `lock` of each height of the
record; and for each block its root, its slot, and the numbers of attestations and of declared head
votes it carried. -/
def restOfValue (v : AbsNodeValue 3) : List (List Nat) :=
  [[v.sigma.atts.length, v.sigma.blocks.length, v.sigma.F, v.sigma.J, v.sigma.hj, v.sigma.hmax],
    v.record.flatMap fun r => [r.height, r.target.getD 0, r.lock.getD 0],
    v.sigma.blocks.map (·.1),
    v.metadata.flatMap fun f => [f.slot, f.atts.length, f.declared.length]]

@[inherit_doc restOfValue]
def restOfMemoryRead (m : Mem 64) : List (List Nat) :=
  let one := fun (i : Nat) => (quadwordsAt m (0x10000 + 8 * i) 1).headD 0
  let blocks := List.range (one attQwords)
  [one 0 :: (List.range 5).map fun i => one (attQwords + i),
    (List.range (one recordAt)).flatMap fun i =>
      [one (recordItemAt i), one (recordItemAt i + 2), one (recordItemAt i + 4)],
    blocks.map fun i => one (attQwords + 5 + blockQwords * i),
    blocks.flatMap fun i => [one (metaAt i), one (metaAt i + 1), one (metaAt i + metaDeclAt)]]

/-- The quadwords of a block as a block argument holds it, and of a payload with its votes, each
with whether it is also in the support, with zeros after them. -/
def blockQuadwords (a : BlockArg 3) : List Nat :=
  let l := [a.root, if a.parent.isSome then 1 else 0, a.parent.getD 0, a.slot, a.proposer.val,
    a.atts.length] ++ a.atts.flatMap fun x =>
      [x.val.val, x.h, x.T, (if x.timeout then 1 else 0) + (if x.fin.isSome then 2 else 0),
        (x.fin.map (·.1)).getD 0, (x.fin.map (·.2)).getD 0]
  l ++ List.replicate (argQwords - l.length) 0

@[inherit_doc blockQuadwords]
def payloadQuadwords (p : AC.Payload 3) : List Nat :=
  let l := p.1.length :: (declaredOf p).flatMap fun x =>
    [x.1.val.val, x.1.slot, x.1.head, if x.2 then 1 else 0]
  l ++ List.replicate (payloadQwords - l.length) 0

/-- What a call returns in `rax` and `rdx` for an optional root. -/
def pairOf (x : Option Nat) : Nat × Nat := (if x.isSome then 2 else 1, x.getD 0)

/-- A call of one of the seven procedures, for the validator 0 with the vote permission: the name of
the procedure, and its other arguments. -/
structure ProcedureCall where
  /-- The label of the procedure. -/
  entry : String
  /-- The arguments besides the concrete state, the validator, the permission and the output. -/
  args : List Nat

/-- The program, the registers and the stack of a call: the outputs are at `0x800000` (the payload
of `ac_proposal`) and `0x810000` (the block). -/
def ProcedureCall.setUp (c : ProcedureCall) : Program × List Nat × List Nat :=
  let a := fun (i : Nat) => c.args.getD i 0
  match c.entry with
  | "acOnTick" => (acOnTickProg 1 2 2 3 100 3 true, [a 0, a 1, 0, 1], [])
  | "acProposal" => (acProposalProg 1 2 3 3, [a 0, a 1, 0x800000], [])
  | "acToFG" => (acToFGProg 1 2 100 none, [a 0, a 1], [])
  | "acOnMessage" => (acOnMessageProg 1 2 2 3 3 true, [a 0, a 1, 0, 1, a 2], [a 3, a 4])
  | "nodeOnMessage" => (nodeOnMessageProg 1 2 2 3 3 true, [a 0, a 1, 0, 1, a 2], [a 3, a 4])
  | "acOnBlock" => (acOnBlockProg 1 2 2 3 3 true, [a 0, a 1, 0, 1, a 2], [])
  | _ => (mkBlockProg 1 2 3, [a 0, a 1, 0, a 2, a 3], [0x810000])

/-- What the executable specification of the procedure gives for a call on the value `v`: `rax` and
`rdx`, the output with the address it is at, and the value afterwards; none when it rejects. -/
def ProcedureCall.want (c : ProcedureCall) (v : AbsNodeValue 3) :
    Option ((Nat × Nat) × (Nat × List Nat) × AbsNodeValue 3) :=
  let a := fun (i : Nat) => c.args.getD i 0
  let vote := fun (r : AbsNodeValue 3 × Option (AC.Vote 3)) =>
    (pairOf (r.2.map (·.head)), ((0, []) : Nat × List Nat), r.1)
  let sp := spWith 3
  let x : AC.Vote 3 := ⟨Fin.ofNat 3 (a 2), a 3, a 4⟩
  match c.entry with
  | "acOnTick" => (acOnTickExecutable sp v 0 true (a 0) (a 1)).map vote
  | "acProposal" => (acProposalExecutable sp v (a 0) (a 1)).map fun r =>
      (pairOf (r.2.map (·.1)), (0x800000, (r.2.map fun y => payloadQuadwords y.2).getD []), r.1)
  | "acToFG" => (acToFGExecutable sp v (a 0) (a 1)).map fun r => (pairOf r.2, (0, []), r.1)
  | "acOnMessage" => (acOnMessageExecutable sp v 0 true (a 0) (a 1) x).map vote
  | "nodeOnMessage" => (nodeOnMessageExecutable sp v 0 true (a 0) (a 1) x).map vote
  | "acOnBlock" => (acOnBlockExecutable sp v 0 true (a 0) (a 1) (a 2)).map vote
  | _ => (mkBlockExecutable sp v 0 (a 0) (a 1) (a 2) (a 3)).map fun r =>
      ((1, 0), (0x810000, blockQuadwords r.2), r.1)

/-- The calls `l` in kraken's semantics, in order, from the concrete state `B`, each against the
executable specification of its procedure on the abstract value of `B` with the calls before: what
each returns in `rax` and `rdx`, and whether these, the output, the part of `𝒜`, the times of the
blocks and what `restOfValue` reads are right after every call (`rdx` after `mkBlock`, which returns
one quadword, is not looked at); after a rejected call also whether nothing `restOfMemory` reads has
changed. The evaluator copies the memory at every store, so the memory holds only what these
procedures should touch: of each block the first fifteen quadwords, and all the rest of the concrete
state; a call that went elsewhere would fail. -/
def proceduresRun (B : List UInt8) (l : List ProcedureCall) :
    Except String (List (Nat × Nat) × Bool) := do
  let below := 1600 -- the quadwords of stack below the return address
  let part := fun (m : Mem 64) (i k : Nat) =>
    Mem.storeBytes m (.ofNat 64 (0x10000 + 8 * i)) ((B.drop (8 * i)).take (8 * k))
  let blocks := (List.range blockCapacity).foldl
    (fun m i => part m (attQwords + 5 + blockQwords * i) 15) (part ∅ 0 (attQwords + 5))
  let mut m := Mem.storeBytes (part blocks (metaAt 0) (stateQwords - metaAt 0))
    (.ofNat 64 (0x2000000 - 8 * below)) (List.replicate (8 * below) (0 : UInt8))
  let mut v := absNodeValue 3 B
  let mut ok := true
  let mut rs := []
  for c in l do
    let outputs := fun (m : Mem 64) (a k : Nat) =>
      Mem.storeBytes m (.ofNat 64 a) (List.replicate (8 * k) (0 : UInt8))
    let m0 := outputs (outputs m 0x800000 payloadQwords) 0x810000 argQwords
    let (prog, regs, stack) := c.setUp
    let (x, d, m') ← procedureCall prog c.entry m0 regs stack
    match c.want v with
    | none =>
      ok := ok && x == 0 && acOfMemory m' == acOfMemory m && restOfMemory m' == restOfMemory m
    | some (r, (at_, out), w) =>
      v := w
      ok := ok && x == r.1 && (r.2 == d || c.entry == "mkBlock") &&
        quadwordsAt m' at_ out.length == out && acOfMemory m' == acOfValue w &&
        restOfMemoryRead m' == restOfValue w
    m := m'
    rs := rs ++ [(x, if c.entry = "mkBlock" then 0 else d)]
  return (rs, ok)

-- From the initial concrete state. The vote of the slot 0 when it is due; no source for the FG; the
-- vote of another validator, by the procedure and by the node handler; a proposal with these votes;
-- the block of a proposal on genesis; a block that is not there, and genesis, when the AC receives
-- them; and a rejected call of each procedure.
#guard (proceduresRun (initState 100).bytes
    [⟨"acOnTick", [1, 0]⟩, ⟨"acToFG", [2, 0]⟩, ⟨"acOnMessage", [2, 0, 1, 0, 100]⟩,
      ⟨"nodeOnMessage", [3, 0, 2, 0, 999]⟩, ⟨"acProposal", [4, 1]⟩, ⟨"mkBlock", [4, 1, 100, 101]⟩,
      ⟨"acOnBlock", [4, 1, 101]⟩, ⟨"acOnBlock", [5, 1, 100]⟩, ⟨"acOnTick", [8, 1]⟩,
      ⟨"acProposal", [3, 1]⟩, ⟨"acToFG", [3, 1]⟩, ⟨"acOnMessage", [3, 1, 1, 1, 100]⟩,
      ⟨"nodeOnMessage", [8, 1, 1, 1, 100]⟩, ⟨"acOnBlock", [3, 1, 100]⟩,
      ⟨"mkBlock", [4, 1, 999, 7]⟩]).toOption
  == some ([(2, 100), (1, 0), (1, 0), (1, 0), (2, 100), (1, 0), (1, 0), (2, 100), (0, 0), (0, 0),
    (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], true)
-- From a concrete state in the slot 3 with two forks, the votes of the slot 2 and two votes of the
-- slot 3 for the block 104. A block arrives, and then the third vote, which gives a lock: a source
-- for the FG. In the slot 4 the proposal, the vote, and the confirmation update.
#guard (proceduresRun (tryVoteState 3 threeFor104 [(1, 104, 12), (2, 104, 12)])
    [⟨"acOnBlock", [12, 3, 103]⟩, ⟨"acOnMessage", [12, 3, 0, 3, 104]⟩, ⟨"acToFG", [13, 3]⟩,
      ⟨"mkBlock", [13, 3, 104, 7]⟩, ⟨"acProposal", [16, 4]⟩, ⟨"nodeOnMessage", [16, 4, 1, 4, 104]⟩,
      ⟨"acOnTick", [17, 4]⟩, ⟨"acOnTick", [18, 4]⟩, ⟨"acToFG", [19, 4]⟩]).toOption
  == some ([(1, 0), (1, 0), (2, 102), (1, 0), (2, 104), (1, 0), (2, 104), (1, 0), (2, 104)], true)
