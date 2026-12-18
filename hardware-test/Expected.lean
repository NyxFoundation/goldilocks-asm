import GoldilocksAsm.Common.ConcreteState.Node
import GoldilocksAsm.OnBlock.Executable
import GoldilocksAsm.ToFrame.Executable
import GoldilocksAsm.AcRestart.Executable
import GoldilocksAsm.NodeRestart.Executable
import GoldilocksAsm.NodeOnMessage.Executable
import GoldilocksAsm.NodeOnTick.Executable
import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Duties

/-! # Computing the expected values (not part of the library)

    lake env lean --run hardware-test/Expected.lean init <input list>
    lake env lean --run hardware-test/Expected.lean expected <input list>
    lake env lean --run hardware-test/Expected.lean explain <input list>
    lake env lean --run hardware-test/Expected.lean read <input list> <concrete state dump>

The input list starts with the parameters, one per line: `n <number of validators>`,
`dt <timeout delay>`, `genesis <genesis root>`, `delta <Δ of the AC>`, `k <lock window>`,
`c <fast increment>`, `committee <committee size>`, `optimistic <1 or 0>` and
`deep <depth of deep sources, or off>`. Then one call per line:

    att <val> <h> <T> <flags> <f1> <f2>
    block <root> <parent present> <parent> <slot> <proposer> <count> <items…>
    frame
    nodeAtt <val> <h> <T> <flags> <f1> <f2>
    attest <v> <src>
    restart <t> <s>
    nodeRestart <t> <s>
    acTick <t> <s> <self> <mv>
    acProposal <t> <s>
    acToFG <t> <s>
    acMessage <t> <s> <self> <mv> <val> <slot> <head>
    acBlock <t> <s> <self> <mv> <root>
    mkBlock <t> <s> <self> <h> <d>
    nodeBlock <t> <s> <self> <mv> <the block argument> payload <count> <votes…>
    nodeMessage <t> <s> <self> <mv> <val> <slot> <head>
    nodeTick <t> <s> <self> <proposer> <mv> <fd> <d>

An `att` line is the six quadwords of a call of the attestation procedure, and a `nodeAtt` line
those of a call of the procedure of the node handler of an attestation. A `block` line is the
quadwords of a block argument from its first one on (at least six, at most `argQwords`); the
quadwords it does not give are zero. A `frame` line is a call of the procedure of the FG frame,
which has no argument but the concrete state. An `attest` line is a call of the procedure of the
attestation duty of the FG, for the validator `v` and the source with the root `src`. A `restart`
line is a call of the procedure of the restart of the AC, at the time `t` of the slot `s`, and a
`nodeRestart` line a call of the procedure of the node handler of a restart, at the time `t` of the
slot `s`. The other lines are calls at the time `t` of the slot `s` for the validator `self` with the
vote permission `mv` (0 for none): `acTick`, `acProposal`, `acToFG`, `acMessage` and `acBlock` of the
procedures of `ac_on_tick`, `ac_proposal`, `ac_to_fg`, `ac_on_message` (with the `val`, the `slot` and
the `head` of the vote) and `ac_on_block` (with the root of the block); `mkBlock` of that of the block
of a proposal, with the root `h` of the parent and the digest `d`; `nodeBlock`, `nodeMessage` and
`nodeTick` of those of the node handlers of a block (with a block argument and an AC payload
argument: the number of declared head votes, and for each its `val`, its `slot`, its `head` and the
support flag), of an AC message, and of a tick (with the proposer of the slot, whether the FG update
is due, and the digest).

`init` writes the quadwords of the initial concrete state (`initState`) that are not zero, one per
line as `q <index> <value>`, and then `end <number of quadwords of a concrete state>`. The caller on
hardware starts from the concrete state these lines describe.

`expected` evaluates the calls in order on the abstract value of the initial concrete state with all
its parts (`absNodeValue`). For each call it writes `call <the quadwords> -> <r>`, where `r` is 1
(accepted) or 0 (rejected), and at the end the lines of the part of `Σ` of the value (`showValue`)
and of the parts after it (`showRest`).

* An attestation call is rejected exactly when the quadwords have no abstract value (`val ≥ n`), or
  the value already has `attCapacity` attestations and this one is not among them. When accepted,
  the attestations become those of `Store.onAttestation` applied to a store with the attestations of
  the value.
* A block call is rejected when the argument says it carries more than `blockAttCapacity`
  attestations (the abstract value of an argument does not show this; the specification of the
  procedure states it on the argument), and otherwise exactly when `onBlockExecutable` returns none
  on the abstract value of the argument (`absArg`). When accepted, the value becomes the one
  `onBlockExecutable` returns, and the metadata of the new block that of the initial concrete state
  there, as this procedure does not write it.
* A call of the node handler of an attestation is rejected exactly when an attestation call with
  the same quadwords is. When accepted, the attestations become those of the FG store of
  `Node.onAttestation` applied to a node state whose FG store has the attestations of the value
  (`nodeState`).
* A frame call returns 1 and leaves the value as it is. After the 1 its line has the frame
  `toFrameExecutable` returns for the value (`showFrame`): `tree` and each block of the tree as
  `<root>/<parent>` (`<root>/none` without a parent), `F` and its root, and `heads` and the roots of
  the viable heads.

* An `attest` call is evaluated with `Store.attest`, on a store whose chain states are those of
  the blocks of the value (`storeOf`) and on the record. It is rejected (0) when `v` is not below
  `n`, when the value has no block with the root `src` or none with the root `Th` of the chain
  state of that block, and when `Store.attest` returns an attestation and a record that has more
  than `recordCapacity` heights or more than `timeoutCapacity` roots of timeouts at the height of
  the attestation. It returns 1 when `Store.attest` returns none. Otherwise it returns 2, the line
  has after the 2 the six quadwords of the attestation in the form in which items are stored
  (`stored`), and the record becomes the one `Store.attest` returns.

* A `restart` call is evaluated with `acRestartExecutable`. It returns 0 when that returns none, and
  else 1, and the value becomes the one it returns. After the 1 its line has `m` and its value, and
  `stamps` and the time each block was received in the value returned, the oldest block first
  (`-inf`, the time, or `+inf`).
* A `nodeRestart` call is evaluated in the same way with `nodeRestartExecutable`, the executable
  specification of the node handler of a restart, and its line has the same form.
* The other nine calls are evaluated with the executable specification of their row
  (`acOnTickExecutable`, `acProposalExecutable`, `acToFGExecutable`, `acOnMessageExecutable`,
  `acOnBlockExecutable`, `mkBlockExecutable`, `nodeOnBlockExecutable`, `nodeOnMessageExecutable`,
  `nodeOnTickExecutable`). Such a call returns 0 when that returns none, and when a validator of the
  call is not below `n` (a `nodeBlock` call also when its block says it carries more than
  `blockAttCapacity` attestations, or its payload that it has more than `declCapacity` votes: their
  abstract values do not show this). Else the value becomes the one it returns. The call returns 2
  when it gives a vote, a parent or a block for the FG, and 1 otherwise; `mkBlock` and `nodeTick`
  return 1. Its line then has what it gives: the head of the vote, the root of the parent and
  `payload` with the payload, the root of the block, `block` with the block as a block argument holds
  it, or `output` with the quadwords of the tick output (`tickOutput`); and `ac` with the part of `𝒜`
  of the value (`showAC`) and `stamps` as above.

`explain` writes the same calls with the reason of each rejection, for a frame call with the case
of each block, for an accepted call of the node handler of an attestation with the case of
`Store.onAttestation` it is, for an accepted restart with the roots of the blocks, in the order of
the times, and for a call of the AC or of a node handler with the case of each of its steps
(`timedCase`) (for the reader of the input list; nothing is compared with it).

`read` reads a concrete state as the hardware left it (the lines `q <index> <value>` of its
quadwords that are not zero) and writes the lines of its abstract value with all its parts
(`absNodeValue`; its part of `Σ` is `absValue`, the definition the theorems use).

These outputs are the only source of the expected values compared with the results on real
hardware; no expected value is written by hand. -/

open GoldilocksAsm Consensus Consensus.Goldilocks

/-- Parameters of the AC with `n` validators, the timeout delay `δt`, the genesis root `g`, the
parameter `Δ` (the slot `s` starts at the time `4Δ·s`), the lock window `k`, the fast increment `c`,
the committee size, the switch of the optimistic confirmation and the depth of deep sources. -/
def acParams (n : Nat) (hn : 1 ≤ n) (δt g Δ : Nat) (hΔ : 1 ≤ Δ) (k : Nat) (hk : 2 ≤ k) (c : Nat)
    (hc : 2 ≤ c) (committee : Nat) (on : Bool) (deep : Option Nat) : AC.ACParams where
  toParams :=
    { n := n
      hn := hn
      Δ := (Δ : Int)
      hΔ := Int.ofNat_lt.mpr hΔ
      slotTime := fun s => 4 * (Δ : Int) * (s : Int)
      slotTime_zero := Int.mul_zero _
      slotTime_strictMono := fun a b h => by
        have h1 : (a : Int) < (b : Int) := Int.ofNat_lt.mpr h
        have h2 : (0 : Int) < 4 * (Δ : Int) := by
          have : (0 : Int) < (Δ : Int) := Int.ofNat_lt.mpr hΔ
          omega
        exact Int.mul_lt_mul_of_pos_left h1 h2
      slotTime_public := fun s => ⟨4 * (s : Int), by
        rw [Int.mul_comm 4 (Δ : Int), Int.mul_assoc]⟩
      genesisRoot := g
      δt := δt }
  slotTime_eq := fun _ => rfl
  k := k
  two_le_k := hk
  c := c
  two_le_c := hc
  committeeSize := committee
  optimistic := on
  deepDepth := deep

/-- An AC that does nothing: `Node.onAttestation` does not read the AC state. It is there only so that a node state can be written down and the handler evaluated. -/
def noAC (P : Params) : NodeAC P where
  State := Unit
  Msg := Unit
  Payload := Unit
  validPayload _ := True
  validMsg _ := True
  holdsMsg _ _ := True
  genesisPayload := ()
  initial := ()
  onMessage _ s _ _ _ := (s, [])
  onBlock _ s _ _ _ := (s, [])
  onTick _ s _ _ := (s, [])
  proposal s _ _ := (s, none)
  toFG s _ _ := (s, none)
  confirmed _ _ _ := P.genesisBlock ()
  head _ _ _ := P.genesisBlock ()
  restart _ s _ _ := (s, [])

/-- A node state whose FG store has the attestations `atts`: the initial node state with them. -/
def nodeState (P : Params) (atts : List (FG.Att P.n)) : NodeState (noAC P) :=
  { Node.init (noAC P) with fg := { Store.init () with atts := atts } }

/-! ## Writing an abstract value -/

def showAtt {n : Nat} (a : FG.Att n) : String :=
  s!"att val={a.val.val} h={a.h} T={a.T} timeout={a.timeout} fin=" ++
    match a.fin with
    | none => "none"
    | some (x, y) => s!"({x}, {y})"

/-- The validators of a set, in increasing order. -/
def members {n : Nat} (s : Finset (Fin n)) : List Nat :=
  ((List.finRange n).filter fun v => decide (v ∈ s)).map (·.val)

/-- A chain state: every field; the set `fin` at the heights of the pending pairs (a concrete state
keeps it at these heights only). -/
def showChain {n : Nat} (σ : FG.ChainState n) : String :=
  s!"L={σ.L} s={σ.s} h={σ.h} Th={σ.Th} ThSlot={σ.ThSlot} J={σ.J} hj={σ.hj} F={σ.F} hF={σ.hF} " ++
  s!"pending={σ.pending} target={members σ.target} prog={members σ.prog} " ++
  s!"fin={σ.pending.map fun p => (p.1, members (σ.fin p.1))}"

/-- The lines of an abstract value: its attestations, its blocks, and `F`, `J`, `hj`, `hmax`. -/
def showValue {n : Nat} (v : AbsValue n) : List String :=
  v.atts.map showAtt ++
  v.blocks.map (fun e => s!"block root={e.1} parent={e.2.1} {showChain e.2.2}") ++
  [s!"store F={v.F} J={v.J} hj={v.hj} hmax={v.hmax}"]

/-- A time on the extended time line. -/
def showStamp (t : AC.ETime) : String :=
  match (t : Option (Option Int)) with
  | none => "-inf"
  | some none => "+inf"
  | some (some x) => toString x

def showVote {n : Nat} (e : AC.Vote n × Time) : String :=
  s!"(val={e.1.val.val} slot={e.1.slot} head={e.1.head} at={e.2})"

/-- The record the heights `l` of a concrete state stand for: at a height the concrete state has,
its `target`, its `lock` and the roots of its timeouts; at the others nothing. -/
def recordOf (l : List RecordItem) : FG.Record where
  target j := (l.find? fun r => r.height = j).bind (·.target)
  timeout j := ((l.find? fun r => r.height = j).map fun r => r.timeouts.toFinset).getD ∅
  lock j := (l.find? fun r => r.height = j).bind (·.lock)

/-- What a record has at those of the heights `hs` at which it has something, in increasing order of
the heights: the height, the `target`, the `lock`, and those of the roots `rs` that are among the
timeouts, in increasing order. The roots of the timeouts of a record are roots of blocks, so `rs`
are the roots of the blocks, or the roots a concrete state has as timeouts. -/
def recordEntries (Λ : FG.Record) (hs rs : List Nat) :
    List (Nat × Option Nat × Option Nat × List Nat) :=
  (hs.eraseDups.mergeSort (· ≤ ·)).filterMap fun j =>
    let t := (rs.eraseDups.mergeSort (· ≤ ·)).filter fun r => decide (r ∈ Λ.timeout j)
    if Λ.target j = none ∧ Λ.lock j = none ∧ t = [] then none
    else some (j, Λ.target j, Λ.lock j, t)

/-- The lines of the parts of a concrete state after the part of `Σ`: the metadata of each block,
the record, and the part of `𝒜`. The record is given by the number of its heights and by what it has
at each (`recordEntries`). -/
def showRest {n : Nat} (d : AbsNodeValue n) (heights : Nat)
    (record : List (Nat × Option Nat × Option Nat × List Nat)) : List String :=
  d.metadata.map (fun b =>
    s!"metadata slot={b.slot} atts={b.atts.map showAtt} " ++
    s!"declared={b.declared.map fun e => (showVote (e.1, 0), e.2)} stamp={showStamp b.stamp}") ++
  [s!"record heights={heights} {record}",
   s!"ac m={d.m} poolBefore={d.poolBefore.map showVote} pool={d.pool.map showVote} " ++
   s!"saved={d.saved} locks={d.locks.map fun l => (l.block, l.slot, l.fast, l.expiry)} " ++
   s!"latestConfirmed={d.latestConfirmed} votedSlot={d.votedSlot} restartTime={d.restartTime}"]

/-- ` stamps` and the times the blocks of a value were received, the oldest block first. -/
def showStamps {n : Nat} (d : AbsNodeValue n) : String :=
  "".intercalate (" stamps" :: d.metadata.map fun f => " " ++ showStamp f.stamp)

/-- ` ac` and the part of `𝒜` of a value, as the line of a call has it: `m`; the two pools and the
locks, each as their number and their quadwords; `saved`, `latest_confirmed`, `voted_slot` and
`restart_time`, with `none` where there is none. -/
def showAC {n : Nat} (d : AbsNodeValue n) : String :=
  let opt (x : Option Nat) : String := match x with
    | none => "none"
    | some y => toString y
  let pool (l : List (AC.Vote n × Time)) : List String :=
    ["pool", toString l.length] ++ l.flatMap fun e =>
      [toString e.1.val.val, toString e.1.head, toString e.2]
  " " ++ " ".intercalate (["ac", toString d.m] ++ pool d.poolBefore ++ pool d.pool ++ ["saved"] ++
    d.saved.map opt ++ ["locks", toString d.locks.length] ++
    d.locks.flatMap (fun l => [toString l.block, toString l.slot, if l.fast then "1" else "0",
      toString l.expiry]) ++
    ["latest", toString d.latestConfirmed, "voted", opt d.votedSlot, "restart", opt d.restartTime])

/-- A frame, as the line of a frame call has it. -/
def showFrame (w : FrameValue) : String :=
  let block (e : Nat × Option Nat) := s!"{e.1}/" ++ match e.2 with
    | none => "none"
    | some p => toString p
  " ".intercalate (["tree"] ++ w.tree.map block ++ [s!"F {w.F}", "heads"] ++
    w.viableHeads.map toString)

/-- The case of each block of a value in its frame, the oldest first: not a block of the tree, or
the way it is viable or not (the cases of `viable`). -/
def frameCases {n : Nat} (v : AbsValue n) : String :=
  "; ".intercalate <| v.blocks.map fun e =>
    let h := e.2.2.h
    s!"{e.1}: " ++
      if anc v.tree v.F e.1 = false then "not in the tree"
      else if v.hmax ≤ h then "viable, h ≥ hmax"
      else if h + 1 ≠ v.hmax then "not viable, h + 1 < hmax"
      else if v.hj + 1 < v.hmax then "viable, h + 1 = hmax and hj + 1 < hmax"
      else if anc v.tree v.J e.1 = true then "viable, h + 1 = hmax and J is an ancestor"
      else "not viable, h + 1 = hmax, hj + 1 ≥ hmax and J is not an ancestor"

/-! ## Reading the input list -/

/-- The non-empty, non-comment lines of a text, each split at spaces. -/
def lines (text : String) : List (List String) :=
  (text.splitOn "\n").filterMap fun raw =>
    match (raw.splitOn " ").filter (· ≠ "") with
    | [] => none
    | w :: ws => if w.startsWith "#" then none else some (w :: ws)

/-- Decimal numbers that fit in 64 bits. -/
def numbers? (ws : List String) : Option (List Nat) :=
  ws.mapM fun w => w.toNat?.bind fun v => if v < 2 ^ 64 then some v else none

def toItem : List Nat → Option Item
  | [a, b, c, d, e, f] => some ⟨.ofNat 64 a, .ofNat 64 b, .ofNat 64 c, .ofNat 64 d,
    .ofNat 64 e, .ofNat 64 f⟩
  | _ => none

/-- A call: the six quadwords of an attestation call, the quadwords of a block argument, a frame
call, the six quadwords of a call of the node handler of an attestation, the validator and the
root of the source of a call of the attestation duty, the time and the slot of a restart of the
AC, the time and the slot of a call of the node handler of a restart, the quadwords of one of the
calls of the AC and of the node handlers named by the first word of its line, or the quadwords of a
call of the node handler of a block with those of its two arguments. -/
inductive Call where
  | att (vs : List Nat) (w : Item)
  | block (vs : List Nat)
  | frame
  | nodeAtt (vs : List Nat) (w : Item)
  | attest (v src : Nat)
  | restart (t s : Nat)
  | nodeRestart (t s : Nat)
  | timed (name : String) (vs : List Nat)
  | nodeBlock (vs block payload : List Nat)

/-- The calls of the AC and of the node handlers that have no argument in memory, with the number of
quadwords of each. -/
def timedCalls : List (String × Nat) :=
  [("acTick", 4), ("acProposal", 2), ("acToFG", 2), ("acMessage", 7), ("acBlock", 5), ("mkBlock", 5),
    ("nodeMessage", 7), ("nodeTick", 7)]

def toCall : List String → Option Call
  | "att" :: ws => (numbers? ws).bind fun vs => (toItem vs).map (Call.att vs)
  | "block" :: ws => (numbers? ws).bind fun vs =>
      if 6 ≤ vs.length ∧ vs.length ≤ argQwords then
        some (.block (vs ++ List.replicate (argQwords - vs.length) 0))
      else none
  | ["frame"] => some .frame
  | "nodeAtt" :: ws => (numbers? ws).bind fun vs => (toItem vs).map (Call.nodeAtt vs)
  | ["attest", v, src] => (numbers? [v, src]).bind fun
      | [v, src] => some (.attest v src)
      | _ => none
  | ["restart", t, s] => (numbers? [t, s]).bind fun
      | [t, s] => some (.restart t s)
      | _ => none
  | ["nodeRestart", t, s] => (numbers? [t, s]).bind fun
      | [t, s] => some (.nodeRestart t s)
      | _ => none
  | "nodeBlock" :: ws =>
    match numbers? (ws.takeWhile (· ≠ "payload")), numbers? ((ws.dropWhile (· ≠ "payload")).drop 1) with
    | some vs, some ps =>
      let b := vs.drop 4
      if 6 ≤ b.length ∧ b.length ≤ argQwords ∧ 1 ≤ ps.length ∧ ps.length ≤ payloadQwords then
        some (.nodeBlock (vs.take 4) (b ++ List.replicate (argQwords - b.length) 0)
          (ps ++ List.replicate (payloadQwords - ps.length) 0))
      else none
    | _, _ => none
  | name :: ws => (numbers? ws).bind fun vs =>
      if timedCalls.lookup name = some vs.length then some (.timed name vs) else none
  | [] => none

/-- The contents of the block argument with the quadwords `vs`. -/
def argOf (vs : List Nat) : List UInt8 :=
  writes (List.replicate argBytes 0) ((List.range vs.length).zip (vs.map (BitVec.ofNat 64)))

def showNumbers (vs : List Nat) : String := " ".intercalate (vs.map toString)

/-- The parameters of an input list. -/
structure Inputs where
  n : Nat
  δt : Nat
  g : Nat
  Δ : Nat
  k : Nat
  c : Nat
  committee : Nat
  optimistic : Bool
  deep : Option Nat
  calls : List Call

/-- The input list: the parameters and the calls. -/
def readInputs (path : String) : IO (Option Inputs) := do
  match lines (← IO.FS.readFile path) with
  | ["n", ns] :: ["dt", ds] :: ["genesis", gs] :: ["delta", Δs] :: ["k", ks] :: ["c", cs] ::
      ["committee", ms] :: ["optimistic", os] :: ["deep", D] :: rest =>
    match numbers? [ns, ds, gs, Δs, ks, cs, ms, os],
        (if D = "off" then some none else (numbers? [D]).map List.head?), rest.mapM toCall with
    | some [n, δt, g, Δ, k, c, committee, on], some deep, some calls =>
      return some ⟨n, δt, g, Δ, k, c, committee, on ≠ 0, deep, calls⟩
    | _, _, _ =>
      for ws in rest do
        if (toCall ws).isNone then IO.eprintln s!"Expected: unreadable line: {" ".intercalate ws}"
      IO.eprintln "Expected: unreadable input list"
      return none
  | _ =>
    IO.eprintln ("Expected: the input list must start with the lines `n`, `dt`, `genesis`, " ++
      "`delta`, `k`, `c`, `committee`, `optimistic` (1 or 0) and `deep` (a number or off)")
    return none

/-! ## Evaluating the calls -/

/-- One call on the value `v`: the line of the call without its result, the value afterwards when
the call is accepted, and the reason when it is rejected (for an accepted call of the node handler
of an attestation, the case of `Store.onAttestation` it is). The other calls are not evaluated
here. -/
def step (P : Params) (v : AbsValue P.n) : Call → String × Option (AbsValue P.n) × String
  | .frame => ("call frame", some v, "")
  | .attest val src => (s!"call attest {val} {src}", some v, "")
  | .restart t s => (s!"call restart {t} {s}", some v, "")
  | .nodeRestart t s => (s!"call nodeRestart {t} {s}", some v, "")
  | .timed name vs => (s!"call {name} {showNumbers vs}", some v, "")
  | .nodeBlock vs b p =>
    (s!"call nodeBlock {showNumbers (vs ++ b)} payload {showNumbers p}", some v, "")
  | .att vs w =>
    let line := s!"call att {showNumbers vs}"
    match absItem? P.n w with
    | none => (line, none, "val ≥ n")
    | some a =>
      if v.atts.length = attCapacity ∧ a ∉ v.atts then
        (line, none, "the concrete state is full and does not have this attestation")
      else
        let st : Store P Unit := { Store.init () with atts := v.atts }
        (line, some { v with atts := (Store.onAttestation st a).atts }, "")
  | .nodeAtt vs w =>
    let line := s!"call nodeAtt {showNumbers vs}"
    match absItem? P.n w with
    | none => (line, none, "val ≥ n")
    | some a =>
      if v.atts.length = attCapacity ∧ a ∉ v.atts then
        (line, none, "the concrete state is full and does not have this attestation")
      else
        (line, some { v with atts := (Node.onAttestation (nodeState P v.atts) a).1.fg.atts },
          if a ∈ v.atts then "the FG store has this attestation" else "a new attestation")
  | .block vs =>
    let line := s!"call block {showNumbers vs}"
    let A := argOf vs
    if blockAttCapacity < argCount A then
      (line, none, "the block says it carries more attestations than blockAttCapacity")
    else
      let a? := absArg P.n A
      match onBlockExecutable P v a? with
      | some v' => (line, some v', "")
      | none =>
        let why :=
          match a? with
          | none =>
            "the argument does not have an abstract value (proposer ≥ n, or a carried val ≥ n)"
          | some a =>
            match a.parent with
            | none => "no parent"
            | some pr =>
              if blockCapacity ≤ v.blocks.length then "the concrete state is full of blocks"
              else if attCapacity < (addList a.atts v.atts).length then
                "the attestations of the concrete state and the block are more than attCapacity"
              else if a.root ∈ v.tree.map Prod.fst then
                "the concrete state has a block with this root"
              else
                match v.blocks.find? fun e => decide (e.1 = pr) with
                | none => "the concrete state has no block with the root of the parent"
                | some _ =>
                  if anc v.tree v.F pr = true then "the state transition fails"
                  else "the parent does not extend F"
        (line, none, why)

/-- A store whose chain states are those of the blocks of the value `v`: `σ` at the root of a
block of `v` is its chain state. `Store.attest` reads nothing else of a store. -/
def storeOf (P : Params) (v : AbsValue P.n) : Store P Unit :=
  { Store.init () with
    σ := fun r => ((v.blocks.find? fun e => decide (e.1 = r)).map (·.2.2)).getD
      (FG.ChainState.init P.fg) }

/-- The six quadwords of an attestation in the form in which items are stored: bit 0 of the flags is
the timeout, bit 1 says there is a finality pair, and an absent pair is two zeros. -/
def stored {n : Nat} (a : FG.Att n) : List Nat :=
  [a.val.val, a.h, a.T, (if a.timeout then 1 else 0) + (if a.fin.isSome then 2 else 0),
    (a.fin.map (·.1)).getD 0, (a.fin.map (·.2)).getD 0]

/-- One call of the attestation duty for the validator `val` and the source with the root `src`,
on the value `v`, the record `Λ` and the heights `hs` at which the record may have something:
what the line of the call has after the arrow, the record and the heights afterwards when the
call returns 2, and the case it is. -/
def attestStep (P : Params) (v : AbsValue P.n) (Λ : FG.Record) (hs : List Nat) (val src : Nat) :
    String × Option (FG.Record × List Nat) × String :=
  if hv : val < P.n then
    match v.blocks.find? fun e => decide (e.1 = src) with
    | none => ("0", none, "the concrete state has no block with the root of the source")
    | some e =>
      match v.blocks.find? fun e' => decide (e'.1 = e.2.2.Th) with
      | none => ("0", none, "the concrete state has no block with the root Th of the source")
      | some entry =>
        let σe := entry.2.2
        match Store.attest (storeOf P v) Λ ⟨val, hv⟩ { P.genesisBlock () with root := src } with
        | none =>
          ("1", none,
            if Λ.lock σe.h ≠ none ∧ Λ.lock σe.h ≠ some σe.Th then
              "no attestation: the record has another lock at the height"
            else if Λ.target σe.h = some σe.Th then
              "no attestation: the record has this target at the height"
            else "no attestation: the record has this root among the timeouts of the height")
        | some (a, Λ') =>
          let hs' := a.h :: (a.fin.map (·.1)).toList ++ hs
          if recordCapacity < (recordEntries Λ' hs' (v.blocks.map (·.1))).length then
            ("0", none, "the record would have more heights than recordCapacity")
          else if timeoutCapacity < (Λ'.timeout a.h).card then
            ("0", none, "the height would have more roots of timeouts than timeoutCapacity")
          else
            (s!"2 {showNumbers (stored a)}", some (Λ', hs'),
              (if a.timeout then "a timeout, " else "a target vote, ") ++
              if σe.previousHeightJustified then
                if a.fin.isSome then "the previous height is justified and permitted"
                else "the previous height is justified and not permitted"
              else if σe.pending = [] then "no pending pair"
              else if a.fin.isSome then "the pending pair is permitted"
              else "the pending pair is not permitted")
  else ("0", none, "v ≥ n")

/-- Why `acRestartExecutable`, and so `nodeRestartExecutable`, rejects the time `t` and the slot `s`
at the current slot `m`. -/
def restartWhy (sp : AC.ACParams) (m t s : Nat) : String :=
  ", ".intercalate <|
    (if 4 * sp.Δ * (s : Int) ≤ (t : Int) ∧ (t : Int) < 4 * sp.Δ * ((s : Int) + 1) then []
      else ["t is not a time of the slot s"]) ++
    (if m ≤ s then [] else ["s is before m"]) ++
    (if t < timeLimit then [] else ["t reaches the upper bound on times"]) ++
    (if 4 * sp.Δ * ((s : Int) + (sp.k : Int) + 2) < (timeLimit : Int) then []
      else ["4Δ·(s + k + 2) reaches the upper bound on times"])

/-! ### The calls of the AC and of the node handlers -/

/-- The quadwords of a block argument that holds the block `a`, with zeros after its attestations. -/
def blockNumbers {n : Nat} (a : BlockArg n) : List Nat :=
  let l := [a.root, if a.parent.isSome then 1 else 0, a.parent.getD 0, a.slot, a.proposer.val,
    a.atts.length] ++ a.atts.flatMap stored
  l ++ List.replicate (argQwords - l.length) 0

/-- The quadwords of the votes of a payload: their number, and for each its `val`, `slot`, `head` and
whether it is also in the support. -/
def payloadNumbers {n : Nat} (p : AC.Payload n) : List Nat :=
  p.1.length :: (declaredOf p).flatMap fun x =>
    [x.1.val.val, x.1.slot, x.1.head, if x.2 then 1 else 0]

/-- The quadwords of the tick output for what `nodeOnTickExecutable` returns at the time `t` of the
slot `s`. At the start of a slot `ac_on_tick` emits no vote, and a block is proposed at no other time,
so one list of votes says of which of the two its vote is. -/
def tickOutput (sp : AC.ACParams) (t s : Nat) (votes : List (AC.Vote sp.n))
    (b : Option (BlockArg sp.n × AC.Payload sp.n)) (src : Option Nat) (a : Option (FG.Att sp.n)) :
    List Nat :=
  let opt (x : Option Nat) : List Nat := [if x.isSome then 1 else 0, x.getD 0]
  let head := votes.head?.map (·.head)
  let start : Bool := (t : Int) = 4 * sp.Δ * (s : Int)
  let pad (k : Nat) (l : List Nat) := l ++ List.replicate (k - l.length) 0
  opt (if start then none else head) ++ opt (if start then head else none) ++
    (match b with
      | some (b, p) => 1 :: blockNumbers b ++ pad payloadQwords (payloadNumbers p)
      | none => List.replicate (1 + argQwords + payloadQwords) 0) ++
    opt src ++ (match a with
      | some a => 1 :: stored a
      | none => List.replicate (1 + itemQwords) 0)

/-- The declared head votes the quadwords of an AC payload argument stand for; none when a `val` is
not below `n` or the number is more than `declCapacity`. -/
def payloadOf (n : Nat) (ps : List Nat) : Option (List (AC.Vote n × Bool)) :=
  if declCapacity < ps.head! then none else
    (List.range ps.head!).mapM fun i =>
      let at_ (j : Nat) := ps[1 + declQwords * i + j]!
      if h : at_ 0 < n then some (⟨⟨at_ 0, h⟩, at_ 1, at_ 2⟩, at_ 3 ≠ 0) else none

/-- The votes of a call are at most one: what its line has for it. -/
def showVoteOf {n : Nat} (x : Option (AC.Vote n)) : String :=
  match x with
  | some x => s!"2 {x.head}"
  | none => "1"

/-- One of the calls of the AC and of the node handlers on the value `v`: what its line has after the
arrow before the part of `𝒜`, and the value afterwards; none when the call is rejected. -/
def timedStep (sp : AC.ACParams) (v : AbsNodeValue sp.n) : Call → Option (String × AbsNodeValue sp.n)
  | .timed "acTick" [t, s, self, mv] =>
    if h : self < sp.n then
      (acOnTickExecutable sp v ⟨self, h⟩ (mv ≠ 0) t s).map fun r => (showVoteOf r.2, r.1)
    else none
  | .timed "acProposal" [t, s] =>
    (acProposalExecutable sp v t s).map fun r => match r.2 with
      | some (h, p) => (s!"2 {h} payload {showNumbers (payloadNumbers p)}", r.1)
      | none => ("1", r.1)
  | .timed "acToFG" [t, s] =>
    (acToFGExecutable sp v t s).map fun r => match r.2 with
      | some h => (s!"2 {h}", r.1)
      | none => ("1", r.1)
  | .timed "acMessage" [t, s, self, mv, val, slot, head] =>
    if h : self < sp.n ∧ val < sp.n then
      (acOnMessageExecutable sp v ⟨self, h.1⟩ (mv ≠ 0) t s ⟨⟨val, h.2⟩, slot, head⟩).map fun r =>
        (showVoteOf r.2, r.1)
    else none
  | .timed "nodeMessage" [t, s, self, mv, val, slot, head] =>
    if h : self < sp.n ∧ val < sp.n then
      (nodeOnMessageExecutable sp v ⟨self, h.1⟩ (mv ≠ 0) t s ⟨⟨val, h.2⟩, slot, head⟩).map fun r =>
        (showVoteOf r.2, r.1)
    else none
  | .timed "acBlock" [t, s, self, mv, root] =>
    if h : self < sp.n then
      (acOnBlockExecutable sp v ⟨self, h⟩ (mv ≠ 0) t s root).map fun r => (showVoteOf r.2, r.1)
    else none
  | .timed "mkBlock" [t, s, self, h, d] =>
    if hs : self < sp.n then
      (mkBlockExecutable sp v ⟨self, hs⟩ t s h d).map fun r =>
        (s!"1 block {showNumbers (blockNumbers r.2)}", r.1)
    else none
  | .timed "nodeTick" [t, s, self, pr, mv, fd, d] =>
    if h : self < sp.n ∧ pr < sp.n then
      (nodeOnTickExecutable sp v ⟨self, h.1⟩ ⟨pr, h.2⟩ (mv ≠ 0) (fd ≠ 0) t s d).map
        fun (v', votes, b, src, a) =>
          (s!"1 output {showNumbers (tickOutput sp t s votes b src a)}", v')
    else none
  | .nodeBlock [t, s, self, mv] b p =>
    let A := argOf b
    if h : self < sp.n ∧ argCount A ≤ blockAttCapacity then
      (nodeOnBlockExecutable sp v ⟨self, h.1⟩ (mv ≠ 0) t s (absArg sp.n A) (payloadOf sp.n p)).map
        fun r => (showVoteOf r.2, r.1)
    else none
  | _ => none

/-! ### The cases of these calls (for the reader of an input list) -/

/-- Why a call that returned no value was rejected: the checks on the time, or the capacities, given
the value the call would leave. -/
def rejectedFor {n : Nat} (sp : AC.ACParams) (m t s : Nat) (w : AbsNodeValue n) : String :=
  let time := restartWhy sp m t s
  if time ≠ "" then time else ", ".intercalate <|
    (if lockCapacity < w.locks.dedup.length then ["more locks than lockCapacity"] else []) ++
    (if voteCapacity < w.pool.length then ["more votes of the slot s than voteCapacity"] else []) ++
    (if voteCapacity < w.poolBefore.length then ["more votes of the slot s - 1 than voteCapacity"]
      else [])

/-- The case of an optimistic confirmation. -/
def optimisticCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (t s : Nat) : String :=
  if joinedValue sp v s = false then "optimistic: not joined"
  else if s = 0 then "optimistic: the slot 0"
  else if 4 * sp.Δ * (s : Int) + 2 * sp.Δ ≤ (t : Int) then "optimistic: too late"
  else if sp.optimistic = false then "optimistic: off"
  else match optimisticSelectValue sp v t s with
    | some b =>
      let w := optimisticValue sp v t s
      "optimistic: a lock" ++ (if w.latestConfirmed = v.latestConfirmed then "" else
        ", latest_confirmed moves") ++
      (if (liveLocksValue v.sigma v.locks s).any fun l => l.fast && decide (l.slot < s) then
        ", after an earlier fast lock" else "") ++
      (if b = v.sigma.F then ", on F" else "") ++
      (if (v.sigma.tree.map Prod.fst).any fun r => inFrame v.sigma r &&
          decide (3 * sp.committeeSize ≤ 4 * (optimisticVotersValue v r).dedup.length) &&
          conflictsValue v.sigma v.locks s r then ", another block is vetoed" else "")
    | none => "optimistic: too few voters"

/-- The case of a voting transition, and that of the optimistic confirmation after the own vote. -/
def tryVoteCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s : Nat) : String :=
  let vote : Int := 4 * sp.Δ * (s : Int) + sp.Δ
  if joinedValue sp v s = false then "vote: not joined"
  else if v.votedSlot = some s then "vote: has voted"
  else if vote < (t : Int) then "vote: too late"
  else
    let V := mergedViewValue sp v s
    let locks := if 0 < s then unlockValue sp v v.locks s ((s : Int) - 1) V else v.locks
    let h := headValueIn v (viableIn v.sigma (voteDomainValue sp v s)) locks V ((s : Int) - 1) s
    let moved := if 0 < s ∧ locks ≠ liveLocksValue v.sigma v.locks s then ", a lock is moved" else ""
    if (t : Int) < vote ∧ s = 0 then "vote: early, the slot 0"
    else if (t : Int) < vote ∧ ((metaOf v h).map fun f => f.slot) ≠ some s then
      "vote: early, the head is of another slot"
    else
      (if (t : Int) < vote then "vote: early, the head is of the slot" else "vote: due") ++ moved ++
      if mv = false then ", no permission" else
        let w := admitOwnValue { v with locks := locks, votedSlot := some s } ⟨self, s, h⟩ t
        (if w.pool.length = v.pool.length then ", the vote is held" else "") ++ "; " ++
          optimisticCase sp w t s

/-- The case of the admission of the vote `x`. -/
def admitCase {n : Nat} (v : AbsNodeValue n) (x : AC.Vote n) : String :=
  let among (l : List (AC.Vote n × Time)) : String :=
    if x ∈ l.map Prod.fst then "held"
    else if 2 ≤ ((l.map Prod.fst).filter fun y => decide (y.val = x.val)).dedup.length then
      "of an equivocator"
    else "new"
  if x.slot = v.m then s!"the vote of the slot s is {among v.pool}"
  else if x.slot + 1 = v.m then s!"the vote of the slot s - 1 is {among v.poolBefore}"
  else "the vote is of another slot"

/-- The case of a confirmation update, from a value whose current slot is `u + 1`. -/
def updateCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (u : Nat) : String :=
  match confirmationValue sp v u with
  | none => "update: no result"
  | some c =>
    let w := updateConfirmationValue sp v u
    let new := w.locks.filter fun l => decide (l.slot = u) && !decide (l ∈ v.locks)
    "update: a result" ++
      (if conflictsValue v.sigma v.locks (u + 1) c = true then ", vetoed"
        else if w.latestConfirmed = v.latestConfirmed then ", latest_confirmed stays"
        else ", latest_confirmed moves") ++
      (if new.any (·.fast) then ", a fast lock" else ", no fast lock") ++
      (if new.any (! ·.fast) then ", a slow lock" else ", no slow lock")

def blockCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool)
    (t s r : Nat) : String :=
  let w := blockReceiptValue (advanceSlot v s) r t
  (if r ∈ v.sigma.blocks.map (·.1) then "" else "no such block; ") ++ optimisticCase sp w t s ++
    "; " ++ tryVoteCase sp (optimisticValue sp w t s) self mv t s

def tickCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (self : Fin sp.n) (mv : Bool) (t s : Nat) :
    String :=
  let w := advanceSlot v s
  if joinedValue sp w s = false then "tick: not joined"
  else if (t : Int) = 4 * sp.Δ * (s : Int) + sp.Δ then tryVoteCase sp w self mv t s
  else if (t : Int) = 4 * sp.Δ * (s : Int) + 2 * sp.Δ then
    if s = 0 then "update: the slot 0" else updateCase sp w (s - 1)
  else "tick: another time"

def proposalCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) : String :=
  let w := advanceSlot v s
  if joinedValue sp v s = false then "proposal: not joined"
  else if s = 0 then "proposal: the slot 0"
  else
    let p := (proposalValue sp w s).2
    if p.1 = [] then "proposal: no vote"
    else if p.1.length = p.2.length then "proposal: every vote in the support"
    else "proposal: a vote that is not in the support"

def sourceCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (s : Nat) : String :=
  if joinedValue sp v s = false then "source: not joined"
  else match fgSourceValue sp v s, fgSourceValue { sp with deepDepth := none } v s with
    | none, _ => "source: none"
    | _, some _ => "source: a fast lock"
    | _, none => "source: deep"

def mkBlockCase {n : Nat} (v : AbsNodeValue n) (h : Nat) : String :=
  match v.sigma.blocks.find? (fun e => e.1 == h), proposalAttsValue v h with
  | some e, some l =>
    let held := v.sigma.atts.filter fun a => decide (e.2.2.validAtt a)
    if blockAttCapacity < l.length then "block: more attestations than blockAttCapacity"
    else s!"block: {if l = [] then "no attestation" else "attestations"}" ++
      (if held.any fun a => decide (a.h < e.2.2.h) && decide (a ∈ l) then ", one for the pending pair"
        else "") ++
      (if l.length < held.length then ", one on the chain" else "") ++
      (if held.length < v.sigma.atts.length then ", one not valid" else "")
  | _, _ => "block: the concrete state has no block with the root of the parent"

/-- The case of a call of the AC or of a node handler on the value `v`. -/
def timedCase (sp : AC.ACParams) (v : AbsNodeValue sp.n) (P : Params) (hP : P = sp.toParams)
    (c : Call) : String :=
  let rejected := (timedStep sp v c).isNone
  match c with
  | .timed "acTick" [t, s, self, mv] =>
    if h : self < sp.n then
      if rejected then rejectedFor sp v.m t s (acOnTickStep sp v ⟨self, h⟩ (mv ≠ 0) t s).1
      else tickCase sp v ⟨self, h⟩ (mv ≠ 0) t s
    else "self ≥ n"
  | .timed "acProposal" [t, s] => if rejected then restartWhy sp v.m t s else proposalCase sp v s
  | .timed "acToFG" [t, s] => if rejected then restartWhy sp v.m t s else sourceCase sp v s
  | .timed "acMessage" [t, s, self, mv, val, slot, head]
  | .timed "nodeMessage" [t, s, self, mv, val, slot, head] =>
    if h : self < sp.n ∧ val < sp.n then
      let x : AC.Vote sp.n := ⟨⟨val, h.2⟩, slot, head⟩
      if rejected then rejectedFor sp v.m t s (acOnMessageStep sp v ⟨self, h.1⟩ (mv ≠ 0) t s x).1
      else
        let w := admitValue (advanceSlot v s) x t
        admitCase (advanceSlot v s) x ++ "; " ++ optimisticCase sp w t s ++ "; " ++
          tryVoteCase sp (optimisticValue sp w t s) ⟨self, h.1⟩ (mv ≠ 0) t s
    else if self < sp.n then "val ≥ n" else "self ≥ n"
  | .timed "acBlock" [t, s, self, mv, root] =>
    if h : self < sp.n then
      if rejected then rejectedFor sp v.m t s (acOnBlockStep sp v ⟨self, h⟩ (mv ≠ 0) t s root).1
      else blockCase sp v ⟨self, h⟩ (mv ≠ 0) t s root
    else "self ≥ n"
  | .timed "mkBlock" [t, s, self, h, _] =>
    if sp.n ≤ self then "self ≥ n"
    else if restartWhy sp v.m t s ≠ "" then restartWhy sp v.m t s else mkBlockCase v h
  | .nodeBlock [t, s, self, mv] b p =>
    let A := argOf b
    let why := (step P (hP ▸ v.sigma) (.block b)).2.2
    if h : self < sp.n then
      if declCapacity < p.head! then "more declared head votes than declCapacity"
      else match absArg sp.n A, payloadOf sp.n p with
        | some a, some d =>
          if s < a.slot then "the block is of a later slot"
          else if d.any fun x => decide (x.1.slot + 1 ≠ a.slot) then
            "a declared head vote is of another slot"
          else if why ≠ "" then "the FG rejects: " ++ why
          else match onBlockExecutable sp.toParams v.sigma (some a) with
            | none => "the FG rejects"
            | some σ =>
              let w := blockAdded v σ ⟨a.slot, a.atts, d, ⊥⟩
              if rejected then "after the FG accepts: " ++
                rejectedFor sp v.m t s (acOnBlockStep sp w ⟨self, h⟩ (mv ≠ 0) t s a.root).1
              else blockCase sp w ⟨self, h⟩ (mv ≠ 0) t s a.root
        | none, _ => "the FG rejects: " ++ why
        | _, none => "a declared head vote with val ≥ n"
    else "self ≥ n"
  | .timed "nodeTick" [t, s, self, pr, mv, fd, d] =>
    if h : self < sp.n ∧ pr < sp.n then
      let me : Fin sp.n := ⟨self, h.1⟩
      match acOnTickExecutable sp v me (mv ≠ 0) t s with
      | none => "ac_on_tick rejects: " ++
          rejectedFor sp v.m t s (acOnTickStep sp v me (mv ≠ 0) t s).1
      | some (v1, _) =>
        let due : Bool := 0 < s ∧ (t : Int) = 4 * sp.Δ * (s : Int)
        let one := tickCase sp v me (mv ≠ 0) t s ++ "; "
        let two := if !due then "no proposal at this time"
          else if pr ≠ self then "another proposer" else proposalCase sp v1 s
        match (if due ∧ pr = self then tickProposalValue sp v1 me (mv ≠ 0) t s d
            else some (v1, none, none)) with
        | none => one ++ two ++ "; the proposal is rejected: " ++
            match acProposalExecutable sp v1 t s with
            | some (w, some (h, p)) => match mkBlockExecutable sp w me t s h d with
              | none => mkBlockCase w h
              | some (w', a) => match onBlockExecutable sp.toParams w'.sigma (some a) with
                | none => "the FG rejects: " ++ (step P (hP ▸ w'.sigma) (.block (blockNumbers a))).2.2
                | some σ => rejectedFor sp w'.m t s (acOnBlockStep sp
                    (blockAdded w' σ ⟨a.slot, a.atts, declaredOf p, ⊥⟩) me (mv ≠ 0) t s a.root).1
            | _ => ""
        | some (v2, x, b) =>
          one ++ two ++ (if b.isSome then (if x.isSome then ", a block and a vote" else ", a block")
            else "") ++ "; " ++
          if fd = 0 then "no FG update" else
            match tickFgValue sp v2 me t s with
            | none => "the FG update is rejected: " ++ sourceCase sp v2 s
            | some (_, _, none) => sourceCase sp v2 s ++ ", no attestation"
            | some (_, _, some a) => sourceCase sp v2 s ++
                if a.timeout then ", a timeout" else ", a target vote"
    else "self ≥ n, or the proposer is"
  | _ => ""

/-- The heights of a record, as a concrete state holds them, for what it has at them
(`recordEntries`). -/
def recordItemsOf (l : List (Nat × Option Nat × Option Nat × List Nat)) : List RecordItem :=
  l.map fun (j, target, lock, timeouts) => ⟨j, target, lock, timeouts⟩

def expected (path : String) (explain : Bool) : IO UInt32 := do
  let some i ← readInputs path | return 1
  if h : (1 ≤ i.n ∧ i.n ≤ validatorLimit) ∧ 1 ≤ i.Δ ∧ (2 ≤ i.k ∧ i.k ≤ lockWindowLimit) ∧ 2 ≤ i.c then
    let sp := acParams i.n h.1.1 i.δt i.g i.Δ h.2.1 i.k h.2.2.1.1 i.c h.2.2.2 i.committee i.optimistic
      i.deep
    let P := sp.toParams
    let init := (initState i.g).bytes
    let mut v : AbsNodeValue sp.n := absNodeValue sp.n init
    for c in i.calls do
      let (line, v?, why) := step P v.sigma c
      match c, v? with
      | .attest val src, _ =>
        let hs := v.record.map (·.height)
        let (r, s?, case) := attestStep P v.sigma (recordOf v.record) hs val src
        if let some (Λ', hs') := s? then
          v := { v with record := recordItemsOf (recordEntries Λ' hs' (v.sigma.blocks.map (·.1))) }
        IO.println (s!"{line} -> {r}" ++ if explain then s!"   # {case}" else "")
      | .restart t s, _ | .nodeRestart t s, _ =>
        let value := match c with
          | .nodeRestart _ _ => nodeRestartExecutable sp v t s
          | _ => acRestartExecutable sp v t s
        match value with
        | some w =>
          v := w
          IO.println (s!"{line} -> 1 m {w.m}{showStamps w}" ++
            if explain then s!"   # the blocks: {v.sigma.blocks.map (·.1)}" else "")
        | none =>
          IO.println (s!"{line} -> 0" ++
            if explain then s!"   # {restartWhy sp v.m t s}" else "")
      | .timed _ _, _ | .nodeBlock _ _ _, _ =>
        let case := if explain then s!"   # {timedCase sp v P rfl c}" else ""
        match timedStep sp v c with
        | some (r, w) =>
          v := w
          IO.println s!"{line} -> {r}{showAC w}{showStamps w}{case}"
        | none => IO.println s!"{line} -> 0{case}"
      | .frame, _ =>
        IO.println (s!"{line} -> 1 {showFrame (toFrameExecutable v.sigma)}" ++
          if explain then s!"   # {frameCases v.sigma}" else "")
      | _, some w =>
        -- A block of this procedure has the metadata the initial concrete state has at its index.
        v := { v with
          sigma := w
          metadata := v.metadata ++ (List.range (w.blocks.length - v.metadata.length)).map fun j =>
            blockMetadata sp.n init (v.metadata.length + j) }
        IO.println (s!"{line} -> 1" ++ if explain ∧ why ≠ "" then s!"   # {why}" else "")
      | _, none => IO.println (s!"{line} -> 0" ++ if explain then s!"   # {why}" else "")
    for l in showValue v.sigma do
      IO.println l
    let record := recordEntries (recordOf v.record) (v.record.map (·.height))
      (v.record.flatMap (·.timeouts))
    for l in showRest v v.record.length record do
      IO.println l
    return 0
  else
    IO.eprintln (s!"Expected: n must be at least 1 and at most {validatorLimit}, delta at least " ++
      s!"1, k at least 2 and at most {lockWindowLimit} and c at least 2: {i.n}, {i.Δ}, {i.k}, {i.c}")
    return 1

/-! ## The initial concrete state, and the concrete state the hardware left -/

/-- The quadwords of a sequence of bytes that are not zero, with their indices, from index `j`
on. -/
partial def nonzero (B : List UInt8) (j : Nat) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
  match B with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    if b0 == 0 && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0 && b5 == 0 && b6 == 0 && b7 == 0 then
      nonzero rest (j + 1) acc
    else
      nonzero rest (j + 1) (acc.push (j, (qwordAt [b0, b1, b2, b3, b4, b5, b6, b7] 0).toNat))
  | _ => acc

def init (path : String) : IO UInt32 := do
  let some i ← readInputs path | return 1
  for (j, x) in nonzero (initState i.g).bytes 0 #[] do
    IO.println s!"q {j} {x}"
  IO.println s!"end {stateQwords}"
  return 0

def readDump (inputs dump : String) : IO UInt32 := do
  let some i ← readInputs inputs | return 1
  let mut bytes : Array UInt8 := Array.replicate stateBytes 0
  let mut ended := false
  for ws in lines (← IO.FS.readFile dump) do
    match ws with
    | ["q", js, xs] =>
      match js.toNat?, numbers? [xs] with
      | some j, some [x] =>
        unless j < stateQwords do
          IO.eprintln s!"Expected: the concrete state dump has a quadword at index {j}"; return 1
        for k in List.range 8 do
          bytes := bytes.set! (8 * j + k) (UInt8.ofNat (x / 256 ^ k % 256))
      | _, _ => IO.eprintln "Expected: unreadable concrete state dump"; return 1
    | ["end", qs] =>
      unless qs.toNat? = some stateQwords do
        IO.eprintln s!"Expected: the dump is of {qs} quadwords, a concrete state has {stateQwords}"
        return 1
      ended := true
    | _ => IO.eprintln "Expected: unreadable concrete state dump"; return 1
  unless ended do
    IO.eprintln "Expected: the concrete state dump has no line `end <number>`"; return 1
  let d := absNodeValue i.n bytes.toList
  for l in showValue d.sigma ++ showRest d d.record.length
      (recordEntries (recordOf d.record) (d.record.map (·.height))
        (d.record.flatMap (·.timeouts))) do
    IO.println l
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["init", path] => init path
  | ["expected", path] => expected path false
  | ["explain", path] => expected path true
  | ["read", inputs, dump] => readDump inputs dump
  | _ =>
    IO.eprintln ("usage: lake env lean --run hardware-test/Expected.lean " ++
      "(init <input list> | expected <input list> | explain <input list> | " ++
      "read <input list> <concrete state dump>)")
    return 1
