# goldilocks-asm

[![CI](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-blue.svg)](lean-toolchain)

[English](README.md) | 日本語

Ethereum コンセンサスアルゴリズムの最新提案である Goldilocks の形式仕様に対する検証済みの具体実装プロジェクト。
Lean の中に x86-64 アセンブリとして書かれ、形式仕様のリファインメントであることが証明され、x86-64 の実機で動く。

> [!WARNING]
> **開発途中(Work In Progress)。** いま実装され証明されているのは、Goldilocks の 1 つの部分、ストアの attestation の枝
> (`Store.onAttestation`)と、そのリファインメント(1 ステップの対応と振る舞いの包含)である。
> 残り(ブロック、ファイナリティ、フォーク選択)はまだ実装しておらず、Goldilocks の完全な実装にはなっていない。

## これは何か

[verified-consensus](https://github.com/ethlabs-org/verified-consensus) は Goldilocks を Lean で定義し、その性質を
証明している。ただしその定義は数学であり、CPU が何をするかは述べていない。このリポジトリはその下に x86 の層を足し、
実際に動くコードそのものを証明の対象にする。

- **意味論は自前ではない。** x86-64 の各命令がレジスタ・フラグ・メモリをどう変えるかは、アセンブリのプログラムを検証する Lean の枠組み [kraken](https://github.com/AeneasVerif/kraken) が定義している。x86 の層は自前の意味論を持たない。
- **実装。** Goldilocks を、Lean が推論できる値(kraken のプログラムの型の値)として、Lean の中に x86-64 アセンブリで書いている。
- **証明。** そのアセンブリをこの意味論で実行すると戻り先に達し、結果が verified-consensus の定義の与えるものになることを、kraken の手続きの仕様の形の定理として述べて証明している。
- **出力。** `.s` ファイルは、定理が対象とする定義そのものから、kraken の AT&T 記法の出力で書き出される。アセンブリの文面を別に手で書いた箇所は無い。
- **実機での実行。** 出力した `.s` を x86-64 の Linux の実機で組み立てて実行し、結果を Lean の定義と照合する。

verified-consensus 自体には手を入れていない。x86 の層は、固定したコミットの verified-consensus と kraken に依存する別の Lake
パッケージなので、verified-consensus の定理とその信頼範囲は変わらない。

## いま証明されていること

1 つの部分: ストアの attestation の枝 `Store.onAttestation`。attestation がまだ無ければストアのプールに加える。
その実装について、続く 3 つの節の 3 つのことを証明している: 手続きの仕様、1 ステップの対応、振る舞いの包含。
合わせて、実装が形式仕様のリファインメントであることを述べる。

どの証明にも `sorry` は無く、依存する公理は `propext`、`Classical.choice`、`Quot.sound` だけである。

証明が覆わないもの: kraken の意味論そのもの(手で書かれたもので、信頼している)、命令の機械語への符号化(kraken は
組み立てとリンクの前のアセンブリを対象にする)、命令から文面への出力、例外・割り込み・特権。実機での実行は、
まさにこの隙間を試すためにある。

## attestation の枝

実装は、検証者 `n` 人ぶんのプログラム `onAttestationProg n`(`GoldilocksAsm/Code.lean`)である。相手にするのは「領域」、
つまり呼び出し側が所有するメモリのひと続きで、件数 1 語と、64 ビットの語 6 つ(`val`、`h`、`T`、フラグ、
ファイナリティの組の 2 つの値)の項目 16 個からなる。System V AMD64 の呼び出し規約で、領域へのポインタと 6 つの語を
受け取り、`rax` に 1(受理)か 0(拒否)を返す。

`n` = 4 で出力したプログラム(`n` が現れるのは命令 `movq $4, %rax` だけ):

```asm
onAttestation:
movq 8(%rsp), %r10
andq $3, %r8
xorq %r11, %r11
testq $2, %r8
cmove %r11, %r9
cmove %r11, %r10
movq $4, %rax
cmpq %rax, %rsi
jae .Lreject
movq (%rdi), %r11
lea 8(%rdi), %rax
testq %r11, %r11
je .Labsent
.Lscan:
cmpq %rsi, (%rax)
jne .Lnext
cmpq %rdx, 8(%rax)
jne .Lnext
cmpq %rcx, 16(%rax)
jne .Lnext
cmpq %r8, 24(%rax)
jne .Lnext
cmpq %r9, 32(%rax)
jne .Lnext
cmpq %r10, 40(%rax)
jne .Lnext
movq $1, %rax
ret
.Lnext:
addq $48, %rax
decq %r11
jne .Lscan
.Labsent:
movq (%rdi), %r11
cmpq $16, %r11
je .Lreject
movq %rsi, (%rax)
movq %rdx, 8(%rax)
movq %rcx, 16(%rax)
movq %r8, 24(%rax)
movq %r9, 32(%rax)
movq %r10, 40(%rax)
incq %r11
movq %r11, (%rdi)
movq $1, %rax
ret
.Lreject:
xorq %rax, %rax
ret
```

まず 6 つの語を、項目を格納する形に直す: フラグは下位 2 ビットだけを残し、ファイナリティの組が無ければ 2 つの値を
0 にする。こうすると、2 つの attestation が等しいのは 6 つの語が等しいとき、ちょうどそのときになる。次に `val` を
`n` と比べ、等しい項目を探して領域の項目をたどり、無ければ、領域が満杯でないかぎり末尾に加える。

定理 `GoldilocksAsm.onAttestation_spec`(`GoldilocksAsm/OnAttestation.lean`):

```lean
theorem onAttestation_spec (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)]
    (B : Region) (w : Item) (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) :
    (onAttestationProg P.n).toExecutable.ProcSpec
      (@Labels.label! (onAttestationProg P.n).toExecutable.labels "onAttestation") ra
      (fun s =>
        SysV.Call 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra s ∧
        Args p w s ∧ Inv P.n B.bytes)
      (fun s s' => ∃ B' : Region,
        SysV.Ret 0 (StackArg w.f2 s.regs.rsp.toBitVec ⋆ (Eq (B'.bytes.At p) ⋆ R)) ra s s' ∧
        Inv P.n B'.bytes ∧
        ((s'.regs.rax.toBitVec = 0#64 ∧ B' = B) ∨
         (s'.regs.rax.toBitVec = 1#64 ∧ ∃ a, decode? P.n w = some a ∧
            atts P.n B'.bytes = (Store.onAttestation (absStore (P := P) acp₀ B.bytes) a).atts)) ∧
        (s'.regs.rax.toBitVec = 0#64 ↔
          (P.n ≤ w.val.toNat ∨
           (count B.bytes = capacity ∧ ∀ a, decode? P.n w = some a → a ∉ atts P.n B.bytes))))
```

言葉にすると: 具体側の不変条件(`Inv`: 件数が容量以下で、どの項目も `val` が `n` 未満で、項目を格納する形になっている)を
満たすすべての領域の内容 `B` と、すべての 6 つの語 `w` について、ラベル `onAttestation` から入ったコードは戻り先 `ra` に達する。
そのとき、拒否して(`rax` が 0)領域が元のままであるか、受理して(`rax` が 1)、領域を復号したリスト(`atts`)が、
実行前の領域を復号したリストを `atts` とするストア(`absStore`)と、`w` を復号した attestation(`decode?`)に
`Store.onAttestation` を適用したものの `atts` に等しいかの、どちらかである。拒否になるのは、`val ≥ n` のときか、
領域が満杯でその attestation が領域に無いときの、ちょうどそのときである。不変条件は保たれ、callee-saved レジスタ、
スタック、領域の外のメモリは変わらない。仮定は、呼び出し規約、領域の所有、不変条件、`n` が 64 ビットに収まること、
`WellFormedLayout` だけである。

`ProcSpec` は kraken の手続きの仕様で、実行前の機械の状態についての条件と、実行前と実行後の状態の関係についての
条件の組であり、kraken の意味論による実行 `step1` の上で述べられている。証明に `sorry` は無く、依存する公理は
上の 3 つだけである。

## 1 ステップの対応

リファインメントは 2 つの系を関係づける。抽象側は形式仕様のストアで、`Store.onAttestation` で動く。具体側は領域で、
手続きの呼び出しで動く。定義と定理(`GoldilocksAsm/Refinement.lean`。`absStore` は `GoldilocksAsm/Region.lean`):

```lean
def Moves (e : Executable) (x y : MachineState) : Prop :=
  ∀ post : MachineState → Prop, step1 e x post → post y

def Reaches (e : Executable) : Nat → MachineState → MachineState → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ m, Moves e x m ∧ Reaches e k m y

def Transition (n : Nat) [Layout (onAttestationProg n)]
    (B : Region) (w : Item) (B' : Region) (r : BitVec 64) : Prop :=
  ∃ (p : BitVec 64) (ra : Int64) (R : Mem 64 → Prop) (t s' : MachineData) (k : Nat),
    ¬ Kraken.Program.ContainsAddr (onAttestationProg n) ra ∧
    SysV.Call 0 (StackArg w.f2 t.regs.rsp.toBitVec ⋆ (Eq (B.bytes.At p) ⋆ R)) ra t ∧ Args p w t ∧
    Reaches (onAttestationProg n).toExecutable k
      ⟨t, @Labels.label! (onAttestationProg n).toExecutable.labels "onAttestation"⟩ ⟨s', ra⟩ ∧
    s'.dmem.loadBytes p regionBytes = some B'.bytes ∧ s'.regs.rax.toBitVec = r

def absStore {P : Params} {ACP : Type} (acp₀ : ACP) (B : List UInt8) : Store P ACP :=
  { Store.init acp₀ with atts := atts P.n B }

theorem transition_refines (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] (B B' : Region) (w : Item) (r : BitVec 64)
    (hI : Inv P.n B.bytes) (h : Transition P.n B w B' r) :
    Inv P.n B'.bytes ∧
    ((r = 1#64 ∧ ∃ a, decode? P.n w = some a ∧
        absStore (P := P) acp₀ B'.bytes = Store.onAttestation (absStore acp₀ B.bytes) a) ∨
     (r = 0#64 ∧ absStore (P := P) acp₀ B'.bytes = absStore acp₀ B.bytes))
```

`Transition n B w B' r` が具体側の遷移関係である: 内容が `B` の領域と 6 つの語 `w` に対する手続きの呼び出しが、
領域の内容が `B'`、戻り値が `r` で戻りうる。この関係は kraken の意味論による実行 `step1` だけから定義している。
`Moves` は `step1` を機械の状態のあいだの関係として読んだもの、`Reaches` はその `k` ステップで、遷移は、ラベル
`onAttestation` で呼び出し規約を満たす状態から戻り先の状態までの実行であり、戻り先で領域と `rax` を読む。
戻り先は、呼び出し側のコードがそうであるように、手続きのコードの外にある。`absStore` が抽象化の関数で、領域の内容を、
領域を復号したリストを `atts` とする初期ストアに写す。

定理 `GoldilocksAsm.transition_refines` が述べるのは: 具体側の不変条件を満たす領域からのどの遷移も不変条件を保ち、
受理(`r` が 1)なら遷移後の領域が表すストアは遷移前の領域が表すストアに `Store.onAttestation` を適用したものに等しく、
拒否(`r` が 0)なら領域が表すストアは遷移の前後で等しい。仮定は `onAttestation_spec` の仮定にあるもの、つまり
不変条件、`n` が 64 ビットに収まること、`WellFormedLayout` だけである。この定理は `onAttestation_spec` から従う。
証明に `sorry` は無く、依存する公理は同じ 3 つだけである。

## 振る舞いの包含

1 ステップの対応は、件数 0 の領域から始まる、呼び出しの任意の有限の列に及ぶ(`GoldilocksAsm/Refinement.lean`):

```lean
def Run (n : Nat) [Layout (onAttestationProg n)] (B : Region) :
    List (Item × BitVec 64) → Region → Prop
  | [], B' => B = B'
  | (w, r) :: l, B' => ∃ M, Transition n B w M r ∧ Run n M l B'

def accepted (n : Nat) (l : List (Item × BitVec 64)) : List (FG.Att n) :=
  l.filterMap fun c => if c.2 = 1#64 then decode? n c.1 else none

theorem run_refines (P : Params) (hn : P.n < 2 ^ 64) {ACP : Type} (acp₀ : ACP)
    [WellFormedLayout (onAttestationProg P.n)] (B₀ B : Region) (l : List (Item × BitVec 64))
    (h0 : count B₀.bytes = 0) (h : Run P.n B₀ l B) :
    Store.Reachable acp₀ (absStore (P := P) acp₀ B.bytes) ∧
    absStore (P := P) acp₀ B.bytes = (Store.init acp₀).addAtts (accepted P.n l)
```

`Run n B l B'` が具体側の遷移の有限の列である: 6 つの語と戻り値で与えた呼び出しの列 `l` が、内容が `B` の領域から
内容が `B'` の領域へ順に導く。`accepted n l` は `l` のうち受理された入力を復号した列、つまり戻り値が 1 の呼び出しの
語が表す attestation の列である。

定理 `GoldilocksAsm.run_refines` が述べるのは: どんな列でも、最後の領域が表すストアは形式仕様の許すストアである。
そのストアは、初期ストアから形式仕様のステップで到達でき(verified-consensus の `Store.Reachable acp₀`)、初期ストアと
受理された入力に `Store.addAtts` を適用したものに等しい。仮定は `onAttestation_spec` の仮定にあるもの、つまり
`n` が 64 ビットに収まることと `WellFormedLayout` だけである。件数 0 の領域は不変条件を満たす。この定理は
`transition_refines` から、列についての帰納法で従う。証明に `sorry` は無く、依存する公理は同じ 3 つだけである。

## 再現のしかた

パッケージのディレクトリはリポジトリの直下(`lakefile.toml` のある場所)。Lean は verified-consensus と同じ
v4.35.0。

```sh
lake exe cache get
lake build
! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean
lake env lean scripts/Audit.lean
lake exe emit 4 > onAttestation.s
```

`scripts/Audit.lean` は `onAttestation_spec`、`transition_refines`、`run_refines` の公理を表示し、具体的な入力で
プログラムを kraken の意味論の上で実行する。
`lake exe emit <n>` は、検証者 `n` 人ぶんの手続きの `.s`(AT&T 記法、x86-64 Linux の GNU as 向け)を標準出力に書く。
出力は毎回同じである。`emit` が書き出す手続きはこれだけである。

出力した `.s` は、x86-64 の Linux の実機でも組み立てて実行してある。件数 0 の領域から始めた呼び出しの列で、
重複、語は違うが復号すると同じ attestation になる入力、`val ≥ n`、容量を超える件数、満杯の領域にすでにある
attestation、ファイナリティの組の有無、64 ビットの最大値を含む。すべての戻り値と、最後の領域を復号したリストが、
同じ列を Lean の `Store.onAttestation` と `Store.addAtts` で評価した結果と一致した。
この実行のためのスクリプトは特定の事業者に結び付いているので、このリポジトリには含めていない。
実機と意味論が食い違ったときは、実機を正とする。

## 構成

| パス | 内容 |
|---|---|
| `lakefile.toml`、`GoldilocksAsm/` | x86 の層。Lake パッケージ `goldilocks-asm` とそのライブラリ。`Code.lean`(アセンブリ)、`Words.lean`(64 ビットの語としてのメモリ)、`Region.lean`(領域、復号、不変条件、抽象化の関数)、`OnAttestationExec.lean`(attestation の手続きの、kraken の意味論による実行)、`OnAttestation.lean`(その定理)、`Refinement.lean`(具体側の遷移関係、1 ステップの対応、振る舞いの包含) |
| `EmitMain.lean`、`scripts/` | 実行ファイル `emit`(kraken の出力に、`.s` にするための行を足す)と、ライブラリに含めない監査(`Audit.lean`) |
| `lake-manifest.json` | 固定した依存。verified-consensus(形式仕様)はコミット `284753d` に、kraken(x86-64 の意味論と出力)はコミット `58b530a` に固定した Git の依存で、最初のビルドで Lake が取得する。中身は変更しない |

## コントリビュート

Pull request を歓迎する。Pull request は GitHub 上では merge されない。受け入れられた pull request は非公開の正本の
リポジトリに取り込まれ、次の版の公開時に close される。すべてのコミットに DCO の sign-off(`Signed-off-by:`)が要る。
詳しくは [CONTRIBUTING.md](CONTRIBUTING.md)。

## ライセンス

[MIT License](LICENSE)。Copyright (c) 2026 Nyx Foundation.
