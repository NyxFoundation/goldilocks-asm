# goldilocks-asm

[![CI](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/NyxFoundation/goldilocks-asm/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-blue.svg)](lean-toolchain)

[English](README.md) | 日本語

Ethereum コンセンサスアルゴリズムの最新提案である Goldilocks の形式仕様に対する検証済みの具体実装プロジェクト。
Lean の中に x86-64 アセンブリとして書かれ、形式仕様のリファインメントであることが証明され、x86-64 の実機で動く。

> [!WARNING]
> **開発途中(Work In Progress)。** いま実装され証明されているのは、Goldilocks の関数 1 つ(`TimeGrid.slotOf`)だけである。
> 残り(ブロック、投票、フォーク選択)はまだ実装しておらず、Goldilocks の完全な実装にはなっていない。

## これは何か

[verified-consensus](https://github.com/ethlabs-org/verified-consensus) は Goldilocks を Lean で定義し、その性質を
証明している。ただしその定義は数学であり、CPU が何をするかは述べていない。このリポジトリはその下に x86 の層を足し、
実際に動くコードそのものを証明の対象にする。

- **意味論。** x86-64 の各命令がレジスタ・フラグ・メモリをどう変えるかを、実装が使う命令だけについて、Lean で自前で定義している。
- **実装。** Goldilocks を、Lean が推論できる値として、Lean の中に x86-64 アセンブリで書いている。
- **証明。** そのアセンブリをこの意味論で実行すると停止し、verified-consensus の定義が与える値を返すことを、分離論理の定理として述べて証明している。
- **出力。** `.s` ファイルは、定理が対象とする定義そのものから出力される。アセンブリの文面を別に手で書いた箇所は無い。
- **実機での実行。** 出力した `.s` を x86-64 の Linux の実機で組み立てて実行し、結果を Lean の定義と照合する。

verified-consensus 自体には手を入れていない。x86 の層は、固定したコミットの verified-consensus に依存する別の Lake
パッケージなので、verified-consensus の定理とその信頼範囲は変わらない。

## いま証明されていること

関数 1 つ: `TimeGrid.slotOf`。時刻 `t` を、それが属するスロットへ写す(`t / slotLen`。負の `t` では `0`)。
Goldilocks の残り(ブロック、投票、フォーク選択)はまだ実装していない。

実装。呼び出し規約は System V AMD64(`rdi` = `t`、`rsi` = `slotLen`、結果は `rax`):

```asm
mov   rax, rdi
cqo
idiv  rsi
xor   rdx, rdx
test  rdi, rdi
cmovs rax, rdx
ret
```

定理 `GoldilocksAsm.slotOf_spec`(`GoldilocksAsm/SlotOf.lean`):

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

言葉で言うと: すべての time grid(定義により `slotLen` は正)とすべての `t` について、どちらも符号付き 64 ビットに
収まるかぎり、`base` から始めたコードは、除算エラーを起こさずに 7 命令以内で戻り先 `ra` に達し、`rax` に
`G.slotOf t` を残す。`triple` は、実行前の機械の状態についての条件と実行後の条件の組で、evm-asm の
`cpsTripleWithin` と同じ形をしている。定義は `GoldilocksAsm/SepLogic.lean` にあり、`GoldilocksAsm/Machine.lean` の
実行 `stepN` の上で述べられている。

証明に `sorry` は無く、依存する公理は `propext`、`Classical.choice`、`Quot.sound` だけである。

証明が覆わないもの: 命令の機械語への符号化(モデルのコードは番地から命令への表)、命令から文面への出力の対応、
SF 以外のフラグ、例外・割り込み・特権。実機での実行は、まさにこの隙間を試すためにある。

## 再現のしかた

パッケージのディレクトリはリポジトリの直下(`lakefile.toml` のある場所)。Lean は verified-consensus と同じ
v4.35.0。

```sh
lake exe cache get
lake build
! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean
lake env lean scripts/Audit.lean
lake exe emit slotOf > slotOf.s
```

`scripts/Audit.lean` は `slotOf_spec` の公理を表示し、具体的な入力でコードを意味論の上で実行する。
`lake exe emit slotOf` は `.s`(Intel 記法、x86-64 Linux の GNU as 向け)を標準出力に書く。出力は毎回同じである。

実機で実行するには(リポジトリの直下で、コマンド 1 つ):

```sh
HCLOUD_TOKEN=… ./hetzner/run.sh
```

これは OpenTofu で Hetzner Cloud に x86-64 の Linux サーバーを作り、出力した `.s` をそこで組み立てて
`hetzner/inputs.txt` の入力(負の `t`、`0`、スロットの境界とその前後、符号付き 64 ビットの最大値と最小値)で実行し、
すべての結果を Lean で評価した `TimeGrid.slotOf` の値と照合し、どう終わってもサーバーと SSH 鍵を削除する。
exit 0 になるのは、すべての結果が一致し、Hetzner Cloud に何も残っていないときだけである。必要なのは `tofu`、
`lake`、`ssh`、`curl`、`jq` と、読み書きできる `HCLOUD_TOKEN`。実機と意味論が食い違ったときは、実機を正とする。

## 構成

| パス | 内容 |
|---|---|
| `lakefile.toml`、`GoldilocksAsm/` | x86 の層。Lake パッケージ `goldilocks-asm` とそのライブラリ。`Machine.lean`(意味論)、`SepLogic.lean`(分離論理)、`Code.lean`(アセンブリ)、`SlotOf.lean`(定理)、`Emit.lean`(出力の仕組み) |
| `EmitMain.lean`、`scripts/` | 実行ファイル `emit` と、ライブラリに含めない補助(`Audit.lean`、`Expected.lean`) |
| `hetzner/` | x86-64 実機での実行 |
| `lake-manifest.json` | 固定した依存。verified-consensus(形式仕様)はコミット `284753d` に固定した Git の依存で、最初のビルドで Lake が取得する。中身は変更しない |

## コントリビュート

Pull request を歓迎する。Pull request は GitHub 上では merge されない。受け入れられた pull request は非公開の正本の
リポジトリに取り込まれ、次の版の公開時に close される。すべてのコミットに DCO の sign-off(`Signed-off-by:`)が要る。
詳しくは [CONTRIBUTING.md](CONTRIBUTING.md)。

## ライセンス

[MIT License](LICENSE)。Copyright (c) 2026 Nyx Foundation.
