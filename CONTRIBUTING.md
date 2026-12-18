# Contributing to goldilocks-asm

Thank you for your interest in goldilocks-asm. This page explains how contributions reach the project and what we ask of every commit.

## How pull requests are incorporated

goldilocks-asm is developed in a private canonical repository. This public repository receives one commit per release, so its `main` branch contains only release commits.

Pull requests are welcome here, and they are reviewed here, but they are **not merged on GitHub**. Instead:

1. A maintainer reviews your pull request and discusses changes with you in the pull request.
2. Once accepted, the maintainer incorporates the change into the private canonical repository. Your pull request receives a comment saying that it has been incorporated and will be published with the next release.
3. The next release commit carries your name as a co-author (`Co-authored-by`).
4. When that release is published, your pull request is closed with a comment naming the version it was incorporated in (for example "incorporated in v0.2.0").

Because of this flow, an incorporated pull request shows as *closed* rather than *merged* on GitHub. The release commit is the record of your contribution.

Bug reports and questions are welcome as issues.

## Developer Certificate of Origin

goldilocks-asm does not use a contributor license agreement. Instead, every commit in a pull request must carry a [Developer Certificate of Origin](https://developercertificate.org/) sign-off, which certifies that you have the right to submit the change under the project's [MIT License](LICENSE).

A sign-off is a trailer line at the end of the commit message:

```
Signed-off-by: Your Name <you@example.com>
```

Git adds it for you when you commit with the `-s` flag:

```sh
git commit -s
```

To add sign-offs to commits you have already made, rebase with `git rebase --signoff` and push again. A pull request with an unsigned commit will not be accepted until it is fixed.

The CI of this repository (`.github/workflows/ci.yml`) checks the sign-off of every commit in a pull request with `scripts/check-dco.py`. On every pull request it also builds the project, checks that no `sorry` is left, checks the axioms of the main theorems, and checks that emitting the `.s` twice gives the same output.

## Before you open a pull request

- Build and check locally, as in the [README](README.md): `lake build`, `! grep -rn sorry GoldilocksAsm GoldilocksAsm.lean`, and `lake env lean scripts/Audit.lean`.
- Keep the proofs honest. Changes that weaken the main theorems `onAttestation_spec`, `transition_refines` and `run_refines` (narrowing the range of inputs, adding hypotheses), add an axiom, or leave a `sorry` are not accepted. The axioms printed by `scripts/Audit.lean` must stay within `propext`, `Classical.choice` and `Quot.sound`.
- Do not move the pinned commits of verified-consensus and kraken (the `rev` in `lakefile.toml` and `lake-manifest.json`), and do not vendor a modified copy of either.
- The x86-64 semantics and the printer are kraken's, at a pinned commit; this repository defines no semantics of its own. Please open an issue before proposing to change that.
- Results on real x86-64 hardware are taken as correct. If the hardware disagrees with the semantics, fix the implementation, not the input list or the expected values.
- Write code, comments and documents in English. `README.ja.md` is the Japanese copy of `README.md`; when you change one, please change the other in the same way. The maintainers generate the two panels of the README (the parts between the `panel` comments and the images in `docs/readme/`), so please leave those as they are.
- Sign off every commit (see above).

## License

By contributing, you agree that your contributions are licensed under the project's [MIT License](LICENSE).
