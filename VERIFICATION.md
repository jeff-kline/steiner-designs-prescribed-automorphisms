# Verification

No result depends on a computer calculation. The evidence is the proof in the paper, the Lean proofs described below, and the published theorem they rely on, Theorem 3.1 of Keevash's "The existence of designs II" (arXiv 1802.05900, version 1). The [review record](audit/README.md) says who has read which part.

## Files

`make verify` checks the digest of each file listed in `MANIFEST.sha256`. The manifest covers every file of the release except itself.

## Rebuilding the paper

`make paper` rebuilds `paper/main.pdf`. It needs `pdflatex` with `amsmath`, `amssymb`, `amsthm`, `microtype`, `fancyhdr`, `geometry`, `xcolor` and `hyperref`. It runs three passes and fails on an undefined reference, an overfull box or a request to run LaTeX again. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts).

SHA-256 of `paper/main.pdf`: `658bf8c51c375d75d613058a6d165f22acfe3defc97603c73fe2b197e32d6a2b`

## Formal proofs in Lean

The Lean 4 files are in [`lean/`](lean/), with Lean and Mathlib v4.36.0. The [README](README.md#formal-verification) says which results they cover and what they assume. GitHub Actions builds them on every push to `main`, `lean` or a `lean-*` branch that touches `lean/` or the workflow ([workflow](.github/workflows/lean.yml)). The run fails if Lean gives any warning while building the target `Steiner`, if a file of the library contains `sorry`, `admit`, `native_decide` or a line beginning with `axiom `, or if a declaration listed in `lean/SteinerAudit.lean` uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

[`evidence/lean-axioms.txt`](evidence/lean-axioms.txt) is the axiom report of CI run [53160478044](https://github.com/jeff-kline/steiner-designs-prescribed-automorphisms/actions/runs/53160478044) on commit 08b6f3a, the tip of the branch `lean` merged here. One comment in `lean/Steiner/Definitions.lean` and the package version in `lean/lakefile.toml` have changed since. `make lean` repeats the build and compares the report.
