# Verification

No result depends on a computer calculation. The evidence is the proof in the paper and the published theorem it relies on, Theorem 3.1 of Keevash's "The existence of designs II" (arXiv 1802.05900, version 1). The [review record](audit/README.md) says who has read which part.

## Files

`make verify` checks the digest of each file listed in `MANIFEST.sha256`. The manifest covers every file of the release except itself.

## Rebuilding the paper

`make paper` rebuilds `paper/main.pdf`. It needs `pdflatex` with `amsmath`, `amssymb`, `amsthm`, `microtype`, `fancyhdr`, `geometry`, `xcolor` and `hyperref`. It runs three passes and fails on an undefined reference, an overfull box or a request to run LaTeX again. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts).

SHA-256 of `paper/main.pdf`: `2a7fa79cf6e3e385984135142867f40cd195b5362dba1885b1a9b9ff18ee84fb`
