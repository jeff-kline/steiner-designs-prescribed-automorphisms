# A proof of Babai’s conjecture on automorphism groups of Steiner designs

Jeffery Kline

**Status: version 1.0.0 admitted 2027-01-01 (UTC).** Tag [`v1.0.0`](https://github.com/jeff-kline/steiner-designs-prescribed-automorphisms/releases/tag/v1.0.0), version DOI [10.5281/zenodo.25871806](https://doi.org/10.5281/zenodo.25871806), all versions [10.5281/zenodo.25871805](https://doi.org/10.5281/zenodo.25871805). Lean 4 checks the proof from one consequence of a published theorem of Keevash. A separate AI session reviewed what Lean does not check and found no gap. No independent human expert has examined the proof. Admission is a release decision, not peer review. [Read the paper (PDF)](paper/main.pdf) · [Hexagon](https://hexagonmath.org/abs/2701.00811) · [Review record](audit/README.md) · [Release record](ADMISSION.md)

A Steiner design with block size $k$ is a set of points with a family of $k$-point blocks such that every two points lie together in exactly one block. We prove that for every $k\ge3$ and every finite group $G$ there are infinitely many $v$ for which some Steiner design with $v$ points and block size $k$ has full automorphism group isomorphic to $G$. This proves Conjecture 2.8 of Babai (1981), which asks for one such design for each $k$ and $G$, in the stronger form stated by Kantor. It was previously known for $k=3$ and when $k$ or $k-1$ is a prime power.

At each order $v$ that we construct there are at least $\exp(cv^2)$ nonisomorphic designs with this property, where $c>0$ depends only on $k$ and $G$. The proof uses a decomposition theorem of Keevash to build designs on which $G$ acts, and then changes local coordinates at random to rule out every other automorphism. It gives no explicit orders. The derivation of both results from the form of Keevash's theorem that we use is formalized in Lean 4.

## What is new

- **Theorem 1, the principal result.** For every $k\ge3$ and every finite group $G$, infinitely many orders $v$ have a Steiner design with $v$ points, block size $k$ and full automorphism group isomorphic to $G$. The orders include $v=f+mh$ for every sufficiently large $m\equiv1$ modulo $L(L-1)$, where the integers $f,h,L$ depend only on $k$ and $G$. The group fixes a subdesign of order $f$ pointwise and acts freely on the other points.
- **Corollary 6.** At each of these orders there are at least $\exp(cv^2)$ such designs up to isomorphism.
- **Formal verification.** Theorem 1 and Corollary 6 are formalized in Lean 4, assuming one consequence of Keevash's theorem. See [Formal verification](#formal-verification).
- **Lemma 2, a completion lemma that may be useful elsewhere.** Take all labelled pairs over a finite perfect group and delete some, with boundedly many damaged partners at each index. If two divisibility conditions hold and there are enough indices, the rest splits into labelled $k$-cliques. The lemma is derived from Keevash's theorem.

Not new: the case $k=3$, due to [Mendelsohn](https://doi.org/10.1016/0097-3165(78)90072-9), and by [Doyen and Kantor](https://doi.org/10.5802/alco.240) at every sufficiently large admissible order; the case where $k$ or $k-1$ is a prime power, announced by [Babai](https://doi.org/10.1017/CBO9780511662157.003) and proved by [Kantor](https://doi.org/10.1016/j.disc.2019.01.030). The smallest $k$ outside these cases is 15. We found no earlier or competing proof in the sources searched up to 1 January 2027. The [search log](audit/P1-SEARCH-LOG.md) lists them, and those we did not search.

## What the theorem does not say

- It gives no explicit order, and it does not reach every admissible order.
- It rests on Theorem 3.1 of [Keevash's preprint](https://arxiv.org/abs/1802.05900), version 1. We have not checked the proof of that theorem, and Lean assumes the consequence we use.
- Block size 2 is excluded. There the only design is the set of all pairs, and its group is the full symmetric group.

## Formal verification

The Lean 4 proofs are in [`lean/`](lean/) and use the library Mathlib. The CI build compiles every Lean file there. The files contain no `sorry` (Lean's marker for a missing proof), and the [axiom report](evidence/lean-axioms.txt) for 26 listed declarations shows no axioms beyond Lean's three standard ones, `propext`, `Classical.choice` and `Quot.sound`.

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorem 1 | yes | yes, assuming `KeevashInput` |
| Lemma 2 (completion) | yes | yes, assuming `KeevashInput` |
| Lemma 3 (adding indices) | yes | no |
| Lemma 4 (seed) | yes | yes, assuming `KeevashInput` |
| Lemma 5 (pattern) | yes | yes, assuming `KeevashInput`, except that Lean gives one $L\ge k$ and not every large $L$ |
| Corollary 6 (count) | yes | yes, assuming `KeevashInput` |

`KeevashInput` is the consequence of [Keevash's Theorem 3.1](https://arxiv.org/abs/1802.05900) that the paper uses. Lean proves neither that theorem nor the step from it to `KeevashInput`, which is part of the paper's proof of Lemma 2. Formalizing them was outside the budget for this release.

An AI session that took no part in the writing checked that step, and the paper's proofs of the progression, the action and the count, and found no gap. No independent human expert has examined the proofs.

All names below are in the namespace `Steiner`.

- **The assumption.** `KeevashInput k` says: for every finite group $P$ and every $\Delta$, on sufficiently many indices, a set of tags partitions into labelled $k$-cliques if each index has at most $\Delta$ partners at which a tag is missing and the set is an integer combination of labelled $k$-cliques. The main theorems assume it for every block size from 3 on, because the proof uses it both for $k$ and for the larger block size $L$.
- **Theorem 1 and Corollary 6.** `full_of_keevash` states both together (`FullStatement`). `babai_of_keevash` gives only the first sentence of Theorem 1, and `babai_one` gives Babai's form, one design for each group.
- **Section 5, with no assumption.** `rigidity`: given a seed, a pattern and an outer design on enough clusters, some choice of coordinates leaves no automorphism outside $G$.
- **Lemma 3.** The Lean proofs of Lemmas 4 and 5 place the prescribed cliques at explicit positions and do not need it.
- **Corollary 6, different count.** In each outer block Lean varies one cluster by a right translation. The paper counts all coordinate changes up to the symmetries of the pattern. Both give the stated bound.

## Reviews

A fresh session of Claude, given only the paper, the Lean statements then available and Keevash's preprint, reviewed what Lean does not check and found no gap. The two AI systems that wrote the proof also read each other's work. [audit/README.md](audit/README.md) gives the coverage and what no review has covered.

## Paper

`make paper` builds [`paper/main.pdf`](paper/main.pdf) from [`paper/main.tex`](paper/main.tex). [VERIFICATION.md](VERIFICATION.md) gives the recorded hash. `make lean` builds the Lean files and compares the axiom report.

## Citation

Jeffery Kline, *A proof of Babai’s conjecture on automorphism groups of Steiner designs*, version 1.0.0, 2027, [doi:10.5281/zenodo.25871806](https://doi.org/10.5281/zenodo.25871806). All versions: [doi:10.5281/zenodo.25871805](https://doi.org/10.5281/zenodo.25871805). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2701.00811](https://hexagonmath.org/abs/2701.00811) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

## License

GPL-3.0-only; see [LICENSE](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
