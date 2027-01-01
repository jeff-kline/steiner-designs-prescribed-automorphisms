# A proof of Babai’s conjecture on automorphism groups of Steiner designs

Jeffery Kline

**Status: release candidate for version 1.0.0, not yet admitted.** The repository is private. There is no tag and no DOI. The AI systems that wrote the proof also checked it; no separate reviewer and no independent human expert has examined it. Admission is a release decision, not peer review. [Read the paper (PDF)](paper/main.pdf) · [Review record](audit/README.md) · [Release record](ADMISSION.md)

A Steiner design with block size $k$ is a set of points with a family of $k$-point blocks such that every two points lie together in exactly one block. We prove that for every $k\ge3$ and every finite group $G$ there are infinitely many $v$ for which some Steiner design with $v$ points and block size $k$ has full automorphism group isomorphic to $G$. This proves Conjecture 2.8 of Babai (1981), which asks for one such design for each $k$ and $G$, in the stronger form stated by Kantor. The stronger form was known for $k=3$, by work of Mendelsohn and of Doyen and Kantor, and when $k$ or $k-1$ is a prime power, where it was announced by Babai and proved by Kantor.

At each order $v$ that we construct there are at least $\exp(cv^2)$ nonisomorphic designs with this property, where $c>0$ depends only on $k$ and $G$. The proof uses a decomposition theorem of Keevash to build designs on which $G$ acts, and then changes local coordinates at random to rule out every other automorphism. It gives no explicit orders.

## What is new

- **Theorem 1, the principal result.** For every $k\ge3$ and every finite group $G$, infinitely many orders $v$ have a Steiner design with $v$ points, block size $k$ and full automorphism group isomorphic to $G$. The orders include $v=f+mh$ for every sufficiently large $m\equiv1$ modulo $L(L-1)$, where the integers $f,h,L$ depend only on $k$ and $G$. The group fixes a subdesign of order $f$ pointwise and acts freely on the other points.
- **Corollary 6.** At each of these orders there are at least $\exp(cv^2)$ such designs up to isomorphism.
- **Lemma 2, a completion lemma that may be useful elsewhere.** Take all labelled pairs over a finite perfect group and delete some, with boundedly many damaged partners at each index. If two divisibility conditions hold and there are enough indices, the rest splits into labelled $k$-cliques. The lemma is derived from Keevash's theorem.

Not new: the case $k=3$, due to [Mendelsohn](https://doi.org/10.1016/0097-3165(78)90072-9), and by [Doyen and Kantor](https://doi.org/10.5802/alco.240) at every sufficiently large admissible order; the case where $k$ or $k-1$ is a prime power, announced by [Babai](https://doi.org/10.1017/CBO9780511662157.003) and proved by [Kantor](https://doi.org/10.1016/j.disc.2019.01.030). The smallest $k$ outside these cases is 15. We found no earlier or competing proof in the sources searched up to 1 January 2027. The [search log](audit/P1-SEARCH-LOG.md) lists them, and those we did not search.

## What the theorem does not say

- It gives no explicit order, and it does not reach every admissible order.
- It rests on Theorem 3.1 of [Keevash's preprint](https://arxiv.org/abs/1802.05900), version 1. We have not checked the proof of that theorem.
- Block size 2 is excluded. There the only design is the set of all pairs, and its group is the full symmetric group.

## Formal verification

Lean 4 proofs are being written and are not part of this candidate.

## Paper

`make paper` builds [`paper/main.pdf`](paper/main.pdf) from [`paper/main.tex`](paper/main.tex). [VERIFICATION.md](VERIFICATION.md) gives the recorded hash.

## Citation

There is no citable version yet. See the [citation metadata](CITATION.cff) and the [correction policy](CORRECTIONS.md).

## License

GPL-3.0-only; see [LICENSE](LICENSE).
