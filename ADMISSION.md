# Admission record

**Current verdict: ADMITTED.** Version 1.0.0, 1 January 2027 (UTC). Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority, and it is not peer review.

The author made the repository public on 1 January 2027, before any tag or DOI.

| Gate | State | Evidence |
|---|---|---|
| P1 priority | pass | [audit/P1-SEARCH-LOG.md](audit/P1-SEARCH-LOG.md): no earlier proof found in three searches on 1 January 2027, the day of the release |
| A1 claims and proofs | pass | [audit/README.md](audit/README.md): Theorem 1 and Corollary 6 formalized in Lean 4 from one consequence of Keevash's theorem; a cold AI review of what Lean does not check found no gap. No independent human expert has examined the proof |
| R1 reproduction | pass | [VERIFICATION.md](VERIFICATION.md): the paper builds from source, and the Lean files build on GitHub. Run [53161200292](https://github.com/jeff-kline/steiner-designs-prescribed-automorphisms/actions/runs/53161200292) built the same Lean files on `main` before the tag |

On 1 January 2027 the author approved the title, abstract and introduction and directed the public switch, the tag and the release.

**Publication.**
- GitHub published v1.0.0 on 1 January 2027 at 16:44 UTC. The annotated tag `v1.0.0` (tag object 62ab45e) points to commit 7788ff6ca59f34657ad43838a06dd144a83ca93d. [Release](https://github.com/jeff-kline/steiner-designs-prescribed-automorphisms/releases/tag/v1.0.0)
- Zenodo record 25871806: version DOI [10.5281/zenodo.25871806](https://doi.org/10.5281/zenodo.25871806), all versions [10.5281/zenodo.25871805](https://doi.org/10.5281/zenodo.25871805). Title, creator, version, date and license match. DataCite registered the version DOI at 16:44 UTC.
- The Zenodo file `jeff-kline/steiner-designs-prescribed-automorphisms-v1.0.0.zip` (465756 bytes, MD5 31a72e963f15030792e6d65dcb81a962, SHA-256 d6f87ff1de7e5497f63fec6b077754c56de82a396fef202565216c72c6127bad) is byte-identical to the GitHub `zipball/v1.0.0`, downloaded after the release.
- `make verify` and `make paper` pass on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one. The Lean files were not rebuilt from the archive.
- Site entry: published on 1 January 2027 at [jeff-kline.github.io](https://jeff-kline.github.io/) (commit 6b90508).
- Hexagon deposit: [hexagon:2701.00811v1](https://hexagonmath.org/abs/2701.00811), submitted by the author on 1 January 2027 at 17:07 UTC and published at 17:28 UTC, CC BY 4.0, subject math.CO with cross-list math.GR, MSC 05B05, 20B25, 05E18. Hexagon compiled it from the two `.tex` files in `paper/` at commit 8241937, unchanged. Hexagon's source download is byte-identical to the upload, and its text is identical to the living PDF apart from Hexagon's identifier stamp.

**Obstacle.** Kantor (2022) names it: no method was known for recovering a geometry from the design when neither $k$ nor $k-1$ is a prime power. The proof does not recover one.

**Reach.** The completion lemma (Lemma 2) is stated for any finite perfect group. No second application has been checked, and none is claimed.
