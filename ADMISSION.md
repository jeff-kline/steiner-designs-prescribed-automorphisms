# Admission record

Current verdict: version 1.0.0 is a release candidate and is not yet admitted. Admission is a release decision, not peer review or a certificate of correctness.

The author made the repository public on 1 January 2027, before any tag or DOI.

| Gate | State on 1 January 2027 | Open |
|---|---|---|
| P1, prior work | searched three times on 1 January 2027; no earlier proof found ([log](audit/P1-SEARCH-LOG.md)) | repeat within 7 days before a tag |
| A1, claims | Theorem 1 and Corollary 6 formalized in Lean 4 from one consequence of Keevash's theorem; cold AI review of what Lean does not check, no gap found ([record](audit/README.md)) | none for the release; the author approved the title, abstract and introduction on 1 January 2027. No independent human expert has examined the proof |
| R1, release | paper builds from source; Lean files build in CI; manifest recorded | tag, archive, DOI |

**Obstacle.** Kantor (2022) names it: no method was known for recovering a geometry from the design when neither $k$ nor $k-1$ is a prime power. The proof does not recover one.

**Reach.** The completion lemma (Lemma 2) is stated for any finite perfect group. No second application has been checked, and none is claimed.
