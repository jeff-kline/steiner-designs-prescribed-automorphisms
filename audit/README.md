# Review record

**No human expert has examined the proof.** Two AI systems, Codex and Claude, wrote the proof and the paper. The cold review below is by a separate session of Claude that took no part in the writing, and a second fresh session compared the Lean statements with the paper. All the other readings are by the two contributors.

| Reading | By | Covers | Result |
|---|---|---|---|
| [**Cold review**](COLD-REVIEW.md) | a fresh session of Claude (Opus 5.6), given only [these files](inputs/cold-review/PROMPT.md), the paper and Keevash's preprint | what Lean did not check at the time: the use of Keevash's theorem, the meaning of the Lean statements, the progression, the action and Corollary 6; one quick read of Sections 3 to 5 and the introduction | no gap found; six remarks on wording |
| [Challenge record](inputs/babai-2.8/CHECKS.md) | Codex, who wrote the proof | the whole argument | no open objection |
| Reading of the proof | Claude, who contributed ideas to it | Lemma 2 against Keevash's definitions and Theorem 3.1; Sections 3 to 5 by hand; the final text including Corollary 6 | no gap found |
| Reading of the title, abstract and introduction | Codex | the version of 1 January 2027 before the changes below | five findings, all accepted |
| Second reading of the abstract and introduction | Codex | the text after those changes | three findings, all accepted |
| [Use of Keevash's theorem](KEEVASH-INPUT-REVIEW.txt) | Codex | whether Theorem 3.1 of Keevash, as stated on p. 18, gives the form assumed in the Lean files | it does, for every finite group and every k ≥ 3; no exception found |
| [Lean statements against the paper](LEAN-STATEMENT-CHECK.md) | a fresh session of Claude (Sonnet), started by the session that assembled this release | the formal statements, and the sentences about Lean | the statements match; six corrections to wording and records, all made |
| [Note on the full Lean statement](FULL-STATEMENT-LEAN-NOTE.md) | Codex, who wrote those Lean files | how `full_of_keevash` proves the progression, the action and Corollary 6, and where the count differs from the paper | the paper's proof of Corollary 6 is kept |
| [Section 5 and its Lean proof](SECTION-5-LEAN-REVIEW.md) | Codex | the Lean proof of Section 5, written by Claude, against the paper | no change to the paper needed |

The five findings on the opening text, and what was done:

1. The title said "every block size", which includes size 2, where the claim is false. Title changed, and the README states the exclusion.
2. "Exclude all $v!$ permutations" ignored those that come from $G$, and "rigid pattern" ignored the pattern's own symmetries. Both reworded.
3. The outline of the rigidity argument did not say that the near case assumes an automorphism, nor that independence holds only after some choices are revealed. Rewritten in three cases.
4. The outline of the existence argument suggested that any partial design can be completed, and that $H$ acts on the seed. Rewritten with the bounded-damage condition and with $G$ acting.
5. "The first block size left open" claimed more than was checked. It now says that 15 is the smallest $k$ for which neither $k$ nor $k-1$ is a prime power.

The second reading found that the outline allowed single pairs to be omitted, where the lemma needs whole matchings; that "bounded below one" was unclear; and that the abstract credited Babai's announcement with infinitely many orders, which p. 8 of his article does not say. All three are corrected. The cold review read the corrected text once.

The cold review's remarks on wording, and what was done:

1. Lemma 2 assumes a perfect group, while the Lean assumption covers every finite group. The proof now says where perfectness is used.
2. The count holds for sufficiently large $m$. The introduction now says so. The abstract is unchanged, since the threshold on $m$ is ours to choose.
3. "Integers $f,h,L\ge k$" could be read as bounding $L$ alone. Reworded.
4. "Fails to preserve many of the clusters" was ambiguous. Reworded.
5. The letters $u$ and $d$ are reused between sections. Left as they are: each is defined where it is used.
6. The paper did not mention the Lean proof or the use of separate reviews. Both are now there. The progression, the action and Corollary 6, which the report says are outside the Lean theorem, were formalized after it was written.

The two Codex reviews of the Lean files concern the Lean files in `lean/`, which now prove Theorem 1 and Corollary 6 from that consequence of Keevash's theorem. When the reviews were written they proved the first sentence of Theorem 1. The reviews are kept as returned, and some name private working folders.

`inputs/babai-2.8/` holds Codex's final draft, its challenge record and the isolated statement, unchanged. Links in those files point to private working folders. `paper/core.tex` is Sections 2 to 5 of that draft with one label added.

**Not covered by any reading:** the proof of Keevash's Theorem 3.1.
