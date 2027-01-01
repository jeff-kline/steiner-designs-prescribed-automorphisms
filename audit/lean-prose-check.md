# Check of the Lean statements against the paper

1 January 2027. By a fresh session of Claude (Sonnet), started by the Claude session that assembled this release and given only this repository. It read the statements and the text about Lean. It did not build the files or check proofs.

Verdict: PASS after corrections. The formal statements match the paper. Six corrections to wording and records were needed, and all were made by the session that assembled the release. The corrected sentences have not been checked again.

| Question | Verdict |
|---|---|
| Does `FullStatement` say what Theorem 1 and Corollary 6 say, and can it hold for a trivial reason? | It does. No trivial way was found. |
| Are the rows of the README table right, including the exception for Lemma 5? | Yes |
| Is `KeevashInput` described faithfully in the paper and the README? | Yes |
| Is every sentence about Lean true of the source? | Six corrections, below |

What it found, and what was done:

1. The axiom report was cited before the file had been added. Added from the CI run.
2. The paper said that AI reviews had compared the formal statements with it, but no review had yet covered `FullStatement`. This check does.
3. "Section 5 is formalized with no hypothesis" left out what it starts from. The paper now says that the seed, the filling and the outer design are given.
4. A comment in `Definitions.lean` said that Lemma 2 "is to follow" from `KeevashInput`. It has been proved, and the comment now says so.
5. The manifest did not yet list the Lean files. Regenerated.
6. This folder's README still described the earlier state of the Lean files. Updated.
