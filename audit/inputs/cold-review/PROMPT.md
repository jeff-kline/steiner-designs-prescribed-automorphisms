You are a cold examiner of a mathematical proof. You took no part in writing it. Work only from this folder; do not open other project folders, notes or memory. No web search, no numerical work, no subagents, no Lean builds. This is a focused review on a limited budget: one pass, and no second rewrite of the report.

Background. packet/paper.pdf (source main.tex, core.tex) claims a proof of a conjecture of Babai. A Lean proof of the first sentence of Theorem 1 has been compiled from one assumption, `KeevashInput` in packet/Definitions.lean; the final theorem is in packet/Main.lean. Take it as given that Lean checked every step between that assumption and that theorem. Your job is what Lean does not check. Try to break it; do not assume it is right.

In order of importance:

1. The external input. Does Theorem 3.1 of packet/keevash-1802.05900v1.pdf (p. 18; definitions on pp. 10-18) imply `KeevashInput` exactly as written, for every k >= 3, every finite group P and every damage bound? Check the encoding of labelled cliques, integer lattice membership, elementarity, regularity, extendability near deleted pairs, and the order in which constants are chosen. Compare with Section 2 of the paper. Look for a case where `KeevashInput` is false. You need not check Keevash's own proof.
2. The Lean statement. Do `Design`, `Design.aut` and `BabaiStatement` in Definitions.lean, and the theorems in Main.lean, say what the paper claims? Could any of them hold for a trivial reason?
3. What only the paper proves: the explicit progression of orders and the description of the action in Theorem 1, and Corollary 6 (at least exp(cv^2) nonisomorphic designs).
4. One quick read of Sections 3 to 5 and the introduction, for a step that is wrong or unclear as written.

Write REPORT.md in this folder, at most two pages. For each of the four items give one verdict: VERIFIED, GAP (quote the exact step and say what is missing) or ERROR (give the counterexample or contradiction). Before reporting a GAP or ERROR, recheck it once against the text. Keep wording problems separate from mathematical ones, and list what you did not check. If you find no gap, say that and nothing stronger.
