# Lean 4 files

`Steiner.full_of_keevash` proves Theorem 1 and Corollary 6 of the paper for every k ≥ 3: the orders v = f + mh for every sufficiently large m ≡ 1 mod L(L − 1), the action that fixes a subdesign of order f pointwise and is free elsewhere, and at least exp(cv²) pairwise nonisomorphic designs at each of these orders. **It assumes `KeevashInput` at every block size from 3 on.** That is the consequence of Keevash's theorem that the paper uses, and it is not proved here. Every other step is proved, and every declaration listed in `SteinerAudit.lean` uses only the axioms propext, Classical.choice and Quot.sound.

The statements are in `Steiner/Definitions.lean` and `Steiner/FullStatement.lean`, and the theorems are in `Steiner/Main.lean` and `Steiner/Full.lean`.

| Declaration | Paper | State |
|---|---|---|
| `full_of_keevash` | Theorem 1 and Corollary 6 | proved, assuming `KeevashInput` for every block size |
| `babai_of_keevash` | Theorem 1, first sentence | proved, assuming `KeevashInput` for every block size |
| `babai_one` | Conjecture 2.8 as Babai states it, one design for each group | proved, assuming `KeevashInput` for every block size |
| `completion_of_keevash` | Lemma 2 | proved, assuming `KeevashInput` |
| `inLattice_of_dvd` | Lemma 2, integral lattice | proved with no assumption |
| `path_translation` | Lemma 5, last step | proved with no assumption |
| `centralizer_equivariant` | equation (1), the nontrivial inclusion | proved with no assumption |
| `card_fixed_le` | fixed-point bound, Section 5 | proved with no assumption |
| `Ansatz.design`, `Ansatz.action_mem_aut` | Section 5: every choice of coordinates gives a Steiner design on which `G` acts | proved with no assumption |
| `card_tests_le`, `exists_independent`, `card_hit_le`, `card_conj_le` | tools for the two probability bounds | proved with no assumption |
| `Ansatz.card_badTest_le`, `Ansatz.card_conjTest_le`, `Ansatz.mem_of_few` | the three ranges of Section 5 | proved with no assumption |
| `seed_of_keevash` | Lemma 4 | `SeedStatement` proved, assuming `KeevashInput` |
| `frames` | Lemma 4, the partial seed | proved with no assumption |
| `filling_of_keevash` | Lemma 5 | `FillingStatement` proved, assuming `KeevashInput` |
| `outer_of_keevash` | the observation after Lemma 2 | `OuterStatement` proved, assuming `KeevashInput` for every block size |
| `rigidity` | Section 5, for k ≥ 3 | `RigidityStatement` proved with no assumption |

`KeevashInput` is the consequence of Theorem 3.1 in Keevash's "The existence of designs II" that the paper uses. The paper checks the hypotheses of that theorem. Lean takes the consequence as an assumption, so that check is not formalized.

The Lean proof of Corollary 6 counts differently from the paper. In each outer block it changes one cluster by a right translation, where the paper counts all coordinate changes up to the symmetries of the pattern. Both give the stated bound.

The files in `GBRD/` are copied unchanged from [generalized-bhaskar-rao-designs-large-groups](https://github.com/jeff-kline/generalized-bhaskar-rao-designs-large-groups), version 1.1.0. Lean and Mathlib are pinned at v4.36.0.
