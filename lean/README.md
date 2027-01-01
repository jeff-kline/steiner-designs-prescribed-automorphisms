# Lean 4 files

Work in progress. **Theorem 1 is not proved in Lean.** The proof is split into an existence half and a rigidity half. `Steiner/Definitions.lean` states both as propositions, and a statement there is a target, not a result.

| Declaration | Paper | State |
|---|---|---|
| `babai_of_halves` | Theorem 1, first sentence | proved, assuming both halves and ordinary Steiner designs at infinitely many orders |
| `completion_of_keevash` | Lemma 2 | proved, assuming `KeevashInput` |
| `inLattice_of_dvd` | Lemma 2, integral lattice | proved with no assumption |
| `path_translation` | Lemma 5, last step | proved with no assumption |
| `centralizer_equivariant` | equation (1), the nontrivial inclusion | proved with no assumption |
| `card_fixed_le` | fixed-point bound, Section 5 | proved with no assumption |
| `Ansatz.design`, `Ansatz.action_mem_aut` | Section 5: every choice of coordinates gives a Steiner design on which `G` acts | proved with no assumption |
| `card_tests_le`, `exists_independent`, `card_hit_le`, `card_conj_le` | tools for the two probability bounds | proved with no assumption |
| `Ansatz.card_badTest_le`, `Ansatz.card_conjTest_le`, `Ansatz.mem_of_few` | the three ranges of Section 5 | proved with no assumption |
| `seed_of_frames` | Lemma 4 | reduced to `CompletionStatement` and `Frames`; `Frames`, the partial seed, is open |
| `filling_of_keevash` | Lemma 5 | `FillingStatement` proved, assuming `KeevashInput` |
| `outer_of_keevash` | the observation after Lemma 2 | `OuterStatement` proved, assuming `KeevashInput` for every block size |
| `rigidity` | Section 5, for k ≥ 3 | `RigidityStatement` proved with no assumption |

`KeevashInput` is the consequence of Theorem 3.1 in Keevash's "The existence of designs II" that the paper uses. The paper checks the hypotheses of that theorem. Lean takes the consequence as an assumption. Corollary 6 and the explicit progression of orders in Theorem 1 are not stated in Lean.

The files in `GBRD/` are copied unchanged from [generalized-bhaskar-rao-designs-large-groups](https://github.com/jeff-kline/generalized-bhaskar-rao-designs-large-groups), version 1.1.0. Lean and Mathlib are pinned at v4.36.0.
