# Lean 4 files

Work in progress. **Theorem 1 is not proved in Lean.** The proof is split into an existence half and a rigidity half. `Steiner/Definitions.lean` states both as propositions, and a statement there is a target, not a result.

| Declaration | Paper | State |
|---|---|---|
| `babai_of_halves` | Theorem 1, first sentence | proved, assuming both halves and ordinary Steiner designs at infinitely many orders |
| `completion_of_keevash` | Lemma 2 | proved, assuming `KeevashInput` |
| `inLattice_of_dvd` | Lemma 2, integral lattice | proved with no assumption |
| `path_translation` | Lemma 5, last step | proved with no assumption |
| `centralizer_equivariant` | equation (1), the nontrivial inclusion | proved with no assumption |
| `SeedStatement` | Lemma 4, existence | open |
| `FillingStatement` | Lemma 5, existence | open |
| `outer_of_keevash` | the observation after Lemma 2 | `OuterStatement` proved, assuming `KeevashInput` for every block size |
| `RigidityStatement` | Section 5 | open |

`KeevashInput` is the consequence of Theorem 3.1 in Keevash's "The existence of designs II" that the paper uses. The paper checks the hypotheses of that theorem. Lean takes the consequence as an assumption. Corollary 6 and the explicit progression of orders in Theorem 1 are not stated in Lean.

The files in `GBRD/` are copied unchanged from [generalized-bhaskar-rao-designs-large-groups](https://github.com/jeff-kline/generalized-bhaskar-rao-designs-large-groups), version 1.1.0. Lean and Mathlib are pinned at v4.36.0.
