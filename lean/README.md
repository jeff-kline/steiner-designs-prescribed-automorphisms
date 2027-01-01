# Lean 4 files

`Steiner.babai_of_keevash` proves the first sentence of Theorem 1: for every k ≥ 3, every finite group is the full automorphism group of a Steiner 2-(v, k, 1) design for infinitely many v. **It assumes `KeevashInput` at every block size.** That is the one result quoted from the literature, and it is not proved here. Every other step is proved, and every declaration audited in `SteinerAudit.lean` uses only the axioms propext, Classical.choice and Quot.sound.

The statements are in `Steiner/Definitions.lean` and the final theorem is in `Steiner/Main.lean`.

| Declaration | Paper | State |
|---|---|---|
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

`KeevashInput` is the consequence of Theorem 3.1 in Keevash's "The existence of designs II" that the paper uses. The paper checks the hypotheses of that theorem. Lean takes the consequence as an assumption, so that check is not formalized. Corollary 6 (the number of designs) and the explicit progression of orders in Theorem 1 are not stated in Lean.

The files in `GBRD/` are copied unchanged from [generalized-bhaskar-rao-designs-large-groups](https://github.com/jeff-kline/generalized-bhaskar-rao-designs-large-groups), version 1.1.0. Lean and Mathlib are pinned at v4.36.0.
