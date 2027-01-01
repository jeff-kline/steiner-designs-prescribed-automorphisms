-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Seed
public import Steiner.Union

/-!
# Theorem 1, first sentence

The only hypothesis is `KeevashInput`, the consequence of Theorem 3.1 in Keevash's "The existence
of designs II" that the paper uses. It is needed at block size `k`, and at the block size `L ≥ k`
of the outer design, which the proof chooses; so it is assumed at every block size.
-/

@[expose] public section

namespace Steiner

/-- For every `k ≥ 3`, every finite group is the full automorphism group of a Steiner
2-`(v, k, 1)` design for infinitely many `v`. This is Babai's Conjecture 2.8 in the stronger form
stated by Kantor, assuming Keevash's theorem. -/
theorem babai_of_keevash (input : ∀ j, 3 ≤ j → KeevashInput j) {k : ℕ} (hk : 3 ≤ k) :
    BabaiStatement k :=
  babai_of_rigidity_keevash hk (rigidity hk) input

/-- Babai's own form: one design for each group. The bound `k < v` excludes the degenerate designs
with at most one block. -/
theorem babai_one (input : ∀ j, 3 ≤ j → KeevashInput j) {k : ℕ} (hk : 3 ≤ k)
    (G : Type) [Group G] [Finite G] :
    ∃ v : ℕ, k < v ∧ ∃ D : Design (Fin v) k, Nonempty (D.aut ≃* G) :=
  babai_of_keevash input hk G (k + 1)

end Steiner

end
