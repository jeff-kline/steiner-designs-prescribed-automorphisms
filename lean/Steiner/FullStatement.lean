-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Assembly

/-! # The progression, prescribed action and count in Theorem 1 and Corollary 6 -/

@[expose] public section
namespace Steiner

/-- The pairs in S span blocks contained in S. Every automorphism fixes S pointwise,
and only the identity fixes any specified point outside S. -/
def Design.FixedFree {V : Type} {k : ℕ} (D : Design V k) (S : Finset V) : Prop :=
  (∀ B ∈ D.blocks, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∈ B → y ∈ B → B ⊆ S) ∧
  (∀ σ ∈ D.aut, ∀ x ∈ S, σ x = x) ∧
  (∀ σ ∈ D.aut, ∀ x ∉ S, σ x = x → σ = 1)

/-- A family of pairwise nonisomorphic designs on v points. Isomorphisms may use
arbitrary point permutations, with no restriction on the group or fixed subset. -/
def ManyDesigns (k f v : ℕ) (G : Type) [Group G] (c : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (S : Finset V) (C : Finset (Design V k)),
    Fintype.card V = v ∧ S.card = f ∧ Real.exp (c * (v : ℝ)^2) ≤ C.card ∧
    (∀ D ∈ C, Nonempty (D.aut ≃* G) ∧ D.FixedFree S) ∧
    ∀ D ∈ C, ∀ E ∈ C, ∀ σ : Equiv.Perm V, D.transport σ = E → D = E

/-- Theorem 1 and Corollary 6 together. All parameters precede the choice of m. -/
def FullStatement (k : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ∃ (f h L : ℕ) (c : ℝ) (m₀ : ℕ), k ≤ f ∧ k ≤ h ∧ k ≤ L ∧ 0 < c ∧
      ∀ m ≥ m₀, m ≡ 1 [MOD L * (L - 1)] → ManyDesigns k f (f + m * h) G c

end Steiner
end
