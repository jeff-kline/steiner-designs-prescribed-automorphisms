-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-!
# Steiner designs with a prescribed automorphism group: definitions and target statements

The targets are `def ... : Prop`, so nothing here is claimed as proved. The proof splits into two
halves that meet only at `Seed` and `Filling`:

* `RigidityStatement` (Section 5 of the paper) assumes no published theorem;
* `SeedStatement` and `FillingStatement` (Sections 3 and 4) take `CompletionStatement` (Lemma 2),
  which in turn is to follow from `KeevashInput`, the one result quoted from the literature.
-/

@[expose] public section

namespace Steiner

/-- A Steiner 2-design with block size `k` on the point set `V`. -/
structure Design (V : Type*) (k : ℕ) where
  /-- The blocks. -/
  blocks : Set (Finset V)
  card_eq : ∀ B ∈ blocks, B.card = k
  existsUnique_block : ∀ x y : V, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- The full automorphism group: all permutations of the points that preserve the blocks. -/
def Design.aut {V : Type*} {k : ℕ} (D : Design V k) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ B : Finset V, B.map σ.toEmbedding ∈ D.blocks ↔ B ∈ D.blocks}
  one_mem' := fun B => by
    have h : B.map (1 : Equiv.Perm V).toEmbedding = B := Finset.map_refl
    rw [h]
  mul_mem' := fun {σ τ} hσ hτ B => by
    have h : B.map (σ * τ).toEmbedding = (B.map τ.toEmbedding).map σ.toEmbedding := by
      rw [Finset.map_map]; rfl
    rw [h, hσ, hτ]
  inv_mem' := fun {σ} hσ B => by
    have h : (B.map (σ⁻¹).toEmbedding).map σ.toEmbedding = B := by
      have e : (σ⁻¹).toEmbedding.trans σ.toEmbedding = Function.Embedding.refl V := by
        ext x; exact σ.apply_symm_apply x
      rw [Finset.map_map, e, Finset.map_refl]
    rw [← hσ, h]

/-- The first sentence of Theorem 1, for block size `k`. Babai's Conjecture 2.8 (1981, p. 8) asks
for one design for each group; the infinitely many orders are Kantor's stronger form. -/
def BabaiStatement (k : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : ℕ),
    ∃ v : ℕ, N ≤ v ∧ ∃ D : Design (Fin v) k, Nonempty (D.aut ≃* G)

/-! ### The interface between the two halves -/

/-- A transversal filling of `L` clusters, each a copy of `H` (Section 4). -/
structure Filling (L k : ℕ) (H : Type*) where
  /-- The blocks. -/
  blocks : Set (Finset (Fin L × H))
  card_eq : ∀ B ∈ blocks, B.card = k
  transversal : ∀ B ∈ blocks, ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x = y
  existsUnique_block : ∀ x y : Fin L × H, x.1 ≠ y.1 → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

/-- The permutation of the clusters that acts by `τ i` on cluster `i`. -/
def clusterwise {ι H : Type*} (τ : ι → Equiv.Perm H) : Equiv.Perm (ι × H) :=
  Equiv.prodShear (Equiv.refl ι) τ

/-- Lemma 5: the clusterwise automorphisms are exactly the simultaneous left translations. -/
def Filling.Rigid {L k : ℕ} {H : Type*} [Group H] (E : Filling L k H) : Prop :=
  ∀ τ : Fin L → Equiv.Perm H,
    (∀ B, B.map (clusterwise τ).toEmbedding ∈ E.blocks ↔ B ∈ E.blocks) ↔
      ∃ a : H, ∀ i x, τ i x = a * x

/-- Lemma 4: a design on `F ⊔ H` with a subdesign on `F`, on which `G` acts by fixing `F` and
by left multiplication on `H`. -/
structure Seed (k : ℕ) (F : Type*) {H : Type*} [Group H] (G : Subgroup H) where
  /-- The design. -/
  design : Design (F ⊕ H) k
  closed : ∀ B ∈ design.blocks, ∀ x y : F, x ≠ y → Sum.inl x ∈ B → Sum.inl y ∈ B →
    ∀ p ∈ B, ∃ z : F, p = Sum.inl z
  invariant : ∀ g ∈ G, Equiv.sumCongr (Equiv.refl F) (Equiv.mulLeft g) ∈ design.aut

/-- The action of `H` on the final point set: fix `F`, multiply on the left in every cluster. -/
def leftAction (F ι : Type*) (H : Type*) [Group H] : H →* Equiv.Perm (F ⊕ (ι × H)) where
  toFun g := Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (Equiv.refl ι) (Equiv.mulLeft g))
  map_one' := by ext p; rcases p with p | ⟨i, x⟩ <;> simp
  map_mul' a b := by ext p; rcases p with p | ⟨i, x⟩ <;> simp [mul_assoc]

/-- Section 5: a seed and a rigid filling give designs with full group exactly `G`. No published
theorem is assumed. -/
def RigidityStatement (k : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (G : Subgroup H) (F : Type) [Fintype F] (L : ℕ),
    k < Fintype.card H → 3 ≤ G.index → k ≤ L →
    Seed k F G → ∀ E : Filling L k H, E.Rigid →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Nonempty (Design (Fin m) L) →
      ∃ D : Design (F ⊕ (Fin m × H)) k, D.aut = G.map (leftAction F (Fin m) H)

/-! ### Labelled cliques and the existence half -/

section Tags

variable {P : Type*} [Group P] {n : ℕ}

/-- The tags of the labelled clique on `S` with labels `a`, each read in both directions. -/
def IsCliqueTag (S : Finset (Fin n)) (a : Fin n → P) (t : Fin n × Fin n × P) : Prop :=
  t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.1 ≠ t.2.1 ∧ t.2.2 = (a t.1)⁻¹ * a t.2.1

/-- A set of tags `[i,j;d]`, stored in both directions: `[i,j;d] = [j,i;d⁻¹]` and `i ≠ j`. -/
def IsTagSet (J : Set (Fin n × Fin n × P)) : Prop :=
  ∀ i j d, (i, j, d) ∈ J → i ≠ j ∧ (j, i, d⁻¹) ∈ J

/-- `J` is a disjoint union of labelled `k`-cliques. -/
def Partitions (k : ℕ) (J : Set (Fin n × Fin n × P)) : Prop :=
  ∃ C : Set (Set (Fin n × Fin n × P)),
    (∀ c ∈ C, ∃ (S : Finset (Fin n)) (a : Fin n → P), S.card = k ∧ c = {t | IsCliqueTag S a t}) ∧
    (∀ t ∈ J, ∃! c, c ∈ C ∧ t ∈ c) ∧ ∀ c ∈ C, c ⊆ J

/-- Every index has at most `Δ` partners at which some tag is missing. -/
def DamageAtMost (Δ : ℕ) (J : Set (Fin n × Fin n × P)) : Prop :=
  ∀ i : Fin n, Set.ncard {j | i ≠ j ∧ ∃ d, (i, j, d) ∉ J} ≤ Δ

open Classical in
/-- The indicator of a set of tags, with integer values. -/
noncomputable def ind (J : Set (Fin n × Fin n × P)) : Fin n × Fin n × P → ℤ :=
  fun t => if t ∈ J then 1 else 0

/-- `J` is an integer combination of labelled `k`-cliques. -/
def InLattice (k : ℕ) (J : Set (Fin n × Fin n × P)) : Prop :=
  ind J ∈ Submodule.span ℤ
    {f | ∃ (S : Finset (Fin n)) (a : Fin n → P), S.card = k ∧ f = ind {t | IsCliqueTag S a t}}

end Tags

/-- The consequence of Keevash's Theorem 3.1 that the paper uses: on many indices, a tag set with
bounded damage that lies in the clique lattice is a disjoint union of cliques. It holds for every
finite group `P`. The paper's proof of Lemma 2 checks its hypotheses (regularity and
extendability); Lean takes it as an assumption. -/
def KeevashInput (k : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Finite P] (Δ : ℕ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ J : Set (Fin n × Fin n × P), IsTagSet J → DamageAtMost Δ J → InLattice k J → Partitions k J

/-- Lemma 2: for a perfect group, divisibility suffices. `J` stores each tag twice. -/
def CompletionStatement (k : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], commutator P = ⊤ → ∀ Δ : ℕ,
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ J : Set (Fin n × Fin n × P), IsTagSet J → DamageAtMost Δ J →
      (∀ i, (k - 1) ∣ Set.ncard {t | t ∈ J ∧ t.1 = i}) → 2 * k.choose 2 ∣ J.ncard →
      Partitions k J

/-- Lemma 4, with the size conditions that Section 5 uses. -/
def SeedStatement (k : ℕ) : Prop :=
  ∀ (G₀ : Type) [Group G₀] [Finite G₀],
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (G : Subgroup H) (F : Type) (_ : Fintype F),
      Nonempty (G ≃* G₀) ∧ commutator H = ⊤ ∧ k < Fintype.card H ∧ 3 ≤ G.index ∧
        Nonempty (Seed k F G)

/-- Lemma 5, for some `L ≥ k`. -/
def FillingStatement (k : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    ∃ L : ℕ, k ≤ L ∧ ∃ E : Filling L k H, E.Rigid

/-- Ordinary Steiner designs at infinitely many orders, for each block size. This is a theorem of
Wilson; the paper derives it from Lemma 2 with the trivial group. -/
def OuterStatement : Prop :=
  ∀ L : ℕ, 3 ≤ L → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ Nonempty (Design (Fin m) L)

end Steiner

end
