-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-!
# Generalized Bhaskar Rao designs: definitions

Definitions for *The generalized Hall-Paige conjecture and Bhaskar Rao designs over large finite
groups*. Section and theorem numbers are those of `paper/main.pdf`. Points are `Fin v`, with
their natural order; the group `G` is written multiplicatively.
-/

@[expose] public section

namespace GBRD

/-- A signed block (Section 2): a `k`-subset of the points with potentials in `G`, up to common
right translation. The representative is normalized: the potential is `1` off the support and at
the least point of the support. -/
structure SBlock (k v : ℕ) (G : Type) [Group G] where
  /-- The support of the block. -/
  supp : Finset (Fin v)
  card_supp : supp.card = k
  /-- The normalized potentials. -/
  pot : Fin v → G
  pot_off : ∀ i, i ∉ supp → pot i = 1
  pot_min : ∀ i ∈ supp, (∀ j ∈ supp, i ≤ j) → pot i = 1

variable {k v : ℕ} {G : Type} [Group G]

theorem SBlock.toPair_injective :
    Function.Injective (fun b : SBlock k v G => (b.supp, b.pot)) := by
  rintro ⟨s, _, _, _, _⟩ ⟨s', _, _, _, _⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

noncomputable instance : DecidableEq (SBlock k v G) := Classical.decEq _

noncomputable instance [Fintype G] : Fintype (SBlock k v G) :=
  Fintype.ofInjective _ SBlock.toPair_injective

/-- Every choice of potentials on a `k`-set has exactly one normal form with the same quotients
(Section 2). -/
theorem normalize (S : Finset (Fin v)) (hS : S.card = k) (g : Fin v → G) :
    ∃! b : SBlock k v G, b.supp = S ∧
      ∀ i ∈ S, ∀ j ∈ S, b.pot i * (b.pot j)⁻¹ = g i * (g j)⁻¹ := by
  let p : Fin v → G := fun i => if h : i ∈ S then g i * (g (S.min' ⟨i, h⟩))⁻¹ else 1
  have hp : ∀ i (h : i ∈ S), p i = g i * (g (S.min' ⟨i, h⟩))⁻¹ := fun i h => dite_eq_left h
  have hoff : ∀ i, i ∉ S → p i = 1 := fun i h => dite_eq_right h
  have hmin : ∀ i ∈ S, (∀ j ∈ S, i ≤ j) → p i = 1 := by
    intro i hi h
    have hm : S.min' ⟨i, hi⟩ = i := le_antisymm (S.min'_le i hi) (S.le_min' _ _ h)
    rw [hp i hi, hm, mul_inv_cancel]
  have hq : ∀ i ∈ S, ∀ j ∈ S, p i * (p j)⁻¹ = g i * (g j)⁻¹ := by
    intro i hi j hj
    rw [hp i hi, hp j hj]
    group
  refine ⟨⟨S, hS, p, hoff, hmin⟩, ⟨rfl, hq⟩, ?_⟩
  rintro b ⟨hs, hb⟩
  apply SBlock.toPair_injective
  refine Prod.ext hs (funext fun i => ?_)
  change b.pot i = p i
  by_cases hi : i ∈ S
  · have hm : S.min' ⟨i, hi⟩ ∈ S := S.min'_mem _
    have h1 : b.pot (S.min' ⟨i, hi⟩) = 1 :=
      b.pot_min _ (by rw [hs]; exact hm) (fun j hj => S.min'_le j (by rwa [hs] at hj))
    have h2 := hb i hi _ hm
    rw [h1, inv_one, mul_one] at h2
    rw [h2, hp i hi]
  · rw [hoff i hi, b.pot_off i (by rwa [hs])]

/-- The block `b` uses the tag `(ij, x)` (Section 2). Only read for `i < j`. -/
def SBlock.Uses (b : SBlock k v G) (i j : Fin v) (x : G) : Prop :=
  i ∈ b.supp ∧ j ∈ b.supp ∧ b.pot i * (b.pot j)⁻¹ = x

noncomputable instance (b : SBlock k v G) (i j : Fin v) (x : G) : Decidable (b.Uses i j x) :=
  Classical.propDecidable _

/-- A design of multiplicity `t`, repeated blocks allowed: `μ b` copies of each signed block,
and every tag is used `t` times (Section 2). -/
def IsDesign [Fintype G] (μ : SBlock k v G → ℕ) (t : ℕ) : Prop :=
  ∀ i j : Fin v, i < j → ∀ x : G,
    ∑ b ∈ Finset.univ.filter (fun b : SBlock k v G => b.Uses i j x), μ b = t

/-- A simple design of multiplicity `t`: no signed block occurs twice (Section 2). -/
def IsSimpleDesign (B : Finset (SBlock k v G)) (t : ℕ) : Prop :=
  ∀ i j : Fin v, i < j → ∀ x : G, (B.filter (fun b => b.Uses i j x)).card = t

/-- An integer combination of signed blocks that covers every tag `t` times. -/
def IsIntDesign [Fintype G] (c : SBlock k v G → ℤ) (t : ℤ) : Prop :=
  ∀ i j : Fin v, i < j → ∀ x : G,
    ∑ b ∈ Finset.univ.filter (fun b : SBlock k v G => b.Uses i j x), c b = t

/-- Admissible multiplicities: conditions (1) and (2) of Section 2, for a group of order `n`. -/
def Admissible (k v n t : ℕ) : Prop :=
  (k - 1) ∣ n * t * (v - 1) ∧ k.choose 2 ∣ n * t * v.choose 2 ∧
    (Odd k → n % 4 = 2 → Odd t → v % 4 = 0 ∨ v % 4 = 1)

/-- The number `P` of signed blocks through a tag (Section 2). -/
def P (k v n : ℕ) : ℕ := (v - 2).choose (k - 2) * n ^ (k - 2)

/-- Compatibility of nonnegative integer demands on the full family of supports
(Section 4, first paragraph). The pair totals are an integer combination of the incidence
vectors of the `k`-sets, and the sums of the demanded labels in the abelianization are a sum of
gradients on the `k`-sets. Only `y i j` with `i < j` is read. -/
def Compatible (k : ℕ) {v : ℕ} {G : Type} [Group G] [Fintype G]
    (y : Fin v → Fin v → G → ℕ) : Prop :=
  (∃ c : Finset (Fin v) → ℤ, ∀ i j : Fin v, i < j →
      (∑ x : G, (y i j x : ℤ)) =
        ∑ S ∈ (Finset.univ.powersetCard k).filter (fun S => i ∈ S ∧ j ∈ S), c S) ∧
  (∃ a : Finset (Fin v) → Fin v → Additive (Group.Abelianization G), ∀ i j : Fin v, i < j →
      (∑ x : G, y i j x • Additive.ofMul (Group.Abelianization.of x)) =
        ∑ S ∈ (Finset.univ.powersetCard k).filter (fun S => i ∈ S ∧ j ∈ S), (a S i - a S j))

/-- The statement of the paper's Theorem 9 (completion with nonconstant demands), for block size
`k`. It is not proved in this formalization; theorems that need it take it as a hypothesis. -/
def Realization (k : ℕ) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 / 2 → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G], n₀ ≤ Fintype.card G →
    ∀ v : ℕ, k < v →
    ∀ (r : ℝ) (y : Fin v → Fin v → G → ℕ) (V : Finset (SBlock k v G)),
      1 ≤ r → r ≤ (P k v (Fintype.card G) : ℝ) / 2 →
      Compatible k y →
      (∀ i j : Fin v, i < j →
        ∑ x : G, |(y i j x : ℝ) - r| ≤ η * (Fintype.card G : ℝ) * r) →
      (∀ i j : Fin v, i < j → ∀ x : G, (y i j x : ℝ) ≤ (1 + η) * r) →
      (∀ i j : Fin v, i < j →
        ((V.filter (fun b => i ∈ b.supp ∧ j ∈ b.supp)).card : ℝ)
          ≤ η * (Fintype.card G : ℝ) * (P k v (Fintype.card G) : ℝ)) →
      (∀ i j : Fin v, i < j → ∀ x : G, 0 < y i j x →
        ((V.filter (fun b => b.Uses i j x)).card : ℝ) + (y i j x : ℝ)
          ≤ (1 - β) * (P k v (Fintype.card G) : ℝ)) →
      ∃ B : Finset (SBlock k v G), Disjoint B V ∧
        ∀ i j : Fin v, i < j → ∀ x : G, (B.filter (fun b => b.Uses i j x)).card = y i j x

/-- Simple designs over each fixed group for all large `v` (the simple-design conclusion of Section 7 for large
`v`). It is not proved in this formalization; theorems that need it take it as a hypothesis. -/
def BoundedGroups (k : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ∃ v₀ : ℕ, ∀ v : ℕ, v₀ ≤ v → k < v →
    ∀ t : ℕ, Admissible k v (Fintype.card G) t → t ≤ P k v (Fintype.card G) →
      ∃ B : Finset (SBlock k v G), IsSimpleDesign B t

end GBRD

end
