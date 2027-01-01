-- SPDX-License-Identifier: GPL-3.0-only
module

public import GBRD.Definitions
public import GBRD.Core
public import GBRD.Necessity

/-!
# The integral theorem

An integer combination of signed blocks covers every tag `t` times if and only if `t` is
admissible. Sufficiency works in the quotient of the integer functions on tags by the span of the
blocks, where `GBRD.Core.Vanishing.total` applies.
-/

@[expose] public section

open scoped Classical

namespace GBRD

open Finset

variable {k v t : ℕ} {G : Type} [Group G] [Fintype G]

/-- The tags used by a block, as an integer function. Only entries with `i < j` are nonzero. -/
noncomputable def blockVec (b : SBlock k v G) : Fin v × Fin v × G → ℤ :=
  fun p => if p.1 < p.2.1 ∧ b.Uses p.1 p.2.1 p.2.2 then 1 else 0

/-- The constant target `t` on the tags. -/
noncomputable def targetVec (v : ℕ) (G : Type) (t : ℤ) : Fin v × Fin v × G → ℤ :=
  fun p => if p.1 < p.2.1 then t else 0

theorem isIntDesign_iff_sum (c : SBlock k v G → ℤ) (t : ℤ) :
    IsIntDesign c t ↔ ∑ b, c b • blockVec b = targetVec v G t := by
  have e : ∀ i j : Fin v, i < j → ∀ x : G, (∑ b, c b • blockVec b) (i, j, x)
      = ∑ b ∈ univ.filter (fun b : SBlock k v G => b.Uses i j x), c b := by
    intro i j hij x
    rw [Finset.sum_apply, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b.Uses i j x <;> simp [blockVec, hij, hb]
  constructor
  · intro h
    funext ⟨i, j, x⟩
    by_cases hij : i < j
    · rw [e i j hij x, h i j hij x]
      simp [targetVec, hij]
    · rw [Finset.sum_apply]
      simp [targetVec, blockVec, hij]
  · intro h i j hij x
    rw [← e i j hij x, h]
    simp [targetVec, hij]

/-- The span of the signed blocks. -/
noncomputable def blockSpan (k v : ℕ) (G : Type) [Group G] :
    Submodule ℤ (Fin v × Fin v × G → ℤ) :=
  Submodule.span ℤ (Set.range (blockVec (k := k) (v := v) (G := G)))

/-- The class of a tag modulo the span of the blocks, for `i < j`. -/
noncomputable def tagClass (k : ℕ) (i j : Fin v) (x : G) :
    (Fin v × Fin v × G → ℤ) ⧸ blockSpan k v G :=
  (blockSpan k v G).mkQ (Pi.single (i, j, x) 1)

/-- The class of a tag in either orientation. -/
noncomputable def orientedClass (k : ℕ) (i j : Fin v) (x : G) :
    (Fin v × Fin v × G → ℤ) ⧸ blockSpan k v G :=
  if i < j then tagClass k i j x else if j < i then tagClass k j i x⁻¹ else 0

theorem mkQ_expand (f : Fin v × Fin v × G → ℤ) :
    (blockSpan k v G).mkQ f = ∑ i, ∑ j, ∑ x, f (i, j, x) • tagClass k i j x := by
  have h : f = ∑ p, f p • (Pi.single p 1 : Fin v × Fin v × G → ℤ) := by
    funext q
    rw [Finset.sum_apply, sum_eq_single q]
    · simp
    · intro p _ hp
      simp [hp.symm]
    · simp
  conv_lhs => rw [h]
  rw [map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  rw [map_smul]
  rfl

theorem pairSum_univ_form {Q : Type*} [AddCommGroup Q] (S : Finset (Fin v))
    (F : Fin v → Fin v → Q) :
    Core.pairSum S F = ∑ i, ∑ j, if i ∈ S ∧ j ∈ S ∧ i < j then F i j else 0 := by
  unfold Core.pairSum
  rw [← sum_subset (subset_univ S) (fun i _ hi => sum_eq_zero fun j _ => by simp [hi])]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [hj])]
  refine sum_congr rfl fun j hj => ?_
  simp [hi, hj]

omit [Fintype G] in
theorem mkQ_blockVec (b : SBlock k v G) : (blockSpan k v G).mkQ (blockVec b) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨b, rfl⟩

/-- Every signed block vanishes in the quotient. -/
theorem vanishing_orientedClass :
    Core.Vanishing k (orientedClass (v := v) (G := G) k) where
  symm := by
    intro i j x hij
    unfold orientedClass
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, h.asymm]
    · simp [h, h.asymm]
  block := by
    intro S hS g
    obtain ⟨b, ⟨hb, hq⟩, -⟩ := normalize S hS g
    rw [← mkQ_blockVec b, mkQ_expand, pairSum_univ_form]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i ∈ S ∧ j ∈ S ∧ i < j
    · obtain ⟨hi, hj, hij⟩ := h
      rw [sum_eq_single (g i * (g j)⁻¹)]
      · simp [blockVec, SBlock.Uses, orientedClass, hb, hi, hj, hij, hq i hi j hj]
      · intro x _ hx
        have : ¬ b.Uses i j x := fun hu => hx (by rw [← hu.2.2, hq i hi j hj])
        simp [blockVec, this]
      · simp
    · have hz : ∀ x, blockVec b (i, j, x) = 0 := by
        intro x
        have : ¬ (i < j ∧ b.Uses i j x) := fun hu =>
          h ⟨hb ▸ hu.2.1, hb ▸ hu.2.2.1, hu.1⟩
        simp only [blockVec, this, ↓reduceIte]
      simp [h, hz]

theorem mkQ_targetVec (t : ℕ) : (blockSpan k v G).mkQ (targetVec v G (t : ℤ))
    = t • Core.pairSum univ (fun i j => ∑ x, orientedClass (v := v) (G := G) k i j x) := by
  rw [mkQ_expand, pairSum_univ_form, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [mem_univ, hij, and_self, ↓reduceIte, targetVec, orientedClass]
    rw [smul_sum]
    exact sum_congr rfl fun x _ => natCast_zsmul _ t
  · simp [targetVec, hij]

/-- **Integral theorem**, sufficiency. -/
theorem exists_isIntDesign (hk : 3 ≤ k) (hv : k < v) (h : Admissible k v (Fintype.card G) t) :
    ∃ c : SBlock k v G → ℤ, IsIntDesign c (t : ℤ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hz : (blockSpan k v G).mkQ (targetVec v G (t : ℤ)) = 0 := by
    rw [mkQ_targetVec]
    exact vanishing_orientedClass.total hk (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; exact h1) (by rw [Fintype.card_fin]; exact h2)
      (by rw [Fintype.card_fin]; exact h3)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
  exact ⟨c, (isIntDesign_iff_sum c t).mpr hc⟩

/-- An integer combination of signed blocks covers every tag exactly `t` times if and only if
`t` is admissible. -/
theorem integral_theorem (hk : 3 ≤ k) (hv : k < v) :
    (∃ c : SBlock k v G → ℤ, IsIntDesign c (t : ℤ))
      ↔ Admissible k v (Fintype.card G) t :=
  ⟨fun ⟨c, hc⟩ => admissible_of_isIntDesign hk hv c hc, exists_isIntDesign hk hv⟩

end GBRD

end
