-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Model
public import Steiner.Toolkit

/-!
# The distribution of one coordinate change

`card_hit_le`: the image of a point is uniform, so it falls in a set `Z` for a fraction
`|Z| / |H|` of the choices. `card_conj_le`: a permutation that is not in `λ(G)` has at least two
conjugates under `C`, so a prescribed conjugate occurs for at most half of the choices.
-/

@[expose] public section

namespace Steiner

open Finset

variable {H : Type*} [Group H] [Fintype H] (G : Subgroup H)

noncomputable instance : Fintype (equivariant G) := Fintype.ofFinite _

/-- Right translations are equivariant. -/
def rightTranslation (d : H) : equivariant G :=
  ⟨Equiv.mulRight d, fun g _ x => by simp [mul_assoc]⟩

omit [Fintype H] in
theorem card_hit_eq (z w w' : H) :
    Nat.card {c : equivariant G // c.1 z = w} = Nat.card {c : equivariant G // c.1 z = w'} := by
  refine Nat.card_congr ((Equiv.mulLeft (rightTranslation G (w⁻¹ * w'))).subtypeEquiv fun c => ?_)
  change c.1 z = w ↔ c.1 z * (w⁻¹ * w') = w'
  constructor
  · rintro rfl; simp
  · intro h
    have : c.1 z = w' * (w⁻¹ * w')⁻¹ := eq_mul_inv_of_mul_eq h
    simpa using this

theorem card_hit_le (z : H) (Z : Finset H) :
    Nat.card {c : equivariant G // c.1 z ∈ Z} * Fintype.card H
      ≤ Z.card * Fintype.card (equivariant G) := by
  classical
  set n := Nat.card {c : equivariant G // c.1 z = z} with hn
  have h1 : ∀ w, (univ.filter fun c : equivariant G => c.1 z = w).card = n := fun w => by
    rw [hn, ← card_hit_eq G z w z, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : ∀ Y : Finset H, (univ.filter fun c : equivariant G => c.1 z ∈ Y).card = Y.card * n := by
    intro Y
    rw [card_eq_sum_card_fiberwise (f := fun c : equivariant G => c.1 z) (t := Y)
      (fun c hc => by simpa using hc), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun w hw => ?_
    rw [← h1 w, filter_filter]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hw, h⟩⟩
  have h3 := h2 univ
  simp only [mem_univ, filter_true, card_univ] at h3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h2, h3]
  exact le_of_eq (by ring)

theorem card_conj_le (hG : 3 ≤ G.index) (τ ρ : Equiv.Perm H)
    (hτ : ¬ ∃ g ∈ G, ∀ x, τ x = g * x) :
    Nat.card {c : equivariant G // c.1⁻¹ * τ * c.1 = ρ} * 2 ≤ Fintype.card (equivariant G) := by
  classical
  -- the elements of `C` that commute with `τ`
  let Z : Subgroup (equivariant G) := (Subgroup.centralizer {τ}).subgroupOf (equivariant G)
  have memZ : ∀ c : equivariant G, c ∈ Z ↔ τ * c.1 = c.1 * τ := fun c => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hZ : Z ≠ ⊤ := fun h => hτ (centralizer_equivariant G hG τ fun π hπ x => by
    have h1 := (memZ ⟨π, hπ⟩).mp (h ▸ Subgroup.mem_top _)
    exact congrArg (fun f : Equiv.Perm H => f x) h1)
  have hidx : 2 ≤ Z.index := by
    have h1 : Z.index ≠ 1 := fun h => hZ (Subgroup.index_eq_one.mp h)
    have h2 : Z.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have hcard : Nat.card Z * 2 ≤ Fintype.card (equivariant G) := by
    rw [← Nat.card_eq_fintype_card, ← Z.card_mul_index]
    exact Nat.mul_le_mul_left _ hidx
  refine le_trans (Nat.mul_le_mul_right 2 ?_) hcard
  rcases isEmpty_or_nonempty {c : equivariant G // c.1⁻¹ * τ * c.1 = ρ} with h | ⟨⟨c₀, h₀⟩⟩
  · simp
  refine Nat.card_le_card_of_injective
    (fun c : {c : equivariant G // c.1⁻¹ * τ * c.1 = ρ} => (⟨c.1 * c₀⁻¹, ?_⟩ : Z)) ?_
  · rw [memZ]
    have h1 : τ * c.1.1 = c.1.1 * ρ := by
      have := congrArg (fun z => c.1.1 * z) c.2
      simpa [mul_assoc] using this
    have h3 : c₀.1⁻¹ * τ = ρ * c₀.1⁻¹ := by rw [← h₀]; group
    change τ * (c.1.1 * c₀.1⁻¹) = c.1.1 * c₀.1⁻¹ * τ
    rw [← mul_assoc, h1, mul_assoc, mul_assoc, h3]
  · intro c c' h
    have := congrArg (fun z : Z => z.1) h
    exact Subtype.ext (mul_right_cancel this)

end Steiner

end
