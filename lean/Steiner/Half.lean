-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Union
public import Steiner.FullStatement

/-! # At least half the samples have the required full group and action -/

@[expose] public section
namespace Steiner.Ansatz
open Finset Classical

variable {k L m : ℕ} {F H : Type} [Group H] {G : Subgroup H} (D : Ansatz k L m F G)
  [Fintype F] [Fintype H] [Nonempty (Fin m)]

omit [Fintype H] in
/-- The fixed subset of the assembled design is closed under joining any two of its points. -/
theorem fixedFree (ω : Sample m G)
    (he : (D.design ω).aut = G.map (leftAction F (Fin m) H)) :
    (D.design ω).FixedFree (univ.image Sum.inl) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB x hx y hy hxy h1 h2 p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    change B ∈ D.blocks ω at hB
    rcases hB with ⟨i,A,hA,rfl⟩|⟨T,hT,A,_,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
      obtain ⟨a,rfl⟩ := D.seed.closed _ hA x y (fun h => hxy (by rw [h]))
        (inl_mem_seed.mp h1) (inl_mem_seed.mp h2) z hz
      exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
    exact absurd h1 (D.inl_notMem_pattern ω hT)
  · rw [he]
    rintro _ ⟨g,_,rfl⟩ x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rfl
  · rw [he]
    rintro _ ⟨g,_,rfl⟩ (a|⟨i,x⟩) hx heq
    · exact absurd (mem_image.mpr ⟨a,mem_univ _,rfl⟩) hx
    have hg : g = 1 := by simpa [leftAction] using heq
    rw [hg,map_one]

theorem half_good (hk : 3 ≤ k) (hkH : k < Fintype.card H)
    (hG : 3 ≤ G.index) (hL : k ≤ L) (hm1 : 2 * L ≤ m) (hm2 : 10 * (Fintype.card F + k) ≤ m)
    {N v : ℕ} (hv : v = Fintype.card F + m * Fintype.card H)
    (hN : 60 * L ^ 3 * N ≤ m ^ 2) (hu : 2 * v.factorial * k ^ N ≤ (k + 1) ^ N) :
    ∃ s : Finset (Sample m G), Fintype.card (Sample m G) ≤ 2 * s.card ∧
      ∀ ω ∈ s, (D.design ω).aut = G.map (leftAction F (Fin m) H) := by
  let outsiders := univ.filter fun σ : Equiv.Perm (F ⊕ (Fin m × H)) =>
    σ ∉ G.map (leftAction F (Fin m) H)
  let bad := outsiders.biUnion fun σ => univ.filter fun ω : Sample m G => σ ∈ (D.design ω).aut
  let n := Fintype.card (Sample m G)
  have h1 : bad.card * (k+1)^N ≤ v.factorial * (k^N * n) := by
    refine le_trans (Nat.mul_le_mul_right _ (card_biUnion_le (s := outsiders)
      (t := fun σ => univ.filter fun ω : Sample m G => σ ∈ (D.design ω).aut))) ?_
    rw [sum_mul]
    refine le_trans (sum_le_card_nsmul _ _ (k^N*n) fun σ hσ => ?_) ?_
    · have h := D.count_le hk hkH hG hL hm1 hm2 σ (mem_filter.mp hσ).2 hN
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      exact h
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
      simp [Fintype.card_perm, hv]
  have hb : 2 * bad.card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (k+1)^N by positivity)
    calc 2 * bad.card * (k+1)^N = 2 * (bad.card * (k+1)^N) := by ring
      _ ≤ 2 * (v.factorial * (k^N*n)) := Nat.mul_le_mul_left _ h1
      _ = n * (2 * v.factorial * k^N) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  refine ⟨univ \ bad, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ]
    unfold n at hb
    omega
  intro ω hω
  refine le_antisymm (fun σ hσ => ?_) ?_
  · by_contra h
    exact (mem_sdiff.mp hω).2 (mem_biUnion.mpr
      ⟨σ,mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨mem_univ _,hσ⟩⟩)
  rintro _ ⟨g,hg,rfl⟩
  exact D.action_mem_aut ω hg

end Steiner.Ansatz
end
