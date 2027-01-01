-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions

/-!
# The fixed-point bound of Section 5
-/

@[expose] public section

namespace Steiner

open Finset

variable {V : Type*} {k : ℕ}

/-- A nonidentity automorphism of a 2-(v,k,1) design fixes at most `(v-1)/(k-1) + k - 3` points. -/
theorem card_fixed_le [Fintype V] [DecidableEq V] (hk : 3 ≤ k) (D : Design V k)
    {π : Equiv.Perm V} (hπ : π ∈ D.aut) {x : V} (hx : π x ≠ x) :
    (k - 1) * (univ.filter fun y => π y = y).card ≤ (Fintype.card V - 1) + (k - 1) * (k - 3) := by
  classical
  set Φ := univ.filter fun y => π y = y with hΦ
  have hxΦ : x ∉ Φ := fun h => hx (mem_filter.mp h).2
  set 𝓑 : Finset (Finset V) := univ.filter fun B => B ∈ D.blocks ∧ x ∈ B with h𝓑
  have uniq : ∀ {B C : Finset V} {y z : V}, y ≠ z → B ∈ D.blocks → C ∈ D.blocks →
      y ∈ B → z ∈ B → y ∈ C → z ∈ C → B = C := fun hyz hB hC h1 h2 h3 h4 =>
    (D.existsUnique_block _ _ hyz).unique ⟨hB, h1, h2⟩ ⟨hC, h3, h4⟩
  have disj : ∀ A : Finset V, x ∉ A → A.card = ∑ B ∈ 𝓑, (B ∩ A).card := by
    intro A hA
    rw [← card_biUnion]
    · congr 1
      ext y
      simp only [mem_biUnion, mem_inter]
      refine ⟨fun hy => ?_, fun ⟨_, _, _, hy⟩ => hy⟩
      obtain ⟨B, ⟨hB, h1, h2⟩, _⟩ := D.existsUnique_block x y (fun h => hA (h ▸ hy))
      exact ⟨B, mem_filter.mpr ⟨mem_univ _, hB, h1⟩, h2, hy⟩
    · intro B hB C hC hBC
      refine disjoint_left.mpr fun y h1 h2 => hBC ?_
      have hB := (mem_filter.mp hB).2
      have hC := (mem_filter.mp hC).2
      have hxy : x ≠ y := fun h => hA (by rw [h]; exact (mem_inter.mp h1).2)
      exact uniq hxy hB.1 hC.1 hB.2 (mem_inter.mp h1).1 hC.2
        (mem_inter.mp h2).1
  -- the replication number
  have hr : Fintype.card V - 1 = 𝓑.card * (k - 1) := by
    have h1 := disj (univ.erase x) (by simp)
    rw [card_erase_of_mem (mem_univ x), card_univ] at h1
    rw [h1, sum_const_nat]
    intro B hB
    have hB := (mem_filter.mp hB).2
    have : B ∩ univ.erase x = B.erase x := by ext y; simp [and_comm]
    rw [this, card_erase_of_mem hB.2, D.card_eq B hB.1]
  obtain ⟨B₀, ⟨hB₀, hx₀, hπ₀⟩, _⟩ := D.existsUnique_block x (π x) hx.symm
  have hB₀' : B₀ ∈ 𝓑 := mem_filter.mpr ⟨mem_univ _, hB₀, hx₀⟩
  have h0 : (B₀ ∩ Φ).card ≤ k - 2 := by
    have hsub : B₀ ∩ Φ ⊆ (B₀.erase x).erase (π x) := by
      intro y hy
      have hy' := (mem_filter.mp (mem_inter.mp hy).2).2
      refine mem_erase.mpr ⟨fun h => hx ?_, mem_erase.mpr ⟨fun h => hx (h ▸ hy'),
        (mem_inter.mp hy).1⟩⟩
      rw [h] at hy'
      exact π.injective hy'
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hx, hπ₀⟩), card_erase_of_mem hx₀, D.card_eq B₀ hB₀]
      at this
    omega
  have h1 : ∀ B ∈ 𝓑.erase B₀, (B ∩ Φ).card ≤ 1 := by
    intro B hB
    obtain ⟨hne, hB⟩ := mem_erase.mp hB
    have hB := (mem_filter.mp hB).2
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hcon
    have fixy := (mem_filter.mp (mem_inter.mp hy).2).2
    have fixz := (mem_filter.mp (mem_inter.mp hz).2).2
    have hmap : B.map π.toEmbedding = B := by
      refine uniq hyz ((hπ B).mpr hB.1) hB.1 ?_ ?_ (mem_inter.mp hy).1 (mem_inter.mp hz).1
      · exact mem_map.mpr ⟨y, (mem_inter.mp hy).1, fixy⟩
      · exact mem_map.mpr ⟨z, (mem_inter.mp hz).1, fixz⟩
    have hπx : π x ∈ B := by
      rw [← hmap]; exact mem_map.mpr ⟨x, hB.2, rfl⟩
    exact hne (uniq hx.symm hB.1 hB₀ hB.2 hπx hx₀ hπ₀)
  have h2 : Φ.card ≤ (k - 2) + (𝓑.card - 1) := by
    rw [disj Φ hxΦ, ← add_sum_erase _ _ hB₀']
    refine Nat.add_le_add h0 ?_
    have := sum_le_card_nsmul _ _ 1 h1
    rwa [card_erase_of_mem hB₀', smul_eq_mul, mul_one] at this
  have hpos : 1 ≤ 𝓑.card := card_pos.mpr ⟨_, hB₀'⟩
  have h3 : Φ.card ≤ 𝓑.card + (k - 3) := by omega
  calc (k - 1) * Φ.card ≤ (k - 1) * (𝓑.card + (k - 3)) := Nat.mul_le_mul_left _ h3
    _ = _ := by rw [hr]; ring

end Steiner

end
