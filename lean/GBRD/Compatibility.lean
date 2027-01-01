-- SPDX-License-Identifier: GPL-3.0-only
module

public import GBRD.Definitions

/-! Counting by supports and labels, and compatibility of demands that are realized by an integer
combination of signed blocks. -/

@[expose] public section

namespace GBRD

open Finset

variable {k v : ℕ} {G : Type} [Group G] [Fintype G]

/-- Summing over the labels of a pair counts every block whose support contains the pair. -/
theorem sum_uses_smul {M : Type*} [AddCommGroup M] (c : SBlock k v G → ℤ) (i j : Fin v)
    (f : G → M) :
    ∑ x : G, (∑ b ∈ univ.filter (fun b : SBlock k v G => b.Uses i j x), c b) • f x
      = ∑ b ∈ univ.filter (fun b : SBlock k v G => i ∈ b.supp ∧ j ∈ b.supp),
          c b • f (b.pot i * (b.pot j)⁻¹) := by
  classical
  have h1 : ∀ x : G, (∑ b ∈ univ.filter (fun b : SBlock k v G => b.Uses i j x), c b) • f x
      = ∑ b : SBlock k v G, if b.Uses i j x then c b • f x else 0 := by
    intro x
    rw [sum_smul, sum_filter]
  rw [sum_congr rfl (fun x _ => h1 x), sum_comm, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : i ∈ b.supp ∧ j ∈ b.supp
  · simp [SBlock.Uses, h]
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun x _ => ?_
    have hx : ¬ b.Uses i j x := fun hu => h ⟨hu.1, hu.2.1⟩
    simp only [hx, ↓reduceIte]

/-- The number of blocks of `U` through a pair, split by the label. -/
theorem sum_card_uses (U : Finset (SBlock k v G)) (i j : Fin v) :
    ∑ x : G, (U.filter (fun b => b.Uses i j x)).card
      = (U.filter (fun b => i ∈ b.supp ∧ j ∈ b.supp)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun b : SBlock k v G => b.pot i * (b.pot j)⁻¹)
    (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  congr 1
  ext b
  simp only [mem_filter]
  exact and_congr_right fun _ => and_assoc.symm

omit [Fintype G] in
/-- A block uses some tag, when `k ≥ 2`. -/
theorem exists_uses (hk : 2 ≤ k) (b : SBlock k v G) :
    ∃ i j : Fin v, i < j ∧ ∃ x : G, b.Uses i j x := by
  have h1 : 1 < b.supp.card := by rw [b.card_supp]; omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h1
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, _, hi, hj, rfl⟩
  · exact ⟨j, i, h, _, hj, hi, rfl⟩

/-- Demands realized by an integer combination of signed blocks are compatible. -/
theorem compatible_of_int (c : SBlock k v G → ℤ) (y : Fin v → Fin v → G → ℕ)
    (h : ∀ i j : Fin v, i < j → ∀ x : G,
      (y i j x : ℤ) = ∑ b ∈ univ.filter (fun b : SBlock k v G => b.Uses i j x), c b) :
    Compatible k y := by
  classical
  have fib : ∀ {M : Type} [AddCommMonoid M] (i j : Fin v) (g : SBlock k v G → M),
      ∑ b ∈ univ.filter (fun b : SBlock k v G => i ∈ b.supp ∧ j ∈ b.supp), g b
        = ∑ S ∈ (univ.powersetCard k).filter (fun S => i ∈ S ∧ j ∈ S),
            ∑ b ∈ univ.filter (fun b : SBlock k v G => b.supp = S), g b := by
    intro M _ i j g
    rw [← sum_fiberwise_of_maps_to (g := fun b : SBlock k v G => b.supp)
      (t := (univ.powersetCard k).filter (fun S => i ∈ S ∧ j ∈ S))]
    · refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
      rw [mem_filter] at hS
      ext b
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun hb => hb.2
      · intro hb
        refine ⟨?_, hb⟩
        rw [hb]
        exact hS.2
    · intro b hb
      rw [mem_filter] at hb
      rw [mem_filter, mem_powersetCard]
      exact ⟨⟨subset_univ _, b.card_supp⟩, hb.2⟩
  constructor
  · refine ⟨fun S => ∑ b ∈ univ.filter (fun b : SBlock k v G => b.supp = S), c b,
      fun i j hij => ?_⟩
    have e := sum_uses_smul c i j (fun _ : G => (1 : ℤ))
    simp only [smul_eq_mul, mul_one] at e
    rw [sum_congr rfl (fun x _ => h i j hij x), e]
    exact fib i j c
  · refine ⟨fun S l => ∑ b ∈ univ.filter (fun b : SBlock k v G => b.supp = S),
      c b • Additive.ofMul (Group.Abelianization.of (b.pot l)), fun i j hij => ?_⟩
    have e := sum_uses_smul c i j (fun x : G => Additive.ofMul (Group.Abelianization.of x))
    have e1 : ∀ x : G, y i j x • Additive.ofMul (Group.Abelianization.of x)
        = (∑ b ∈ univ.filter (fun b : SBlock k v G => b.Uses i j x), c b)
            • Additive.ofMul (Group.Abelianization.of x) := by
      intro x
      rw [← h i j hij x, natCast_zsmul]
    rw [sum_congr rfl (fun x _ => e1 x), e, fib i j]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← smul_sub, map_mul, map_inv, ofMul_mul, ofMul_inv, ← sub_eq_add_neg]

end GBRD

end
