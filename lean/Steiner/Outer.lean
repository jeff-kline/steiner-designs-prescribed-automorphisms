-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Completion

/-! # Ordinary Steiner designs via the trivial group -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner

variable {n k : ℕ}

/-- Complete directed tag system on n indices. -/
def allTags (n : ℕ) (P : Type) : Set (Fin n × Fin n × P) :=
  {t | t.1 ≠ t.2.1}

theorem allTags_valid (P : Type) [Group P] : IsTagSet (allTags n P) :=
  fun _ _ _ h => ⟨h, Ne.symm h⟩

theorem allTags_undamaged (P : Type) : DamageAtMost 0 (allTags n P) := by
  intro i
  simp [allTags, Set.ext_iff]
  exact Or.inl fun _ h _ => h

theorem tag_degree_formula {P : Type} [Group P] [Fintype P]
    (J : Set (Fin n × Fin n × P)) (i : Fin n) :
    (Set.ncard {t | t ∈ J ∧ t.1 = i} : ℤ) = ∑ j, ∑ x, ind J (i,j,x) := by
  rw [tag_ncard, sum_eq_single i]
  · simp [ind]
  · intro j _ hj
    simp [ind, hj]
  · simp

theorem allTags_degree (P : Type) [Group P] [Fintype P] (i : Fin n) :
    Set.ncard {t | t ∈ allTags n P ∧ t.1 = i} = (n - 1) * Fintype.card P := by
  have e : univ.filter (fun j : Fin n => i ≠ j) = univ.erase i := by
    ext j; simp [ne_comm]
  apply Nat.cast_injective (R := ℤ)
  rw [tag_degree_formula]
  have v (j : Fin n) (x : P) : ind (allTags n P) (i,j,x) = if i ≠ j then (1:ℤ) else 0 := by
    by_cases h : i ≠ j <;> simp [ind, allTags,h]
  simp only [v, sum_const, card_univ, nsmul_eq_mul,
    mul_ite, mul_one, mul_zero, ← sum_filter, e, card_erase_of_mem (mem_univ _),
    Fintype.card_fin, Nat.cast_mul]

theorem allTags_card (P : Type) [Group P] [Fintype P] :
    (allTags n P).ncard = n * ((n - 1) * Fintype.card P) := by
  apply Nat.cast_injective (R := ℤ)
  rw [tag_ncard]
  simp_rw [← tag_degree_formula, allTags_degree, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- For the trivial group, forgetting the only label takes a partition to a design. -/
theorem design_of_partition (part : Partitions k (allTags n Unit)) :
    Nonempty (Design (Fin n) k) := by
  obtain ⟨C, hC, hu, -⟩ := part
  let T (S : Finset (Fin n)) := {t | IsCliqueTag S (fun _ => (1:Unit)) t}
  have ex (c) (hc : c ∈ C) : ∃ S, Finset.card S = k ∧ c = T S := by
    obtain ⟨S, a, hs, rfl⟩ := hC c hc
    have he : a = fun _ => 1 := Subsingleton.elim _ _
    exact ⟨S,hs,by rw [he]⟩
  refine ⟨⟨{S | S.card = k ∧ T S ∈ C}, fun _ h => h.1, ?_⟩⟩
  intro i j hij
  obtain ⟨c, ⟨hc, ht⟩, uniq⟩ := hu (i,j,1) hij
  obtain ⟨S,hs,rfl⟩ := ex c hc
  refine ⟨S, ⟨⟨hs,hc⟩, ht.1, ht.2.1⟩, ?_⟩
  rintro R ⟨⟨_,hr⟩,hi,hj⟩
  have eq := uniq (T R) ⟨hr,hi,hj,hij,by simp⟩
  have pair (A : Finset (Fin n)) (x) (hx : x ≠ i) (ha : i ∈ A) :
      (x,i,(1:Unit)) ∈ T A ↔ x ∈ A := by simp [T, IsCliqueTag, hx, ha]
  ext x
  by_cases he : x = i
  · subst x
    exact iff_of_true hi ht.1
  rw [← pair R x he hi, ← pair S x he ht.1, eq]

/-- Any two prescribed positive divisors can be imposed on m−1. -/
theorem large_one_mod (N a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℕ, N ≤ m ∧ a ∣ m-1 ∧ b ∣ m-1 := by
  refine ⟨a * b * N + 1, ?_, ?_, ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_left N (Nat.mul_pos ha hb)) (Nat.le_succ _)
  · simpa only [Nat.add_sub_cancel] using dvd_mul_of_dvd_left (dvd_mul_right a b) N
  · simpa only [Nat.add_sub_cancel] using dvd_mul_of_dvd_left (dvd_mul_left b a) N

theorem outer_of_completion (completion : ∀ k, 3 ≤ k → CompletionStatement k) :
    OuterStatement := by
  intro k hk N
  have hp : commutator Unit = ⊤ := Subsingleton.elim _ _
  obtain ⟨n₀,h⟩ := completion k hk Unit hp 0
  obtain ⟨n, hn, hd, ht⟩ := large_one_mod (max N n₀) (k - 1) (2 * k.choose 2)
    (by omega) (Nat.mul_pos (by decide) (Nat.choose_pos (by omega)))
  refine ⟨n, (max_le_iff.mp hn).1, design_of_partition
    (h n (max_le_iff.mp hn).2 _ (allTags_valid Unit) (allTags_undamaged Unit) ?_ ?_)⟩
  · intro i
    rw [allTags_degree]
    exact dvd_mul_of_dvd_left hd _
  · rw [allTags_card]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht _) _

theorem outer_of_keevash (input : ∀ k, 3 ≤ k → KeevashInput k) : OuterStatement :=
  outer_of_completion fun k hk => completion_of_keevash hk (input k hk)

end Steiner
end
