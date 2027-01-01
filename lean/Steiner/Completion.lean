-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions
public import GBRD.Lattice

/-!
# Completing a bounded-damage tag set (Lemma 2)

Convert the two directed copies of every tag to the increasing-index convention of
the earlier lattice theorem, then lift its integer combination to both orientations.
-/

@[expose] public section

open scoped Classical
open Finset

namespace Steiner

variable {n k : ℕ} {P : Type} [Group P] [Fintype P]

omit [Fintype P] in
theorem IsTagSet.reverse {J : Set (Fin n × Fin n × P)} (hJ : IsTagSet J)
    (i j : Fin n) (x : P) : (j,i,x⁻¹) ∈ J ↔ (i,j,x) ∈ J := by
  exact ⟨fun h => by simpa using (hJ _ _ _ h).2, fun h => (hJ _ _ _ h).2⟩

omit [Group P] in
theorem tag_ncard (J : Set (Fin n × Fin n × P)) :
    (J.ncard : ℤ) = ∑ i, ∑ j, ∑ x, ind J (i,j,x) := by
  have e : J.toFinset = univ.filter (fun t => t ∈ J) := by ext; simp
  rw [Set.ncard_eq_toFinset_card', e, ← sum_boole, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ind]

/-- Group the two directions using an arbitrary weight on the starting index. -/
theorem oriented_total {J : Set (Fin n × Fin n × P)} (hJ : IsTagSet J)
    (f : Fin n → ℤ) :
    (∑ i, ∑ j, f i * ∑ x, ind J (i,j,x)) =
      ∑ i, ∑ j, if i < j then (f i + f j) * ∑ x, ind J (i,j,x) else 0 := by
  let w := fun i j : Fin n => ∑ x, ind J (i,j,x)
  have sym (i j : Fin n) : w i j = w j i := by
    apply Fintype.sum_equiv (Equiv.inv P)
    intro x
    simp only [ind, Equiv.inv_apply, hJ.reverse]
  have diag (i : Fin n) : w i i = 0 := by
    exact sum_eq_zero fun x _ => ite_eq_right fun h => (hJ i i x h).1 rfl
  have e (i j : Fin n) : f i * w i j =
      (if i < j then f i * w i j else 0) + (if j < i then f i * w j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst j; simp [diag]
    · simp [h, not_lt.mpr h.le, sym i j]
  change (∑ i, ∑ j, f i * w i j) = _
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if j < i then f i * w j i else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij, add_mul, w]

theorem lattice_tests (k : ℕ) (hp : commutator P = ⊤)
    {J : Set (Fin n × Fin n × P)} (hJ : IsTagSet J)
    (hd : ∀ i, k - 1 ∣ Set.ncard {t | t ∈ J ∧ t.1 = i})
    (ht : 2 * k.choose 2 ∣ J.ncard) :
    GBRD.PassesTests k (fun i j x => ind J (i,j,x)) := by
  refine ⟨fun p => ?_, ?_, fun _ => ?_⟩
  · let f := fun i : Fin n => if i = p then (1:ℤ) else 0
    have e : (Set.ncard {t | t ∈ J ∧ t.1 = p} : ℤ) =
        ∑ i, ∑ j, f i * ∑ x, ind J (i,j,x) := by
      rw [tag_ncard]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : i = p <;> simp [f, ind, hi]
    rw [oriented_total hJ] at e
    have d := Int.natCast_dvd_natCast.mpr (hd p)
    rw [e] at d
    convert d using 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · by_cases hi : i = p
      · subst i; simp [hij, f, hij.ne']
      · by_cases hj : j = p <;> simp [hij, hi, hj, f]
    · simp [hij]
  · have e := oriented_total hJ (fun _ => 1)
    simp only [one_mul, ← tag_ncard, show (1:ℤ) + 1 = 2 by decide, ← mul_ite_zero,
      ← mul_sum] at e
    have d := Int.natCast_dvd_natCast.mpr ht
    rw [Nat.cast_mul, Nat.cast_ofNat, e] at d
    exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp d
  · have z (x : P) : GBRD.abClass x = 0 := by
      change Group.Abelianization.of x = 1
      rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, hp]
      exact Subgroup.mem_top _
    exact ⟨0, by simp [z]⟩


private theorem oriented_lift {J : Set (Fin n × Fin n × P)} (hJ : IsTagSet J)
    (c : GBRD.SBlock k n P → ℤ)
    (hc : ∀ i j : Fin n, i < j → ∀ x : P,
      ∑ b ∈ univ.filter (fun b : GBRD.SBlock k n P => b.Uses i j x), c b = ind J (i,j,x)) :
    InLattice k J := by
  let A := fun b : GBRD.SBlock k n P => {t | IsCliqueTag b.supp (fun i => (b.pot i)⁻¹) t}
  have rev (b : GBRD.SBlock k n P) : IsTagSet (A b) := by
    rintro i j d ⟨hi, hj, hne, hd⟩
    dsimp at hd
    exact ⟨hne, hj, hi, hne.symm, by simp [hd]⟩
  have fwd (i j : Fin n) (hij : i < j) (x : P) :
      (∑ b, c b * ind (A b) (i,j,x)) = ind J (i,j,x) := by
    rw [← hc i j hij x, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    have e : (i,j,x) ∈ A b ↔ b.Uses i j x := by
      simp [A, IsCliqueTag, GBRD.SBlock.Uses, hij.ne, eq_comm]
    simp only [ind, e]
    split <;> simp
  have heq : ind J = ∑ b, c b • ind (A b) := by
    funext ⟨i,j,x⟩
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases lt_trichotomy i j with h | h | h
    · exact (fwd i j h x).symm
    · subst j
      have hj : (i,i,x) ∉ J := fun e => (hJ i i x e).1 rfl
      have hb (b) : (i,i,x) ∉ A b := fun e => (rev b i i x e).1 rfl
      simp [ind, hj, hb]
    · have e := fwd j i h x⁻¹
      simpa only [ind, IsTagSet.reverse hJ, IsTagSet.reverse (rev _)] using e.symm
  unfold InLattice
  rw [heq]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.supp, fun i => (b.pot i)⁻¹, b.card_supp, rfl⟩)

/-- The lattice test in the full injection complex, independently of the damage bound. -/
theorem inLattice_of_dvd (hk : 3 ≤ k) (hn : k+2 ≤ n) (hp : commutator P = ⊤)
    {J : Set (Fin n × Fin n × P)} (hJ : IsTagSet J)
    (hd : ∀ i, k - 1 ∣ Set.ncard {t | t ∈ J ∧ t.1 = i})
    (ht : 2 * k.choose 2 ∣ J.ncard) : InLattice k J := by
  obtain ⟨c,hc⟩ := (GBRD.lattice_theorem hk hn _).mpr (lattice_tests k hp hJ hd ht)
  exact oriented_lift hJ c hc

/-- Lemma 2, conditional only on the stated consequence of Keevash's theorem. -/
theorem completion_of_keevash (hk : 3 ≤ k) (input : KeevashInput k) : CompletionStatement k := by
  intro P group fin hp Δ
  let := Fintype.ofFinite P
  obtain ⟨n₀,hn₀⟩ := input P Δ
  refine ⟨max n₀ (k+2), fun n hn J hJ hΔ hd ht => ?_⟩
  exact hn₀ n (max_le_iff.mp hn).1 J hJ hΔ
    (inLattice_of_dvd hk (max_le_iff.mp hn).2 hp hJ hd ht)

end Steiner
end
