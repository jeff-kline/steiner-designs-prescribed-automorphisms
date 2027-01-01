-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Develop
public import Steiner.Outer

/-! # Extend a sparse family of prescribed labelled cliques

Subtracting the planted cliques in the full lattice avoids a second round of degree counts.
-/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner
variable {n k : ℕ} {P : Type} [Group P] [Fintype P]

structure Plant (k n : ℕ) (P : Type) [Group P] where
  family : Set (Set (Fin n × Fin n × P))
  good : ∀ c ∈ family, ∃ S a, Finset.card S = k ∧ c = tags S a
  sep : ∀ c ∈ family, ∀ d ∈ family, ∀ t, t ∈ c → t ∈ d → c = d

namespace Plant
variable (A : Plant k n P)

def used : Set (Fin n × Fin n × P) := {t | ∃ c ∈ A.family, t ∈ c}
def rest : Set (Fin n × Fin n × P) := allTags n P \ A.used

omit [Fintype P] in
theorem valid : IsTagSet A.used := by
  rintro i j d ⟨c,hc,h⟩
  obtain ⟨S,a,_,rfl⟩ := A.good c hc
  obtain ⟨hi,hj,hne,hd⟩ := h
  change d = (a i)⁻¹ * a j at hd
  exact ⟨hne, _, hc, hj, hi, Ne.symm hne, by change d⁻¹ = (a j)⁻¹ * a i; simp [hd]⟩

omit [Fintype P] in
theorem rest_valid : IsTagSet A.rest := by
  rintro i j d ⟨hne,h⟩
  exact ⟨hne, Ne.symm hne, fun he => h ((A.valid.reverse i j d).mp he)⟩

theorem lattice : InLattice k A.used := by
  have e : ind A.used = ∑ c ∈ A.family.toFinset, ind c := by
    funext t
    rw [Finset.sum_apply]
    by_cases h : t ∈ A.used
    · obtain ⟨c,hc,ht⟩ := h
      rw [sum_eq_single_of_mem c (Set.mem_toFinset.mpr hc)]
      · have he : t ∈ A.used := ⟨c,hc,ht⟩
        simp [ind,he,ht]
      · intro d hd ne
        exact ite_eq_right fun h' => ne (A.sep d (Set.mem_toFinset.mp hd) c hc t h' ht)
    · rw [sum_eq_zero]
      · exact ite_eq_right h
      · intro c hc
        exact ite_eq_right fun ht => h ⟨c,Set.mem_toFinset.mp hc,ht⟩
  unfold InLattice
  rw [e]
  refine Submodule.sum_mem _ fun c hc => ?_
  obtain ⟨S,a,hS,rfl⟩ := A.good c (Set.mem_toFinset.mp hc)
  exact Submodule.subset_span ⟨S,a,hS,rfl⟩

theorem rest_lattice (ha : InLattice k (allTags n P)) : InLattice k A.rest := by
  have e : ind A.rest = ind (allTags n P) - ind A.used := by
    funext t
    rw [Pi.sub_apply]
    by_cases h : t ∈ A.used
    · have he : t ∈ allTags n P := (A.valid t.1 t.2.1 t.2.2 h).1
      simp [ind, rest, h, he]
    · simp [ind,rest,h]
  unfold InLattice at *
  rw [e]
  exact Submodule.sub_mem _ ha A.lattice

omit [Fintype P] in
theorem extend (part : Partitions k A.rest) :
    ∃ C : TagFamily k (allTags n P), A.family ⊆ C.cliques := by
  obtain ⟨D⟩ := family_of_partitions part
  refine ⟨⟨A.family ∪ D.cliques, ?_, ?_, ?_⟩, Set.subset_union_left⟩
  · rintro c (hc|hc)
    · exact A.good c hc
    · exact D.valid c hc
  · intro t ht
    by_cases h : t ∈ A.used
    · obtain ⟨c,hc,he⟩ := h
      refine ⟨c, ⟨Or.inl hc,he⟩, ?_⟩
      rintro d ⟨hd|hd,hd'⟩
      · exact A.sep d hd c hc t hd' he
      · exact ((D.subset d hd hd').2 ⟨c,hc,he⟩).elim
    · obtain ⟨c,⟨hc,he⟩,hu⟩ := D.cover t ⟨ht,h⟩
      refine ⟨c, ⟨Or.inr hc,he⟩, ?_⟩
      rintro d ⟨hd|hd,hd'⟩
      · exact (h ⟨d,hd,hd'⟩).elim
      · exact hu d ⟨hd,hd'⟩
  · rintro c (hc|hc) t ht
    · exact (A.valid t.1 t.2.1 t.2.2 ⟨c,hc,ht⟩).1
    · exact (D.subset c hc ht).1

end Plant
end Steiner
end
