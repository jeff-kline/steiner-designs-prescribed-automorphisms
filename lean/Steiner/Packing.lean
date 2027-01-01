-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Outer

/-! # Pair packings and degree divisibility on the leave -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner
variable {V F I P : Type} {k n : ℕ}

structure Packing (k : ℕ) (V : Type) where
  blocks : Set (Finset V)
  size : ∀ B ∈ blocks, B.card = k
  uniq : ∀ B ∈ blocks, ∀ D ∈ blocks, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∈ D → y ∈ D → B = D

namespace Packing
variable (A : Packing k V)

def paired (x y : V) := ∃ B ∈ A.blocks, x ∈ B ∧ y ∈ B

def leave (x : V) : Set V := {y | x ≠ y ∧ ¬ A.paired x y}

theorem symm {x y : V} : A.paired x y → A.paired y x := by
  rintro ⟨B,h,hx,hy⟩; exact ⟨B,h,hy,hx⟩

theorem leave_dvd [Fintype V] (x : V) (hd : k-1 ∣ Fintype.card V - 1) :
    k-1 ∣ (A.leave x).ncard := by
  let s := univ.filter (fun B : Finset V => B ∈ A.blocks ∧ x ∈ B)
  let U := s.biUnion fun B => B.erase x
  have hdis : Set.PairwiseDisjoint (↑s : Set (Finset V)) (fun B => B.erase x) := by
    intro B hB D hD hne
    obtain ⟨hb,hx⟩ := (mem_filter.mp hB).2
    obtain ⟨hd',hx'⟩ := (mem_filter.mp hD).2
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨hne',hy⟩ := mem_erase.mp hy
    exact hne (A.uniq _ hb _ hd' x hx y hy hne'.symm hx' (mem_erase.mp hy').2)
  have ucard : U.card = s.card * (k-1) := by
    rw [show U = _ from rfl, card_biUnion hdis]
    calc
      _ = ∑ _ ∈ s, (k-1) := by
        refine sum_congr rfl fun B hB => ?_
        obtain ⟨hb,hx⟩ := (mem_filter.mp hB).2
        rw [card_erase_of_mem hx, A.size B hb]
      _ = _ := by simp
  have hsub : U ⊆ univ.erase x := by
    intro y hy
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp he).1,mem_univ _⟩
  have eq : (A.leave x).toFinset = univ.erase x \ U := by
    ext y
    simp only [leave, mem_sdiff, mem_erase,
      mem_univ, and_true, U, mem_biUnion, s, mem_filter, true_and, paired]
    grind
  rw [Set.ncard_eq_toFinset_card',eq,card_sdiff_of_subset hsub,ucard,
    card_erase_of_mem (mem_univ x),card_univ]
  exact Nat.dvd_sub hd (dvd_mul_left _ _)

end Packing

def shift (F I : Type) [Group P] (g : P) : Equiv.Perm (F ⊕ I × P) :=
  Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (Equiv.refl I) (Equiv.mulLeft g))

/-- The partial seed, with a bound on the number of used partner fibres. -/
structure Frame (k : ℕ) (F I P : Type) [Group P] (Δ : ℕ) extends Packing k (F ⊕ I × P) where
  closed : ∀ B ∈ blocks, ∀ x y : F, x ≠ y → Sum.inl x ∈ B → Sum.inl y ∈ B →
    ∀ p ∈ B, ∃ z : F, p = Sum.inl z
  fixed : ∀ p : F, ∀ y, Sum.inl p ≠ y → toPacking.paired (.inl p) y
  internal : ∀ i x y, x ≠ y → toPacking.paired (.inr (i,x)) (.inr (i,y))
  invariant : ∀ g : P, ∀ B ∈ blocks, B.map (shift F I g).toEmbedding ∈ blocks
  trans : ∀ i j : I, ∃ e : Equiv.Perm (F ⊕ I × P),
    e (.inr (i,1)) = .inr (j,1) ∧ ∀ x y, toPacking.paired (e x) (e y) ↔ toPacking.paired x y
  sparse : ∀ i : I, Set.ncard {j | ∃ x : P, toPacking.paired (.inr (i,1)) (.inr (j,x))} ≤ Δ

namespace Frame
variable [Group P] {Δ : ℕ} (A : Frame k F I P Δ)

theorem translate {i j : I} {x y : P} (g : P)
    (h : A.paired (.inr (i,x)) (.inr (j,y))) :
    A.paired (.inr (i,g*x)) (.inr (j,g*y)) := by
  obtain ⟨B,hB,hx,hy⟩ := h
  exact ⟨_,A.invariant g B hB, mem_map_of_mem _ hx, mem_map_of_mem _ hy⟩

def missing (e : Fin n ≃ I) : Set (Fin n × Fin n × P) :=
  {t | t.1 ≠ t.2.1 ∧ ¬ A.paired (.inr (e t.1,1)) (.inr (e t.2.1,t.2.2))}

theorem valid (e : Fin n ≃ I) : IsTagSet (A.missing e) := by
  rintro i j d ⟨hne,h⟩
  refine ⟨hne,hne.symm,fun h' => h ?_⟩
  have he := A.translate (i := e j) (j := e i) (x := 1) (y := d⁻¹) d h'
  apply A.toPacking.symm
  simpa using he

theorem damage (e : Fin n ≃ I) : DamageAtMost Δ (A.missing e) := by
  let := Fintype.ofEquiv _ e
  intro i
  apply le_trans _ (A.sparse (e i))
  apply Set.ncard_le_ncard_of_injOn e _ e.injective.injOn
  rintro j ⟨hne,x,hx⟩
  exact ⟨x,by by_contra bad; exact hx ⟨hne,bad⟩⟩

theorem degree (e : Fin n ≃ I) (i : Fin n) :
    Set.ncard {t | t ∈ A.missing e ∧ t.1 = i} =
      (A.leave (.inr (e i,1))).ncard := by
  refine Set.ncard_congr (fun t _ => .inr (e t.2.1,t.2.2)) ?_ ?_ ?_
  · rintro ⟨u,j,d⟩ ⟨⟨hne,h⟩,he⟩
    change u = i at he
    subst u
    exact ⟨fun h' => hne (e.injective (Prod.mk.inj (Sum.inr.inj h')).1),h⟩
  · rintro ⟨u,j,d⟩ ⟨v,l,a⟩ ⟨_,hu⟩ ⟨_,hv⟩ eq
    obtain ⟨hj,hd⟩ := Prod.mk.inj (Sum.inr.inj eq)
    exact Prod.ext (hu.trans hv.symm) (Prod.ext (e.injective hj) hd)
  · rintro (p|⟨j,d⟩) ⟨hne,h⟩
    · exact (h (A.toPacking.symm (A.fixed p _ (Ne.symm hne)))).elim
    have he : e i ≠ j := by
      rintro rfl
      exact h (A.internal _ _ _ fun hd => hne (by rw [hd]))
    refine ⟨(i,e.symm j,d), ⟨⟨?_,?_⟩,rfl⟩,?_⟩
    · exact fun hi => he ((congrArg e hi).trans (e.apply_symm_apply _))
    · simpa using h
    · simp


theorem leave_eq (i j : I) :
    (A.leave (.inr (i,1))).ncard = (A.leave (.inr (j,1))).ncard := by
  obtain ⟨e,hx,h⟩ := A.trans i j
  have eq : ∀ y, e y ∈ A.leave (.inr (j,1)) ↔ y ∈ A.leave (.inr (i,1)) := by
    intro y
    rw [← hx]
    simp [Packing.leave, e.injective.eq_iff, h]
  exact Set.ncard_congr (fun x _ => e x) (fun x hx => (eq x).2 hx)
    (fun _ _ _ _ he => e.injective he) fun y hy =>
      ⟨e.symm y, (eq _).1 (by simpa), e.apply_symm_apply _⟩

theorem total [Fintype P] (e : Fin n ≃ I) (i : I) :
    (A.missing e).ncard = n * (A.leave (.inr (i,1))).ncard := by
  apply Nat.cast_injective (R := ℤ)
  rw [tag_ncard]
  simp_rw [← tag_degree_formula, A.degree, fun j => A.leave_eq (e j) i, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

theorem finish [Fintype P] [Fintype F] (e : Fin n ≃ I) (i : I)
    (hf : k-1 ∣ Fintype.card F - 1) (hf' : 0 < Fintype.card F)
    (hn : k-1 ∣ n) (ht : 2 * k.choose 2 ∣ n)
    (comp : ∀ J : Set (Fin n × Fin n × P), IsTagSet J → DamageAtMost Δ J →
      (∀ x, k - 1 ∣ Set.ncard {t | t ∈ J ∧ t.1 = x}) →
      2 * k.choose 2 ∣ J.ncard → Partitions k J) : Partitions k (A.missing e) := by
  let := Fintype.ofEquiv _ e
  refine comp _ (A.valid e) (A.damage e) ?_ ?_
  · intro j
    rw [A.degree]
    apply Packing.leave_dvd
    rw [Fintype.card_sum, Fintype.card_prod, ← Fintype.card_congr e, Fintype.card_fin,
      show Fintype.card F + n * Fintype.card P - 1 =
        (Fintype.card F - 1) + n * Fintype.card P by omega]
    exact dvd_add hf (dvd_mul_of_dvd_left hn _)
  · rw [A.total e i]
    exact dvd_mul_of_dvd_left ht _

end Frame
end Steiner
end
