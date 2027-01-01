-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Path
public import Steiner.Support

/-! # Existence of the rigid transversal filling (Lemma 5) -/

@[expose] public section
open scoped Classical Fin.CommRing
open Finset
namespace Steiner
namespace Offsets

variable {k n : ℕ} {P : Type} [Group P] [Fintype P]

theorem damage [NeZero n] (hk : 3 ≤ k) (hl : Large k n P) :
    DamageAtMost ((bound k P)^2) (plant hk hl).rest := by
  intro x
  let f := fun t : Fin (bound k P) × Fin (bound k P) =>
    atIndex (x - (off t.1.val : Fin n)) t.2.val
  have h : {j | x ≠ j ∧ ∃ d, (x,j,d) ∉ (plant hk hl).rest} ⊆ Set.range f := by
    rintro y ⟨hne,d,hd⟩
    have hu : (x,y,d) ∈ (plant hk hl).used := by
      by_contra h
      exact hd ⟨hne,h⟩
    obtain ⟨_,⟨i,e,rfl⟩, hx, hy, _⟩ := hu
    obtain ⟨a,ha,ea⟩ := mem_image.mp hx
    obtain ⟨b,hb,eb⟩ := mem_image.mp hy
    change atIndex i a = x at ea
    change atIndex i b = y at eb
    refine ⟨(⟨a,slot_bound e ha⟩,⟨b,slot_bound e hb⟩), ?_⟩
    simp [f, ← ea, ← eb, atIndex]
  refine (Set.ncard_le_ncard h).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le).trans (by simp [pow_two])

theorem marked (hk : 3 ≤ k) (hl : Large k (n+1) P)
    (C : TagFamily k (allTags (n+1) P)) (hC : (plant hk hl).family ⊆ C.cliques) :
    C.HasPath := by
  intro i d
  let x := i.castSucc
  have hs : i.succ = x + 1 := Fin.coeSucc_eq_succ.symm
  have planted (e : P) : tags (support k x e) (label x e) ∈ C.cliques :=
    hC ⟨x,e,rfl⟩
  refine ⟨support k x d,label x d,size hk hl x d,planted d,first x d,
    hs.symm ▸ second x d,label_start hl x d,by rw [hs,label_end],?_⟩
  intro b hb
  rw [hs]
  let e := (b x)⁻¹ * b (x+1)
  have ex := C.cover (x,x+1,e) (diff hl x)
  have eq := ex.unique (y₁ := tags (support k x d) b)
    (y₂ := tags (support k x e) (label x e))
    ⟨hb,first _ _, second _ _, diff hl x,rfl⟩
    ⟨planted e,first _ _,second _ _,diff hl x,by
      change e = (label x e x)⁻¹ * label x e (x+1)
      simp [label_start hl]⟩
  have same : support k x d = support k x e := by
    ext y
    by_cases h : x = y
    · subst y; simp
    constructor
    · intro hy
      have hy' : (x,y,(b x)⁻¹ * b y) ∈ tags (support k x d) b := ⟨first _ _,hy,h,rfl⟩
      rw [eq] at hy'
      exact hy'.2.1
    · intro hy
      have hy' : (x,y,(label x e x)⁻¹ * label x e y) ∈ tags (support k x e) (label x e) :=
        ⟨first _ _,hy,h,rfl⟩
      rw [← eq] at hy'
      exact hy'.2.1
  exact (support_distinct hk hl x same).symm

end Offsets

open Offsets

theorem filling_of_keevash {k : ℕ} (hk : 3 ≤ k) (input : KeevashInput k) :
    FillingStatement k := by
  intro P group fin hp
  let := Fintype.ofFinite P
  obtain ⟨n₀,h⟩ := input P ((bound k P)^2)
  obtain ⟨m,hm,hd,ht⟩ := large_one_mod (n₀ + k + 2 + 2 * 2^(bound k P))
    (k - 1) (2 * k.choose 2) (by omega) (Nat.mul_pos (by decide) (Nat.choose_pos (by omega)))
  cases m with
  | zero => omega
  | succ n =>
    have hl : Large k (n+1) P := large_of_le (by omega)
    have ha : InLattice k (allTags (n+1) P) := by
      refine inLattice_of_dvd hk (by omega) hp (allTags_valid P) ?_ ?_
      · intro i
        rw [allTags_degree]
        exact dvd_mul_of_dvd_left hd _
      · rw [allTags_card]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht _) _
    let A := plant hk hl
    obtain ⟨C,hC⟩ := A.extend (h (n+1) (by omega) A.rest A.rest_valid
      (damage hk hl) (A.rest_lattice ha))
    exact ⟨n+1,by omega,C.filling,C.rigid (by omega) (marked hk hl C hC)⟩

end Steiner
end
