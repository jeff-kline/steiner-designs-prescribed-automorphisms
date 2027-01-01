-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Star

/-! # Assign each fixed point and each inverse class to one layer -/

@[expose] public section
open scoped Classical
namespace Steiner

structure Scheme (k : ℕ) (F P : Type) [Group P] where
  R : Type
  [finite : Fintype R]
  mark : R → Option F
  diff : R → P
  piece : ∀ r, Piece k F P (mark r) (diff r)
  fixed : ∀ x, ∃! r, mark r = some x
  inside : ∀ x y : P, x ≠ y → ∃! r, related (diff r) x y

attribute [instance] Scheme.finite

namespace Scheme
variable {k : ℕ} {F P : Type} [Group P]

theorem plain (hk : 3 ≤ k) (x : F) : Nonempty (Piece k F P (some x) 1) := by
  have : NeZero (k-1) := ⟨by omega⟩
  exact ⟨⟨Fin (k-1), Rect.layer (by simp) (by simp; omega)⟩⟩

theorem nontrivial (hk : 3 ≤ k) (f : P → F) (s : P) (hs : s ≠ 1) :
    Nonempty (Piece k F P
      (if s*s = 1 ∧ k % 2 = 1 then some (f s) else none) s) := by
  by_cases hh : s*s = 1
  · have : NeZero (k/2) := ⟨by omega⟩
    refine ⟨⟨Fin (k/2), Rect.layer hh ?_⟩⟩
    by_cases ho : k%2 = 1 <;> simp [hh, hs, ho] <;> omega
  · rw [ite_eq_right (by simp [hh])]
    let n := 2*2^k+1
    have : NeZero n := ⟨by unfold n; omega⟩
    have h : Star.large k n := by
      intro u hu
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hu.le
      unfold Offsets.off n
      omega
    exact ⟨⟨Fin n, Star.layer F hk h hh⟩⟩

theorem rel_iff (s x y : P) : related s x y ↔ s = x⁻¹*y ∨ s = y⁻¹*x := by
  unfold related
  rw [eq_inv_mul_iff_mul_eq,eq_inv_mul_iff_mul_eq]
  simp [eq_comm]

theorem make [Fintype P] [Fintype F] (hk : 3 ≤ k) (hf : Fintype.card P ≤ Fintype.card F) :
    Nonempty (Scheme k F P) := by
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hf)
  let a := Fintype.equivFin P
  let S := {s : P // s ≠ 1 ∧ a s ≤ a s⁻¹}
  let reserve (s : S) : Option F :=
    if s.val * s.val = 1 ∧ k % 2 = 1 then some (f s.val) else none
  let U := {x : F // ∀ s, reserve s ≠ some x}
  let R := U ⊕ S
  let mark : R → Option F := Sum.elim (fun x => some x.val) reserve
  let diff : R → P := Sum.elim (fun _ => 1) Subtype.val
  have pieces (r : R) : Nonempty (Piece k F P (mark r) (diff r)) := by
    rcases r with r|r
    · exact plain hk _
    · exact nontrivial hk f r.val r.property.1
  refine ⟨⟨R,mark,diff,fun r => Classical.choice (pieces r),?_,?_⟩⟩
  · intro x
    by_cases h : ∃ s, reserve s = some x
    · obtain ⟨s,hs⟩ := h
      refine ⟨.inr s,hs,?_⟩
      rintro (u|t) ht
      · change some u.val = some x at ht
        exact (u.property s (hs.trans ht.symm)).elim
      · change reserve t = some x at ht
        have eq (r : S) (hr : reserve r = some x) : f r.val = x := by
          unfold reserve at hr
          split at hr <;> simp_all only [Option.some.injEq, reduceCtorEq]
        exact congrArg Sum.inr (Subtype.ext (f.injective ((eq t ht).trans (eq s hs).symm)))
    · push Not at h
      refine ⟨.inl ⟨x,h⟩,rfl,?_⟩
      rintro (u|t) ht
      · exact congrArg Sum.inl (Subtype.ext (Option.some.inj ht))
      · exact (h t ht).elim
  · intro x y hxy
    let z := x⁻¹ * y
    have hz : z ≠ 1 := by simpa [z, inv_mul_eq_iff_eq_mul] using hxy.symm
    have er (s : P) : related s x y ↔ s = z ∨ s = z⁻¹ := by simp [rel_iff,z]
    have ex : ∃ s : S, related s.val x y := by
      rcases le_total (a z) (a z⁻¹) with h|h
      · exact ⟨⟨z,hz,h⟩,(er _).mpr (.inl rfl)⟩
      · exact ⟨⟨z⁻¹,inv_ne_one.mpr hz,by simpa using h⟩,(er _).mpr (.inr rfl)⟩
    obtain ⟨s,hs⟩ := ex
    refine ⟨.inr s,hs,?_⟩
    rintro (u|t) ht
    · change related 1 x y at ht
      simp [related,hxy,Ne.symm hxy] at ht
    · change related t.val x y at ht
      have hst : t.val = s.val ∨ t.val = s.val⁻¹ := by
        rcases (er _).mp ht with h|h <;> rcases (er _).mp hs with g|g <;> simp [h,g]
      refine congrArg Sum.inr (Subtype.ext ?_)
      rcases hst with h|h
      · exact h
      · apply a.injective
        exact le_antisymm (by simpa only [h, inv_inv] using t.property.2)
          (by rw [h]; exact s.property.2)
end Scheme
end Steiner
end
