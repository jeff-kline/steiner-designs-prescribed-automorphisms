-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Packing

/-! # Independent layers for the partial seed -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner

variable {k : ℕ} {F I P : Type} [Group P]

/-- One inverse class, including the degenerate class of the identity. -/
def related (s x y : P) := y = x*s ∨ x = y*s

/-- One family of blocks covers the indicated fixed point if any, and the pairs
of the chosen inverse class in each fibre. -/
structure Layer (k : ℕ) (F I P : Type) [AddCommGroup I] [Group P]
    (p : Option F) (s : P) extends Packing k (F ⊕ I × P) where
  one_fixed : ∀ B ∈ blocks, ∀ x, Sum.inl x ∈ B → p = some x
  mixed : ∀ x, p = some x → ∀ i y, toPacking.paired (.inl x) (.inr (i,y))
  inside : ∀ i x y, x ≠ y → (toPacking.paired (.inr (i,x)) (.inr (i,y)) ↔ related s x y)
  invariant : ∀ g : P, ∀ B ∈ blocks, B.map (shift F I g).toEmbedding ∈ blocks
  offset : ∀ j : I, ∀ B ∈ blocks,
    B.map (Equiv.sumCongr (Equiv.refl F)
      (Equiv.prodCongr (Equiv.addLeft j) (Equiv.refl P))).toEmbedding ∈ blocks

/-- A group of indices and the blocks to use on one of its coordinate lines. -/
structure Piece (k : ℕ) (F P : Type) [Group P] (p : Option F) (s : P) where
  I : Type
  [group : AddCommGroup I]
  [finite : Fintype I]
  layer : Layer k F I P p s

attribute [instance] Piece.group Piece.finite

/- A layer that deals with a fixed point, an involution, or both.
The fibre labels in one block are either a singleton or a coset of order two. -/
namespace Rect
variable [Fintype I] {p : Option F} {s : P}

noncomputable def block (I : Type) [Fintype I] (p : Option F) (s g : P) :
    Finset (F ⊕ I × P) :=
  (p.toFinset.disjSum (univ ×ˢ ({g,g*s} : Finset P)))

@[simp] theorem left (g : P) (x : F) :
    Sum.inl x ∈ block I p s g ↔ p = some x := by simp [block]

@[simp] theorem right (g : P) (i : I) (x : P) :
    Sum.inr (i,x) ∈ block I p s g ↔ x = g ∨ x = g*s := by simp [block]

theorem size (p : Option F) (s g : P) :
    (block I p s g).card =
      p.toFinset.card + Fintype.card I * (if s = 1 then 1 else 2) := by
  rw [block,card_disjSum,card_product,card_univ]
  by_cases h : s = 1
  · simp [h]
  · have hn : g ≠ g*s := by simpa [eq_comm] using h
    rw [card_pair hn,ite_eq_right h]

theorem same (hs : s*s = 1) (g : P) : block I p s (g*s) = block I p s g := by
  ext x
  rcases x with x|⟨i,x⟩
  · simp
  · simp [mul_assoc,hs,or_comm]

theorem anchor (hs : s*s = 1) {g x : P} {i : I} (hx : Sum.inr (i,x) ∈ block I p s g) :
    block I p s g = block I p s x := by
  rcases (right ..).mp hx with rfl|rfl
  · rfl
  · exact (same hs _).symm

noncomputable def layer [AddCommGroup I] (hs : s*s = 1)
    (hc : p.toFinset.card + Fintype.card I * (if s = 1 then 1 else 2) = k) :
    Layer k F I P p s where
  blocks := Set.range (block I p s)
  size := by rintro _ ⟨g,rfl⟩; rw [size,hc]
  uniq := by
    rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ (x|⟨i,x⟩) hx (y|⟨j,y⟩) hy hne hu hv
    · obtain rfl := Option.some.inj (((left ..).mp hx).symm.trans ((left ..).mp hy))
      contradiction
    · exact (anchor hs hy).trans (anchor hs hv).symm
    · exact (anchor hs hx).trans (anchor hs hu).symm
    · exact (anchor hs hx).trans (anchor hs hu).symm
  one_fixed := by rintro _ ⟨g,rfl⟩ x hx; exact (left ..).mp hx
  mixed := by
    intro x hp i y
    exact ⟨_,⟨y,rfl⟩,(left ..).mpr hp,(right ..).mpr (.inl rfl)⟩
  inside := by
    intro i x y hne
    constructor
    · rintro ⟨_,⟨g,rfl⟩,hx,hy⟩
      rw [anchor hs hx] at hy
      exact .inl (((right ..).mp hy).resolve_left hne.symm)
    · rintro (h|h)
      · exact ⟨_,⟨x,rfl⟩,(right ..).mpr (.inl rfl),(right ..).mpr (.inr h)⟩
      · exact ⟨_,⟨y,rfl⟩,(right ..).mpr (.inr h),(right ..).mpr (.inl rfl)⟩
  invariant := by
    rintro a _ ⟨g,rfl⟩
    refine ⟨a*g,?_⟩
    ext x
    rcases x with x|⟨i,x⟩
    · simp [shift]
    · simp [shift, inv_mul_eq_iff_eq_mul, mul_assoc]
  offset := by
    rintro j _ ⟨g,rfl⟩
    refine ⟨g,?_⟩
    ext x
    rcases x with x|⟨i,x⟩ <;> simp

end Rect
end Steiner
end
