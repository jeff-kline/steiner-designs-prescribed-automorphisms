-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Layer
public import Steiner.Offsets

/-! # One layer for a difference whose square is nonidentity -/

@[expose] public section
open scoped Classical Fin.CommRing
open Finset
namespace Steiner.Star
open Offsets
variable {k n : ℕ} {F P : Type} [Group P] [NeZero n]

def large (k n : ℕ) := ∀ u < k, 2 * off u < n

def ringSet (k : ℕ) (i : Fin n) := (range (k-1)).image (atIndex i)

theorem anchor (hk : 3 ≤ k) (i : Fin n) : i ∈ ringSet k i :=
  mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [atIndex,off]⟩

theorem distinct (h : large k n) {i j x y : Fin n}
    (hx : x ∈ ringSet k i) (hy : y ∈ ringSet k i)
    (hu : x ∈ ringSet k j) (hv : y ∈ ringSet k j) (hne : x ≠ y) : i = j := by
  obtain ⟨a,ha,ea⟩ := mem_image.mp hx
  obtain ⟨b,hb,eb⟩ := mem_image.mp hy
  obtain ⟨c,hc,ec⟩ := mem_image.mp hu
  obtain ⟨d,hd,ed⟩ := mem_image.mp hv
  simp only [mem_range] at ha hb hc hd
  have hab : a ≠ b := by rintro rfl; exact hne (ea.symm.trans eb)
  exact (recover (h a (by omega)) (h b (by omega)) (h c (by omega)) (h d (by omega))
    hab (ea.trans ec.symm) (eb.trans ed.symm)).1

theorem size (h : large k n) (i : Fin n) : (ringSet k i).card = k-1 := by
  unfold ringSet
  rw [card_image_of_injOn,card_range]
  intro a ha b hb e
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  by_contra hne
  exact hne (recover (h a (by omega)) (h b (by omega)) (h b (by omega)) (h a (by omega))
    hne e e.symm).2.1

theorem move (i j x : Fin n) :
    x ∈ ringSet k (j+i) ↔ -j + x ∈ ringSet k i := by
  simp only [ringSet, mem_image, atIndex, add_assoc, eq_neg_add_iff_add_eq]

noncomputable def block (F : Type) (k : ℕ) (s : P) (i : Fin n) (g : P) :=
  (∅ : Finset F).disjSum (insert (i,g*s) (ringSet k i ×ˢ ({g} : Finset P)))

variable {s g : P} {i j : Fin n}

@[simp] theorem left (x : F) : Sum.inl x ∉ block F k s i g := by simp [block]

@[simp] theorem right (x : P) : Sum.inr (j,x) ∈ block F k s i g ↔
    j = i ∧ x = g*s ∨ j ∈ ringSet k i ∧ x = g := by simp [block,eq_comm]

theorem ind_mem (hk : 3 ≤ k) {x : P} (h : Sum.inr (j,x) ∈ block F k s i g) :
    j ∈ ringSet k i := by
  rcases (right _).mp h with ⟨rfl,_⟩|⟨hj,_⟩
  · exact anchor hk _
  · exact hj

theorem same_fibre {x y : P} (hne : x ≠ y)
    (hx : Sum.inr (j,x) ∈ block F k s i g) (hy : Sum.inr (j,y) ∈ block F k s i g) :
    j = i ∧ ((x = g ∧ y = g*s) ∨ (y = g ∧ x = g*s)) := by
  simp only [right] at hx hy
  grind

theorem unique (hk : 3 ≤ k) (hl : large k n) (hs : s*s ≠ 1)
    {h x y : P} {u v : Fin n} (hne : (u,x) ≠ (v,y))
    (hx : Sum.inr (u,x) ∈ block F k s i g) (hy : Sum.inr (v,y) ∈ block F k s i g)
    (hu : Sum.inr (u,x) ∈ block F k s j h) (hv : Sum.inr (v,y) ∈ block F k s j h) :
    i = j ∧ g = h := by
  by_cases huv : u = v
  · subst v
    have hxy : x ≠ y := fun e => hne (by rw [e])
    obtain ⟨rfl,hg⟩ := same_fibre hxy hx hy
    obtain ⟨rfl,hh⟩ := same_fibre hxy hu hv
    have bad (a : P) : a*s*s ≠ a := by simpa [mul_assoc] using hs
    exact ⟨rfl,by have := bad g; grind⟩
  have e := distinct hl (ind_mem hk hx) (ind_mem hk hy) (ind_mem hk hu) (ind_mem hk hv) huv
  subst j
  simp only [right] at hx hy hu hv
  grind

noncomputable def layer (F : Type) (hk : 3 ≤ k) (hl : large k n) (hs : s*s ≠ 1) :
    Layer k F (Fin n) P none s where
  blocks := {B | ∃ i g, B = block F k s i g}
  size := by
    rintro _ ⟨i,g,rfl⟩
    have hne : g*s ≠ g := by
      intro he
      have he' : s = 1 := by simpa using he
      simp [he'] at hs
    rw [block,card_disjSum,card_insert_of_notMem,card_product,card_singleton,size hl,card_empty]
    · omega
    · simp [Ne.symm hne]
  uniq := by
    rintro _ ⟨i,g,rfl⟩ _ ⟨j,h,rfl⟩ (a|⟨u,x⟩) hx (b|⟨v,y⟩) hy hne hu hv
    · exact (left _ hx).elim
    · exact (left _ hx).elim
    · exact (left _ hy).elim
    · obtain ⟨rfl,rfl⟩ := unique hk hl hs (fun he => hne (congrArg Sum.inr he)) hx hy hu hv
      rfl
  one_fixed := by rintro _ ⟨i,g,rfl⟩ a ha; exact (left _ ha).elim
  mixed := by simp
  inside := by
    intro i x y hne
    constructor
    · rintro ⟨_,⟨j,g,rfl⟩,hx,hy⟩
      obtain ⟨_,he⟩ := same_fibre hne hx hy
      unfold related
      grind
    · rintro (h|h)
      · exact ⟨_,⟨i,x,rfl⟩,(right _).mpr (.inr ⟨anchor hk _,rfl⟩),(right _).mpr (.inl ⟨rfl,h⟩)⟩
      · exact ⟨_,⟨i,y,rfl⟩,(right _).mpr (.inl ⟨rfl,h⟩),(right _).mpr (.inr ⟨anchor hk _,rfl⟩)⟩
  invariant := by
    rintro a _ ⟨i,g,rfl⟩
    refine ⟨i,a*g,?_⟩
    ext z
    rcases z with z|⟨u,x⟩ <;> simp [shift,inv_mul_eq_iff_eq_mul,mul_assoc]
  offset := by
    rintro j _ ⟨i,g,rfl⟩
    refine ⟨j+i,g,?_⟩
    ext z
    rcases z with z|⟨u,x⟩ <;> simp [move,neg_add_eq_iff_eq_add]

end Steiner.Star
end
