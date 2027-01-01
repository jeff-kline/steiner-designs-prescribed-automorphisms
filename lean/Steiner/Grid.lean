-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Lines

/-! # Assemble the partial design on the product of coordinates -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner.Scheme

variable {k : ℕ} {F P M : Type} [Group P] (A : Scheme k F P) (D : Design F k)

def base (M : Type) (A : Scheme k F P) (D : Design F k) : Set (Finset (A.V M)) :=
  {B | ∃ U ∈ D.blocks, B = U.map Function.Embedding.inl}

theorem base_uniq {B T : Finset (A.V M)} (hb : B ∈ base M A D) (ht : T ∈ base M A D)
    (x y : F) (hne : x ≠ y) (hx : Sum.inl x ∈ B) (hy : Sum.inl y ∈ B)
    (hu : Sum.inl x ∈ T) (hv : Sum.inl y ∈ T) : B = T := by
  obtain ⟨U,hU,rfl⟩ := hb
  obtain ⟨W,hW,rfl⟩ := ht
  have e := (D.existsUnique_block x y hne).unique (y₁ := U) (y₂ := W)
    ⟨hU,by simpa using hx,by simpa using hy⟩ ⟨hW,by simpa using hu,by simpa using hv⟩
  rw [e]

theorem base_of_left {B : Finset (A.V M)} (hb : B ∈ base M A D ∪ A.rows M)
    {x y : F} (hne : x ≠ y) (hx : Sum.inl x ∈ B) (hy : Sum.inl y ∈ B) : B ∈ base M A D :=
  hb.resolve_right (fun h => hne (A.row_mark h hx hy))

theorem rows_of_right {B : Finset (A.V M)} (hb : B ∈ base M A D ∪ A.rows M)
    {v} (hv : Sum.inr v ∈ B) : B ∈ A.rows M := by
  apply hb.resolve_left
  rintro ⟨U,_,rfl⟩
  simp at hv

def gridPack (M : Type) (A : Scheme k F P) (D : Design F k) : Packing k (A.V M) where
  blocks := base M A D ∪ A.rows M
  size := by
    rintro _ (⟨U,hU,rfl⟩|⟨r,z,U,hU,rfl⟩)
    · rw [card_map,D.card_eq _ hU]
    · rw [card_map,(A.piece r).layer.size _ hU]
  uniq := by
    rintro B hb T ht (x|⟨i,x⟩) hx (y|⟨j,y⟩) hy hne hu hv
    · have hxy : x ≠ y := fun h => hne (by rw [h])
      exact A.base_uniq D (A.base_of_left D hb hxy hx hy) (A.base_of_left D ht hxy hu hv)
        x y hxy hx hy hu hv
    · exact A.row_uniq (A.rows_of_right D hb hy) (A.rows_of_right D ht hv) hy hx hne.symm hv hu
    · exact A.row_uniq (A.rows_of_right D hb hx) (A.rows_of_right D ht hu) hx hy hne hu hv
    · exact A.row_uniq (A.rows_of_right D hb hx) (A.rows_of_right D ht hu) hx hy hne hu hv

theorem pack_fixed (p : F) (v : A.V M) (hne : Sum.inl p ≠ v) :
    (A.gridPack M D).paired (.inl p) v := by
  rcases v with q|⟨i,x⟩
  · obtain ⟨B,⟨hb,hp,hq⟩,_⟩ := D.existsUnique_block p q (fun he => hne (by rw [he]))
    exact ⟨B.map Function.Embedding.inl,Or.inl ⟨B,hb,rfl⟩,mem_map_of_mem _ hp,mem_map_of_mem _ hq⟩
  · obtain ⟨r,hr,_⟩ := A.fixed p
    obtain ⟨B,hb,hp,hx⟩ := (A.piece r).layer.mixed p hr (i.1 r) x
    exact ⟨B.map (A.line r i),Or.inr ⟨r,i,B,hb,rfl⟩,(on_left _).mpr hp,
      (on_right ..).mpr ⟨A.put_read r i,hx⟩⟩

theorem pack_internal (i : A.X M) (x y : P) (hne : x ≠ y) :
    (A.gridPack M D).paired (.inr (i,x)) (.inr (i,y)) := by
  obtain ⟨r,hr,_⟩ := A.inside x y hne
  obtain ⟨B,hb,hx,hy⟩ := ((A.piece r).layer.inside (i.1 r) x y hne).mpr hr
  exact ⟨B.map (A.line r i),Or.inr ⟨r,i,B,hb,rfl⟩,
    (on_right ..).mpr ⟨A.put_read r i,hx⟩,(on_right ..).mpr ⟨A.put_read r i,hy⟩⟩

theorem pack_closed {B : Finset (A.V M)} (hb : B ∈ (A.gridPack M D).blocks)
    {x y : F} (hne : x ≠ y) (hx : Sum.inl x ∈ B) (hy : Sum.inl y ∈ B)
    (p) (hp : p ∈ B) : ∃ z : F, p = Sum.inl z := by
  obtain ⟨U,_,rfl⟩ := A.base_of_left D hb hne hx hy
  obtain ⟨u,_,rfl⟩ := mem_map.mp hp
  exact ⟨u,rfl⟩

theorem pack_sparse (i : A.X M) :
    Set.ncard {j | ∃ x : P, (A.gridPack M D).paired (.inr (i,1)) (.inr (j,x))} ≤
      Fintype.card (Σ r, (A.piece r).I) := by
  let f := fun t : Σ r, (A.piece r).I => A.put t.1 i t.2
  have sub : {j | ∃ x : P, (A.gridPack M D).paired (.inr (i,1)) (.inr (j,x))} ⊆ Set.range f := by
    rintro j ⟨x,B,hb,hi,hj⟩
    obtain ⟨r,U,_,rfl,_⟩ := A.row_at (A.rows_of_right D hb hi) hi
    exact ⟨⟨r,j.1 r⟩,((on_right ..).mp hj).1⟩
  have : (Set.range f).Finite := Set.finite_range _
  refine (Set.ncard_le_ncard sub this).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le).trans (by simp)

end Steiner.Scheme
end
