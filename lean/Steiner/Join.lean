-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Packing
public import Steiner.Develop

/-! # Completing the partial seed by development -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner
namespace Frame
variable {n k Δ : ℕ} {F I P : Type} [Group P]

def incl (F P : Type) (e : Fin n ≃ I) : (Fin n × P) ↪ (F ⊕ I × P) :=
  ⟨fun p => Sum.inr (e p.1,p.2), fun _ _ h =>
    Prod.ext (e.injective (Prod.mk.inj (Sum.inr.inj h)).1) (Prod.mk.inj (Sum.inr.inj h)).2⟩

omit [Group P] in
@[simp] theorem mem_incl (e : Fin n ≃ I) (B : Finset (Fin n × P)) (i : I) (x : P) :
    Sum.inr (i,x) ∈ B.map (incl F P e) ↔ (e.symm i,x) ∈ B := by
  rw [mem_map]
  constructor
  · rintro ⟨⟨j,y⟩,hj,eq⟩
    change Sum.inr (e j,y) = (Sum.inr (i,x) : F ⊕ I × P) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
    simpa
  · intro h
    exact ⟨_,h,by change Sum.inr (e (e.symm i),x) = _; simp⟩

omit [Group P] in
@[simp] theorem fixed_out (e : Fin n ≃ I) (B : Finset (Fin n × P)) (p : F) :
    Sum.inl p ∉ B.map (incl F P e) := by
  intro h
  obtain ⟨x,_,he⟩ := mem_map.mp h
  exact Sum.inl_ne_inr he.symm

variable (A : Frame k F I P Δ) {e : Fin n ≃ I} (C : TagFamily k (A.missing e))

def extra : Set (Finset (F ⊕ I × P)) :=
  {B | ∃ R ∈ C.blocks, B = R.map (incl F P e)}

theorem no_old {B} (hb : B ∈ A.extra C) {x y} (hx : x ∈ B) (hy : y ∈ B)
    (hne : x ≠ y) : ¬ A.paired x y := by
  obtain ⟨R,hr,rfl⟩ := hb
  obtain ⟨⟨i,u⟩,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨⟨j,v⟩,hj,rfl⟩ := mem_map.mp hy
  have hij : i ≠ j := fun h => hne (congrArg (incl F P e) (C.transv _ hr _ hi _ hj h))
  have h := (C.pair_mem hr hi hj hij).2
  intro ht
  have he := A.translate (i := e i) (j := e j) (x := u) (y := v) u⁻¹ ht
  apply h
  simpa using he

theorem exact_cross {i j : I} {u v : P} (hne : i ≠ j)
    (h : ¬ A.paired (.inr (i,u)) (.inr (j,v))) :
    ∃! B, B ∈ A.extra C ∧ Sum.inr (i,u) ∈ B ∧ Sum.inr (j,v) ∈ B := by
  have ht : (e.symm i,e.symm j,u⁻¹*v) ∈ A.missing e := by
    refine ⟨e.symm.injective.ne hne,fun he => h ?_⟩
    change A.paired (.inr (e (e.symm i),1)) (.inr (e (e.symm j),u⁻¹*v)) at he
    simpa using A.translate u he
  obtain ⟨R,⟨hr,hi,hj⟩,uniq⟩ := C.pair_unique ht
  refine ⟨R.map (incl F P e),⟨⟨R,hr,rfl⟩,(mem_incl ..).mpr hi,(mem_incl ..).mpr hj⟩,?_⟩
  rintro _ ⟨⟨S,hs,rfl⟩,hu,hv⟩
  rw [uniq S ⟨hs,(mem_incl ..).mp hu,(mem_incl ..).mp hv⟩]

theorem exact_new {x y} (hne : x ≠ y) (h : ¬ A.paired x y) :
    ∃! B, B ∈ A.extra C ∧ x ∈ B ∧ y ∈ B := by
  rcases x with x|⟨i,u⟩
  · exact (h (A.fixed x _ hne)).elim
  rcases y with y|⟨j,v⟩
  · exact (h (A.toPacking.symm (A.fixed y _ hne.symm))).elim
  apply A.exact_cross C _ h
  rintro rfl
  exact h (A.internal i u v (fun he => hne (by rw [he])))

def join : Design (F ⊕ I × P) k where
  blocks := A.blocks ∪ A.extra C
  card_eq := by
    rintro B (hb|⟨R,hr,rfl⟩)
    · exact A.size B hb
    · rw [card_map, C.card_eq _ hr]
  existsUnique_block := by
    intro x y hne
    by_cases h : A.paired x y
    · obtain ⟨B,hb,hx,hy⟩ := h
      refine ⟨B,⟨Or.inl hb,hx,hy⟩,?_⟩
      rintro D ⟨hd|hd,hu,hv⟩
      · exact A.uniq _ hd _ hb _ hu _ hv hne hx hy
      · exact (A.no_old C hd hu hv hne ⟨B,hb,hx,hy⟩).elim
    · obtain ⟨B,⟨hb,hx,hy⟩,uniq⟩ := A.exact_new C hne h
      refine ⟨B,⟨Or.inr hb,hx,hy⟩,?_⟩
      rintro D ⟨hd|hd,hu,hv⟩
      · exact (h ⟨D,hd,hu,hv⟩).elim
      · exact uniq _ ⟨hd,hu,hv⟩

theorem join_closed : ∀ B ∈ (A.join C).blocks, ∀ x y : F, x ≠ y →
    Sum.inl x ∈ B → Sum.inl y ∈ B → ∀ p ∈ B, ∃ z : F, p = Sum.inl z := by
  rintro B (hb|⟨R,hr,rfl⟩) x y hne hx hy
  · exact A.closed _ hb _ _ hne hx hy
  · exact (fixed_out _ _ _ hx).elim

theorem join_forward (g : P) (B) (hb : B ∈ (A.join C).blocks) :
    B.map (shift F I g).toEmbedding ∈ (A.join C).blocks := by
  rcases hb with hb|⟨R,hr,rfl⟩
  · exact Or.inl (A.invariant g B hb)
  · refine Or.inr ⟨_,C.invariant g R hr,?_⟩
    rw [map_map,map_map]
    rfl

theorem join_invariant (g : P) : shift F I g ∈ (A.join C).aut := by
  intro B
  refine ⟨fun h => ?_, A.join_forward C g B⟩
  have r := A.join_forward C g⁻¹ _ h
  have he : (shift F I g).toEmbedding.trans (shift F I g⁻¹).toEmbedding =
      Function.Embedding.refl _ := by
    ext p
    rcases p with p|⟨i,x⟩
    · rfl
    · change (Sum.inr (i,g⁻¹*(g*x)) : F ⊕ I × P) = _
      simp
  rwa [map_map,he,map_refl] at r

end Frame
end Steiner
end
