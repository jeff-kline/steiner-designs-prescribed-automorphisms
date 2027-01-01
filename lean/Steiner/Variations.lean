-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Union

/-! # Vary one cluster independently in each outer block -/

@[expose] public section
namespace Steiner.Ansatz
open Finset Classical

variable {k L m : ℕ} {F H : Type} [Group H] {G : Subgroup H} (D : Ansatz k L m F G)

/-- There are enough outer blocks to cover even the ordered pairs, including the diagonal. -/
theorem outer_size (hm : 2 ≤ m) :
    m ^ 2 ≤ Fintype.card D.outer.blocks * L ^ 2 := by
  let e : D.outer.blocks × Fin L × Fin L → Fin m × Fin m := fun p =>
    (D.enum p.1 p.2.1, D.enum p.1 p.2.2)
  have he : Function.Surjective e := by
    rintro ⟨i,j⟩
    have ex : ∃ B ∈ D.outer.blocks, i ∈ B ∧ j ∈ B := by
      by_cases h : i = j
      · subst j
        obtain ⟨l,_,hl⟩ := exists_mem_ne (s := univ) (by simp; omega) i
        obtain ⟨B,⟨hB,hi,_⟩,_⟩ := D.outer.existsUnique_block i l hl.symm
        exact ⟨B,hB,hi,hi⟩
      obtain ⟨B,hB,_⟩ := D.outer.existsUnique_block i j h
      exact ⟨B,hB⟩
    obtain ⟨B,hB,hi,hj⟩ := ex
    obtain ⟨x,hx⟩ := (D.mem_iff B hB i).mp hi
    obtain ⟨y,hy⟩ := (D.mem_iff B hB j).mp hj
    exact ⟨(⟨B,hB⟩,x,y), Prod.ext hx hy⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, sq] using Fintype.card_le_of_surjective e he

/-- Precompose one coordinate per outer block with a right translation. -/
noncomputable def variation (j : Fin L) (b : D.outer.blocks → H) : Equiv.Perm (Sample m G) :=
  Equiv.mulRight (fun B i => if h : B ∈ D.outer.blocks then
    if i = D.enum B j then
      (⟨Equiv.mulRight (b ⟨B,h⟩), fun _ _ _ => mul_assoc _ _ _⟩ : equivariant G)
    else 1 else 1)

theorem variation_inj [Nonempty (Fin m)] (hk : 3 ≤ k) (hL : k ≤ L) (ω : Sample m G) :
    Function.Injective fun b => D.design (D.variation ⟨0,by omega⟩ b ω) := by
  let j : Fin L := ⟨0,by omega⟩
  let l : Fin L := ⟨1,by omega⟩
  have hjl : j ≠ l := by simp [j,l]
  intro a b hab
  funext T
  obtain ⟨A,⟨hA,hj,hl⟩,_⟩ := D.pattern.existsUnique_block (j,1) (l,1) hjl
  have ha : 1 < (A.erase (j,1)).card := by rw [card_erase_of_mem hj,D.pattern.card_eq _ hA]; omega
  obtain ⟨z,hz,hzl⟩ := exists_mem_ne ha (l,1)
  obtain ⟨hzj,hz⟩ := mem_erase.mp hz
  have hzj' : z.1 ≠ j := fun he => hzj (D.pattern.transversal _ hA _ hz _ hj he)
  let E := fun c => D.patternEmb (D.variation j c ω) T.property
  have same (p : Fin L × H) (hp : p.1 ≠ j) : E a p = E b p := by
    have hne : D.enum T p.1 ≠ D.enum T j := (D.enum_inj _ T.property).ne hp
    simp [E, patternEmb, variation, T.property, hne]
  have hblocks : A.map (E a) = A.map (E b) := by
    apply (D.design (D.variation j b ω)).block_eq ((E a).injective.ne hzl)
    · rw [← show D.design (D.variation j a ω) = D.design (D.variation j b ω) from hab]
      exact Or.inr ⟨_,T.property,A,hA,rfl⟩
    · exact Or.inr ⟨_,T.property,A,hA,rfl⟩
    · exact mem_map_of_mem _ hz
    · exact mem_map_of_mem _ hl
    · rw [same z hzj']
      exact mem_map_of_mem _ hz
    · rw [same (l,1) hjl.symm]
      exact mem_map_of_mem _ hl
  have hm : E a (j,1) ∈ A.map (E b) := hblocks ▸ mem_map_of_mem _ hj
  obtain ⟨p,hp,he⟩ := mem_map.mp hm
  have he' : D.enum T p.1 = D.enum T j ∧
      (D.variation j b ω T (D.enum T p.1)).1 p.2 =
        (D.variation j a ω T (D.enum T j)).1 1 := by
    simpa only [E, patternEmb, Function.Embedding.coeFn_mk, Sum.inr.injEq, Prod.mk.injEq] using he
  have hpj := D.pattern.transversal _ hA _ hp _ hj (D.enum_inj _ T.property he'.1)
  subst p
  have h := he'.2
  simpa [variation, T.property] using h.symm

end Steiner.Ansatz
end
