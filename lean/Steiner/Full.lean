-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Progression
public import Steiner.IsoCount
public import Steiner.Variations
public import Steiner.Half
public import Steiner.CountGrowth

/-! # Theorem 1 and Corollary 6, conditional only on the specialized Keevash input -/

@[expose] public section
namespace Steiner
open Finset Classical

/-- The full progression, action and exponential count of pairwise nonisomorphic designs. -/
theorem full_of_keevash (input : ∀ j, 3 ≤ j → KeevashInput j) {k : ℕ} (hk : 3 ≤ k) :
    FullStatement k := by
  intro G₀ _ _
  obtain ⟨H,_,_,G,F,_,hf,⟨e⟩,hp,hH,hG,⟨seed⟩⟩ := large_seed hk (input k hk) G₀
  obtain ⟨L,hL,E,hE⟩ := filling_of_keevash hk (input k hk) H hp
  obtain ⟨n₀,ho⟩ := outer_progression (hk.trans hL) (input L (hk.trans hL))
  let f := Fintype.card F
  let h := Fintype.card H
  obtain ⟨c,M,hc,hgrowth⟩ := count_growth k f h L (by unfold h; omega) (by omega)
  refine ⟨f,h,L,c,n₀ + M + 2*L + 10*(f+k),hf,hH.le,hL,hc,?_⟩
  intro m hm hmod
  obtain ⟨outer⟩ := ho m (by omega) hmod
  let i₀ : Fin m := ⟨0,by omega⟩
  have : Nonempty (Fin m) := ⟨i₀⟩
  let D : Ansatz k L m F G :=
    { seed := seed
      pattern := E
      rigid := hE
      outer := outer
      enum := fun B => if hB : B.card = L then B.orderEmbOfFin hB else fun _ => i₀
      enum_inj := fun B hB => by
        rw [dite_eq_left (outer.card_eq B hB)]
        exact (B.orderEmbOfFin _).injective
      mem_iff := fun B hB i => by
        rw [dite_eq_left (outer.card_eq B hB)]
        have := Finset.range_orderEmbOfFin B (outer.card_eq B hB)
        rw [← Finset.mem_coe, ← this]
        rfl }
  let v := f + m*h
  obtain ⟨N,hN,hu,hbound⟩ := hgrowth m (by omega) v rfl
  obtain ⟨s,hs,hgood⟩ := D.half_good hk hH hG hL (by omega) (by change 10*(f+k) ≤ m; omega)
    (v := v) rfl hN hu
  obtain ⟨C,hC,hmem,hiso⟩ := many_classes D.design s hs
    (D.variation ⟨0,by omega⟩) (D.variation_inj hk hL)
  have hv : Fintype.card (F ⊕ (Fin m × H)) = v := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  let S : Finset (F ⊕ (Fin m × H)) := univ.image Sum.inl
  refine ⟨_,inferInstance,S,C,hv,?_,?_,?_,hiso⟩
  · unfold S
    rw [card_image_of_injective _ Sum.inl_injective, card_univ]
  · rw [Fintype.card_fun, hv] at hC
    exact hbound _ _ (D.outer_size (by omega)) hC
  · intro d hd
    obtain ⟨ω,hω,rfl⟩ := hmem d hd
    have he := hgood ω hω
    have i := G.equivMapOfInjective _ (leftAction_injective F (Fin m) H)
    exact ⟨⟨(MulEquiv.subgroupCongr he).trans (i.symm.trans e)⟩, D.fixedFree ω he⟩

end Steiner
end
