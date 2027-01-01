-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions

/-!
# The conjecture follows from the two halves

This checks that the interface in `Definitions` is sufficient. It proves neither half.
-/

@[expose] public section

namespace Steiner

/-- Move a design along a bijection of the points. -/
def Design.transport {V W : Type*} {k : ℕ} (D : Design V k) (e : V ≃ W) : Design W k where
  blocks := {B | B.map e.symm.toEmbedding ∈ D.blocks}
  card_eq B hB := by
    have := D.card_eq _ hB
    rwa [Finset.card_map] at this
  existsUnique_block x y hxy := by
    obtain ⟨B, ⟨hB, hx, hy⟩, hu⟩ := D.existsUnique_block (e.symm x) (e.symm y)
      (fun h => hxy (e.symm.injective h))
    have back : ∀ C : Finset V, (C.map e.toEmbedding).map e.symm.toEmbedding = C := fun C => by
      ext z; simp
    have forth : ∀ C : Finset W, (C.map e.symm.toEmbedding).map e.toEmbedding = C := fun C => by
      ext z; simp
    refine ⟨B.map e.toEmbedding, ⟨?_, ?_, ?_⟩, ?_⟩
    · change (B.map e.toEmbedding).map e.symm.toEmbedding ∈ D.blocks
      rw [back]; exact hB
    · exact Finset.mem_map.mpr ⟨_, hx, by simp⟩
    · exact Finset.mem_map.mpr ⟨_, hy, by simp⟩
    · rintro C ⟨hC, hCx, hCy⟩
      rw [← hu (C.map e.symm.toEmbedding)
        ⟨hC, Finset.mem_map_of_mem _ hCx, Finset.mem_map_of_mem _ hCy⟩, forth]

theorem Design.aut_transport {V W : Type*} {k : ℕ} (D : Design V k) (e : V ≃ W) :
    (D.transport e).aut = D.aut.map e.permCongrHom.toMonoidHom := by
  have key : ∀ (τ : Equiv.Perm V) (B : Finset W),
      (B.map (e.permCongr τ).toEmbedding).map e.symm.toEmbedding =
        (B.map e.symm.toEmbedding).map τ.toEmbedding := fun τ B => by
    rw [Finset.map_map, Finset.map_map]
    congr 1
    ext x
    simp
  ext σ
  constructor
  · intro h
    refine ⟨e.permCongr.symm σ, fun B => ?_, e.permCongr.apply_symm_apply σ⟩
    have h1 := h (B.map e.toEmbedding)
    have h2 := key (e.permCongr.symm σ) (B.map e.toEmbedding)
    have h3 : (B.map e.toEmbedding).map e.symm.toEmbedding = B := by ext z; simp
    rw [e.permCongr.apply_symm_apply, h3] at h2
    change ((B.map e.toEmbedding).map σ.toEmbedding).map e.symm.toEmbedding ∈ D.blocks ↔
      (B.map e.toEmbedding).map e.symm.toEmbedding ∈ D.blocks at h1
    rwa [h2, h3] at h1
  · rintro ⟨τ, hτ, rfl⟩ B
    change (B.map (e.permCongr τ).toEmbedding).map e.symm.toEmbedding ∈ D.blocks ↔
      B.map e.symm.toEmbedding ∈ D.blocks
    rw [key]
    exact hτ _

theorem leftAction_injective (F ι H : Type*) [Group H] [Nonempty ι] :
    Function.Injective (leftAction F ι H) := by
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrArg (fun σ : Equiv.Perm (F ⊕ (ι × H)) => σ (Sum.inr (i, 1))) h
  simpa [leftAction] using this

/-- **Theorem 1, first sentence, from the two halves.** -/
theorem babai_of_halves {k : ℕ} (hk : 3 ≤ k) (hR : RigidityStatement k) (hS : SeedStatement k)
    (hF : FillingStatement k) (hO : OuterStatement) : BabaiStatement k := by
  intro G₀ _ _ N
  obtain ⟨H, _, _, G, F, _, ⟨e⟩, hperf, hcard, hidx, ⟨S⟩⟩ := hS G₀
  obtain ⟨L, hkL, E, hE⟩ := hF H hperf
  obtain ⟨m₀, hm⟩ := hR H G F L hcard hidx hkL S E hE
  obtain ⟨m, hmN, hT⟩ := hO L (hk.trans hkL) (max (max m₀ N) 1)
  have h1 : 1 ≤ m := (le_max_right _ _).trans hmN
  have h2 : m₀ ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hmN
  have h3 : N ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hmN
  obtain ⟨D, hD⟩ := hm m h2 hT
  have : Nonempty (Fin m) := ⟨⟨0, h1⟩⟩
  refine ⟨Fintype.card (F ⊕ (Fin m × H)), ?_, D.transport (Fintype.equivFin _), ⟨?_⟩⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : m * 1 ≤ m * Fintype.card H := Nat.mul_le_mul_left m Fintype.card_pos
    omega
  · have i1 := MulEquiv.subgroupCongr (D.aut_transport (Fintype.equivFin (F ⊕ (Fin m × H))))
    have i2 := (Fintype.equivFin (F ⊕ (Fin m × H))).permCongrHom.subgroupMap D.aut
    have i3 := MulEquiv.subgroupCongr hD
    have i4 := G.equivMapOfInjective _ (leftAction_injective F (Fin m) H)
    exact ((i1.trans i2.symm).trans i3).trans (i4.symm.trans e)

end Steiner

end
