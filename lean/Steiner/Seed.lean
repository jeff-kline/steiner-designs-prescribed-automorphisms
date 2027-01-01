-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Grid
public import Steiner.Filling
public import Steiner.ReduceSeed

/-! # Seed existence (Lemma 4) -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner
namespace Scheme

variable {k : ℕ} {F P M : Type} [Group P] (A : Scheme k F P) (D : Design F k)

theorem pack_invariant (g : P) (B) (hb : B ∈ (A.gridPack M D).blocks) :
    B.map (shift F (A.X M) g).toEmbedding ∈ (A.gridPack M D).blocks := by
  rcases hb with ⟨U,hU,rfl⟩|⟨r,z,U,hU,rfl⟩
  · exact Or.inl ⟨U,hU,by rw [map_map]; rfl⟩
  · refine Or.inr ⟨r,z,_,(A.piece r).layer.invariant g U hU,?_⟩
    rw [map_map,map_map]
    congr 1
    ext x
    rcases x with x|⟨i,x⟩ <;> rfl

variable [AddCommGroup M]

def move (z : A.X M) : Equiv.Perm (A.V M) :=
  Equiv.sumCongr (Equiv.refl F) (Equiv.prodCongr (Equiv.addLeft z) (Equiv.refl P))

theorem pack_offset (y : A.X M) (B) (hb : B ∈ (A.gridPack M D).blocks) :
    B.map (A.move y).toEmbedding ∈ (A.gridPack M D).blocks := by
  rcases hb with ⟨U,hU,rfl⟩|⟨r,z,U,hU,rfl⟩
  · exact Or.inl ⟨U,hU,by rw [map_map]; rfl⟩
  · refine Or.inr ⟨r,y+z,_,(A.piece r).layer.offset (y.1 r) U hU,?_⟩
    rw [map_map,map_map]
    congr 1
    ext x
    rcases x with x|⟨u,x⟩
    · rfl
    · change (Sum.inr (y + A.put r z u,x) : A.V M) =
        Sum.inr (A.put r (y+z) (y.1 r + u),x)
      rw [A.put_add]

theorem moved_pair (z : A.X M) {x y} (h : (A.gridPack M D).paired x y) :
    (A.gridPack M D).paired (A.move z x) (A.move z y) := by
  obtain ⟨B,hB,hx,hy⟩ := h
  exact ⟨_,A.pack_offset D z B hB,mem_map_of_mem _ hx,mem_map_of_mem _ hy⟩

theorem move_back (z : A.X M) (x) : A.move (-z) (A.move z x) = x := by
  rcases x with x|⟨i,x⟩
  · rfl
  · change (Sum.inr (-z + (z + i),x) : A.V M) = _
    simp

noncomputable def frame (M : Type) [AddCommGroup M] :
    Frame k F (A.X M) P (Fintype.card (Σ r, (A.piece r).I)) where
  toPacking := A.gridPack M D
  closed := fun _ h _ _ hn => A.pack_closed D h hn
  fixed := A.pack_fixed D
  internal := A.pack_internal D
  invariant := A.pack_invariant D
  sparse := A.pack_sparse D
  trans := by
    intro i j
    refine ⟨A.move (j-i),?_,?_⟩
    · change (Sum.inr (j-i+i,(1:P)) : A.V M) = _
      simp
    · intro x y
      refine ⟨fun h => ?_,A.moved_pair D _⟩
      simpa only [move_back] using A.moved_pair D (-(j-i)) h

end Scheme

theorem frames {k : ℕ} (hk : 3 ≤ k) : Frames k := by
  intro P _ _ F _ hf D
  obtain ⟨A⟩ := Scheme.make hk hf
  refine ⟨Fintype.card A.Grid, Fintype.card (Σ r, (A.piece r).I),
    Fintype.card_pos, ?_⟩
  rintro m hm ⟨t,rfl⟩
  have : NeZero t := ⟨fun e => by simp [e] at hm⟩
  exact ⟨A.X (Fin t),inferInstance,by rw [Fintype.card_prod,Fintype.card_fin],
    ⟨A.frame D (Fin t)⟩⟩

theorem seed_of_keevash {k : ℕ} (hk : 3 ≤ k) (input : KeevashInput k) :
    SeedStatement k :=
  seed_of_frames hk (completion_of_keevash hk input) (frames hk)

/-- Unbounded orders given rigidity and the specialized decomposition theorem. -/
theorem babai_of_rigidity_keevash {k : ℕ} (hk : 3 ≤ k) (hR : RigidityStatement k)
    (input : ∀ j, 3 ≤ j → KeevashInput j) : BabaiStatement k :=
  babai_of_halves hk hR (seed_of_keevash hk (input k hk)) (filling_of_keevash hk (input k hk))
    (outer_of_keevash input)

end Steiner
end
