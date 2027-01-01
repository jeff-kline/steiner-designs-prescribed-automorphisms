-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Join
public import Steiner.Overgroup
public import Steiner.Assembly

/-! # Reduction of the seed to the partial construction -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner

/-- It suffices to construct frames on all multiples of a fixed number of indices.
The degree bound is independent of that multiple. -/
def Frames (k : ℕ) : Prop :=
  ∀ (P : Type) [Group P] [Fintype P] (F : Type) [Fintype F],
    Fintype.card P ≤ Fintype.card F → Design F k →
    ∃ D Δ : ℕ, 0 < D ∧ ∀ m : ℕ, 0 < m → D ∣ m →
      ∃ (I : Type) (_ : Fintype I), Fintype.card I = m ∧ Nonempty (Frame k F I P Δ)

variable {k Δ n : ℕ} {P Q I F G : Type} [Group P] [Group Q] [Group G]

def intoProd (e : G →* P) (Q : Type) [Group Q] : G →* (P × Q) :=
  e.prod 1

theorem intoProd_inj {e : G →* P} (he : Function.Injective e) :
    Function.Injective (intoProd e Q) := fun _ _ h => he (congrArg Prod.fst h)

noncomputable def Frame.seed (A : Frame k F I P Δ) {r : Fin n ≃ I}
    (C : TagFamily k (A.missing r)) (b : I ≃ Q) (e : G →* P) :
    Seed k F (intoProd e Q).range := by
  let t : (F ⊕ I × P) ≃ (F ⊕ P × Q) :=
    Equiv.sumCongr (Equiv.refl F) ((Equiv.prodComm I P).trans
      (Equiv.prodCongr (Equiv.refl P) b))
  refine ⟨(A.join C).transport t, ?_, ?_⟩
  · intro B hB x y hne hx hy p hp
    change B.map t.symm.toEmbedding ∈ (A.join C).blocks at hB
    obtain ⟨z,hz⟩ := A.join_closed C _ hB x y hne
      (mem_map_of_mem t.symm.toEmbedding hx) (mem_map_of_mem t.symm.toEmbedding hy)
      _ (mem_map_of_mem t.symm.toEmbedding hp)
    exact ⟨z,t.symm.injective hz⟩
  · rintro _ ⟨g,rfl⟩
    rw [Design.aut_transport]
    refine ⟨_, A.join_invariant C (e g), ?_⟩
    ext p
    rcases p with p | ⟨x,y⟩
    · rfl
    · change (Sum.inr (e g * x,b (b.symm y)) : F ⊕ P × Q) =
        Sum.inr (e g * x,1*y)
      simp

theorem index_bound [Fintype G] [Fintype P] [Fintype Q] (e : G →* P)
    (he : Function.Injective e) (hq : 3 ≤ Fintype.card Q) :
    3 ≤ (intoProd e Q).range.index := by
  have h := (intoProd e Q).range.card_mul_index
  have eq := Nat.card_congr (MonoidHom.ofInjective (intoProd_inj (Q := Q) he)).toEquiv
  rw [← eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_prod] at h
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  rw [h]
  exact Nat.mul_le_mul (Fintype.card_le_of_injective e he) hq

theorem seed_of_frames (hk : 3 ≤ k) (comp : CompletionStatement k)
    (frames : Frames k) : SeedStatement k := by
  intro G group fin
  let := Fintype.ofFinite G
  obtain ⟨P,_,_,e,he,hp⟩ := perfect_extension G
  have h1 : commutator Unit = ⊤ := Subsingleton.elim _ _
  obtain ⟨N,hN⟩ := comp Unit h1 0
  obtain ⟨f,hf,hd,ht⟩ := large_one_mod (max N (Fintype.card P)) (k-1) (2*k.choose 2)
    (by omega) (Nat.mul_pos (by decide) (Nat.choose_pos (by omega)))
  obtain ⟨D0⟩ := design_of_partition
    (hN f (max_le_iff.mp hf).1 _ (allTags_valid Unit) (allTags_undamaged Unit)
      (fun i => by rw [allTags_degree]; exact dvd_mul_of_dvd_left hd _)
      (by rw [allTags_card]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht _) _))
  obtain ⟨D,δ,hD,hframe⟩ := frames P (Fin f) (by rw [Fintype.card_fin]; exact (max_le_iff.mp hf).2) D0
  obtain ⟨M,hM⟩ := comp P hp δ
  have hb : 0 < k-1 := by omega
  have hc : 0 < 2*k.choose 2 := Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  obtain ⟨Q,_,_,hq,hsize,hdiv⟩ :=
    large_perfect (D * ((k-1) * (2*k.choose 2))) (max M (k+1)) (by positivity)
  obtain ⟨I,_,hi,⟨A⟩⟩ := hframe _ Fintype.card_pos (dvd_trans (dvd_mul_right _ _) hdiv)
  let b : I ≃ Q := Fintype.equivOfCardEq hi
  let r := (Fintype.equivFin Q).symm.trans b.symm
  have hdiv' := dvd_trans (dvd_mul_left _ _) hdiv
  have fp : 0 < f := lt_of_lt_of_le Fintype.card_pos (max_le_iff.mp hf).2
  obtain ⟨C⟩ := family_of_partitions (A.finish r (b.symm 1) (by simpa) (by simpa)
    (dvd_trans (dvd_mul_right _ _) hdiv') (dvd_trans (dvd_mul_left _ _) hdiv')
    (hM _ (max_le_iff.mp hsize).1))
  refine ⟨P × Q,inferInstance,inferInstance,(intoProd e Q).range,Fin f,inferInstance,
    ⟨(MonoidHom.ofInjective (intoProd_inj (Q := Q) he)).symm⟩,perfect_product hp hq,
    ?_,index_bound e he (by omega),⟨A.seed C b e⟩⟩
  rw [Fintype.card_prod]
  exact lt_of_lt_of_le (by omega : k < Fintype.card Q)
    (Nat.le_mul_of_pos_left _ Fintype.card_pos)

end Steiner
end
