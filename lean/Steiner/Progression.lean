-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.FullStatement
public import Steiner.Seed

/-! # Outer designs at every order in the progression and seeds with at least k fixed points -/

@[expose] public section
open scoped Classical
namespace Steiner

theorem outer_progression {L : ℕ} (hL : 3 ≤ L) (input : KeevashInput L) :
    ∃ n₀ : ℕ, ∀ m ≥ n₀, m ≡ 1 [MOD L * (L - 1)] → Nonempty (Design (Fin m) L) := by
  obtain ⟨n,h⟩ := completion_of_keevash hL input Unit (Subsingleton.elim _ _) 0
  refine ⟨n+1, fun m hm hmod => ?_⟩
  have hd := (Nat.modEq_iff_dvd' (show 1 ≤ m by omega)).mp hmod.symm
  have he : 2 * L.choose 2 = L * (L-1) := by
    have hl : L - 1 + 1 = L := by omega
    simpa only [hl, Nat.choose_one_right, Nat.reduceAdd, mul_comm 2] using
      (Nat.add_one_mul_choose_eq (L-1) 1).symm
  refine design_of_partition (h m (by omega) _ (allTags_valid Unit) (allTags_undamaged Unit) ?_ ?_)
  · intro i
    rw [allTags_degree]
    exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left _ _) hd) _
  · rw [allTags_card, he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

theorem FullStatement.babai {k : ℕ} (h : FullStatement k) (hk : 3 ≤ k) : BabaiStatement k := by
  intro G _ _ N
  obtain ⟨f,u,L,c,M,_,hu,hL,_,hh⟩ := h G
  obtain ⟨m,hm,hd,_⟩ := large_one_mod (max (max M N) 1) (L * (L-1)) 1
    (Nat.mul_pos (by omega) (by omega)) (by decide)
  obtain ⟨V,inst,_,C,hv,_,hc,ha,_⟩ := hh m (by omega) ((Nat.modEq_iff_dvd' (by omega : 1 ≤ m)).mpr hd).symm
  have hpos : (0 : ℝ) < C.card := lt_of_lt_of_le (Real.exp_pos _) hc
  obtain ⟨D,hD⟩ := Finset.card_pos.mp (show 0 < C.card by exact_mod_cast hpos)
  have hmu : m ≤ m*u := Nat.le_mul_of_pos_right _ (by omega)
  let e := Fintype.equivFin V
  obtain ⟨i⟩ := (ha D hD).1
  exact ⟨Fintype.card V, by omega, D.transport e,
    ⟨(MulEquiv.subgroupCongr (D.aut_transport e)).trans
      ((e.permCongrHom.subgroupMap D.aut).symm.trans i)⟩⟩

/-- Retain the lower bound on the size of the fixed design in the frame construction. -/
theorem large_seed {k : ℕ} (hk : 3 ≤ k) (input : KeevashInput k)
    (G : Type) [Group G] [Finite G] :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (U : Subgroup H) (F : Type) (_ : Fintype F),
      k ≤ Fintype.card F ∧ Nonempty (U ≃* G) ∧ commutator H = ⊤ ∧ k < Fintype.card H ∧
      3 ≤ U.index ∧ Nonempty (Seed k F U) := by
  have comp := completion_of_keevash hk input
  let := Fintype.ofFinite G
  obtain ⟨P,_,_,e,he,hp⟩ := perfect_extension G
  have h1 : commutator Unit = ⊤ := Subsingleton.elim _ _
  obtain ⟨N,hN⟩ := comp Unit h1 0
  obtain ⟨f,hf,hd,ht⟩ := large_one_mod (max (max N k) (Fintype.card P)) (k-1) (2*k.choose 2)
    (by omega) (Nat.mul_pos (by decide) (Nat.choose_pos (by omega)))
  obtain ⟨D0⟩ := design_of_partition
    (hN f (max_le_iff.mp (max_le_iff.mp hf).1).1 _ (allTags_valid Unit) (allTags_undamaged Unit)
      (fun i => by rw [allTags_degree]; exact dvd_mul_of_dvd_left hd _)
      (by rw [allTags_card]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ht _) _))
  obtain ⟨D,δ,hD,hframe⟩ := frames hk P (Fin f) (by rw [Fintype.card_fin]; exact (max_le_iff.mp hf).2) D0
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
    by rw [Fintype.card_fin]; exact (max_le_iff.mp (max_le_iff.mp hf).1).2,
    ⟨(MonoidHom.ofInjective (intoProd_inj (Q := Q) he)).symm⟩,perfect_product hp hq,
    ?_,index_bound e he (by omega),⟨A.seed C b e⟩⟩
  rw [Fintype.card_prod]
  exact lt_of_lt_of_le (by omega : k < Fintype.card Q)
    (Nat.le_mul_of_pos_left _ Fintype.card_pos)

end Steiner
end
