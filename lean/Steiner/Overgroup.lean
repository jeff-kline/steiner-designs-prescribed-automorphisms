-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions

/-! # Two perfect groups for the seed -/

@[expose] public section
open scoped Classical
open Equiv
namespace Steiner

/-- Embed an arbitrary finite group by the doubled regular action. -/
theorem perfect_extension (G : Type) [Group G] [Finite G] :
    ∃ (P : Type) (_ : Group P) (_ : Fintype P) (e : G →* P),
      Function.Injective e ∧ commutator P = ⊤ := by
  let := Fintype.ofFinite G
  let X := (G ⊕ G) ⊕ Fin 5
  let f (g : G) : Equiv.Perm X :=
    Equiv.Perm.sumCongr (Equiv.Perm.sumCongr (Equiv.mulLeft g) (Equiv.mulLeft g)) 1
  have hf (g : G) : f g ∈ alternatingGroup X := by
    rw [Equiv.Perm.mem_alternatingGroup]
    unfold f
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
    exact Int.units_mul_self _
  let e : G →* alternatingGroup X := {
    toFun := fun g => ⟨f g,hf g⟩
    map_one' := by
      apply Subtype.ext
      ext x
      rcases x with (x|x)|x <;> simp [f]
    map_mul' := by
      intro a b
      apply Subtype.ext
      ext x
      rcases x with (x|x)|x
      · exact congrArg (fun z : G => (Sum.inl (Sum.inl z) : X)) (mul_assoc a b x)
      · exact congrArg (fun z : G => (Sum.inl (Sum.inr z) : X)) (mul_assoc a b x)
      · rfl }
  refine ⟨alternatingGroup X, inferInstance, inferInstance, e, ?_,
    commutator_alternatingGroup_eq_top (by simp [X, Nat.card_eq_fintype_card])⟩
  intro a b h
  have he := congrArg (fun g : alternatingGroup X =>
    (g : Equiv.Perm X) (.inl (.inl (1 : G)))) h
  change (Sum.inl (Sum.inl (a*1)) : X) = Sum.inl (Sum.inl (b*1)) at he
  simpa using he

theorem perfect_product {P Q : Type} [Group P] [Group Q] (hp : commutator P = ⊤)
    (hq : commutator Q = ⊤) : commutator (P × Q) = ⊤ := by
  have hh := Subgroup.commutator_prod_prod (⊤ : Subgroup P) ⊤ (⊤ : Subgroup Q) ⊤
  rw [Subgroup.top_prod_top] at hh
  change commutator (P × Q) = (commutator P).prod (commutator Q) at hh
  rw [hh,hp,hq,Subgroup.top_prod_top]

/-- The size of the second perfect group can absorb arbitrary divisibility constraints. -/
theorem large_perfect (D N : ℕ) (hd : 0 < D) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q), commutator Q = ⊤ ∧
      N ≤ Fintype.card Q ∧ D ∣ Fintype.card Q := by
  let j := 2 * (D * (N + 1)) + 5
  have hj : 5 ≤ j := by unfold j; omega
  let : Nontrivial (Fin j) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hj' : 2 * (D * (N+1)) ∣ j.factorial :=
    Nat.dvd_factorial (by positivity) (by unfold j; omega)
  have hc : D * (N+1) ∣ Fintype.card (alternatingGroup (Fin j)) := by
    apply (mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rwa [two_mul_card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  refine ⟨alternatingGroup (Fin j),inferInstance,inferInstance,
    commutator_alternatingGroup_eq_top (by simpa using hj), ?_,
    dvd_trans (dvd_mul_right _ _) hc⟩
  exact le_trans (Nat.le_succ N) ((Nat.le_mul_of_pos_left _ hd).trans
    (Nat.le_of_dvd Fintype.card_pos hc))

end Steiner
end
