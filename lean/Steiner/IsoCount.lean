-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.FullStatement

/-! # Counting unlabelled designs by independent changes of coordinates -/

@[expose] public section
namespace Steiner
open Finset Classical

variable {V : Type} {k : ℕ}

private theorem transport_id (D : Design V k) : D.transport (Equiv.refl V) = D := by
  cases D
  simp [Design.transport]

private theorem transport_trans (D : Design V k) (σ τ : Equiv.Perm V) :
    (D.transport σ).transport τ = D.transport (σ.trans τ) := by
  simp only [Design.transport, Set.mem_ofPred_eq, map_map]
  rfl

/-- Independent variations of a sample distinguish labelled designs. If half the samples
are good, there are at least as many good isomorphism classes as variations divided by 2v!. -/
theorem many_classes {Ω β : Type} [Fintype Ω] [Nonempty Ω] [Fintype β] [Fintype V]
    (D : Ω → Design V k) (s : Finset Ω) (hs : Fintype.card Ω ≤ 2 * s.card)
    (t : β → Equiv.Perm Ω) (ht : ∀ ω, Function.Injective fun b => D (t b ω)) :
    ∃ C : Finset (Design V k), Fintype.card β ≤ 2 * C.card * (Fintype.card V).factorial ∧
      (∀ d ∈ C, ∃ ω ∈ s, D ω = d) ∧
      ∀ d ∈ C, ∀ e ∈ C, ∀ σ : Equiv.Perm V, d.transport σ = e → d = e := by
  let R : Setoid s := {
    r := fun a b => ∃ σ : Equiv.Perm V, (D a).transport σ = D b
    iseqv := {
      refl := fun a => ⟨Equiv.refl V, transport_id _⟩
      symm := by
        rintro a b ⟨σ,h⟩
        refine ⟨σ.symm, ?_⟩
        rw [← h, transport_trans, Equiv.self_trans_symm, transport_id]
      trans := by
        rintro a b c ⟨σ,h⟩ ⟨τ,h'⟩
        exact ⟨σ.trans τ, by rw [← transport_trans, h, h']⟩ } }
  let Q := Quotient R
  let : Fintype Q := Fintype.ofFinite _
  let q : s → Q := Quotient.mk R
  let rep : Q → Design V k := fun z => D z.out
  have uniq (a b : Q) (σ : Equiv.Perm V) (h : (rep a).transport σ = rep b) : a = b := by
    have he : q a.out = q b.out := Quotient.sound ⟨σ,h⟩
    simpa only [q, Quotient.out_eq] using he
  have inj : Function.Injective rep := fun a b h =>
    uniq a b (Equiv.refl V) ((transport_id _).trans h)
  have exists_perm (a : s) : ∃ σ : Equiv.Perm V, (rep (q a)).transport σ = D a :=
    Quotient.exact (Quotient.out_eq (q a))
  choose σ hσ using exists_perm
  -- Store the untwisted sample, its original class and the labelling of that class.
  let code : s × β → Ω × Q × Equiv.Perm V := fun p =>
    ((t p.2).symm p.1, q p.1, σ p.1)
  have hc : Function.Injective code := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    change ((t i).symm a, q a, σ a) = ((t j).symm b, q b, σ b) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hw,hq,hp⟩ := h
    have hd : D a = D b := by rw [← hσ a, ← hσ b, hq, hp]
    have hij : i = j := by
      apply ht ((t i).symm a)
      simp only [Equiv.apply_symm_apply]
      rw [hw, Equiv.apply_symm_apply, hd]
    subst j
    exact Prod.ext (Subtype.ext ((t i).symm.injective hw)) rfl
  refine ⟨univ.image rep, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ]
    have h := Fintype.card_le_of_injective code hc
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_coe] at h
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Ω))
    calc Fintype.card Ω * Fintype.card β ≤ 2 * s.card * Fintype.card β :=
            Nat.mul_le_mul_right _ hs
      _ = 2 * (s.card * Fintype.card β) := by ring
      _ ≤ 2 * (Fintype.card Ω * (Fintype.card Q * (Fintype.card V).factorial)) :=
            Nat.mul_le_mul_left _ h
      _ = _ := by ring
  · intro d hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact ⟨_, a.out.property, rfl⟩
  · intro d hd e he τ h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    exact congrArg rep (uniq _ _ τ h)

end Steiner
end
