-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions

/-!
# First proved steps of the rigidity half

The algebra of Lemma 5, the centralizer identity (1), and the assembly of the main statement from
the two halves.
-/

@[expose] public section

namespace Steiner

/-- The last step of Lemma 5: permutations that respect every matching along a path are one common
left translation. -/
theorem path_translation {H : Type*} [Group H] {L : ℕ} (hL : 0 < L)
    (τ : Fin (L + 1) → Equiv.Perm H)
    (h : ∀ (i : Fin L) (x d : H), τ i.succ (x * d) = τ i.castSucc x * d) :
    ∃ a : H, ∀ i x, τ i x = a * x := by
  have step : ∀ i : Fin L, τ i.succ = τ i.castSucc := fun i => by
    ext x; simpa using h i x 1
  have all : ∀ i, τ i = τ 0 := fun i =>
    Fin.induction (motive := fun i => τ i = τ 0) rfl (fun i hi => (step i).trans hi) i
  refine ⟨τ 0 1, fun i x => ?_⟩
  have := h ⟨0, hL⟩ 1 x
  rw [all, all] at this
  rw [all i]
  simpa using this

/-- The nontrivial half of (1): a permutation of `H` that commutes with every `G`-equivariant
permutation is left multiplication by an element of `G`, when `G` has index at least three. -/
theorem centralizer_equivariant {H : Type*} [Group H] (G : Subgroup H) (hG : 3 ≤ G.index)
    (σ : Equiv.Perm H)
    (h : ∀ π : Equiv.Perm H, (∀ g ∈ G, ∀ x, π (g * x) = g * π x) → ∀ x, σ (π x) = π (σ x)) :
    ∃ g ∈ G, ∀ x, σ x = g * x := by
  classical
  have tr : ∀ x, σ x = σ 1 * x := fun x => by
    simpa using h (Equiv.mulRight x) (fun g _ y => by simp [mul_assoc]) 1
  refine ⟨σ 1, ?_, tr⟩
  by_contra ha
  set a := σ 1 with ha'
  -- a third coset
  obtain ⟨c, hc1, hc2⟩ : ∃ c : H, c ∉ G ∧ c * a⁻¹ ∉ G := by
    by_contra hcon
    push Not at hcon
    have hle : G.index ≤ 2 := by
      have hs : Function.Surjective (fun b : Bool => (QuotientGroup.mk (cond b 1 a⁻¹) : H ⧸ G)) := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H z =>
          by_cases hz : z ∈ G
          · exact ⟨true, by simpa [QuotientGroup.eq] using hz⟩
          · refine ⟨false, ?_⟩
            have := hcon z⁻¹ (fun h' => hz (by simpa using G.inv_mem h'))
            have h2 := G.inv_mem this
            simp only [mul_inv_rev, inv_inv] at h2
            simpa [QuotientGroup.eq] using h2
      have := Nat.card_le_card_of_surjective _ hs
      simpa [Subgroup.index] using this
    omega
  have hac : a * c⁻¹ ∉ G := fun h' => hc2 (by simpa using G.inv_mem h')
  -- exchange the cosets `G a` and `G c`, fix everything else
  let f : H → H := fun x =>
    if x * a⁻¹ ∈ G then x * a⁻¹ * c else if x * c⁻¹ ∈ G then x * c⁻¹ * a else x
  have hf : Function.Involutive f := by
    intro x
    by_cases h1 : x * a⁻¹ ∈ G
    · have h2 : x * a⁻¹ * c * a⁻¹ ∉ G := fun h' => hc2 (by
        have := G.mul_mem (G.inv_mem h1) h'
        simpa [mul_assoc] using this)
      simp [f, h1, h2]
    · by_cases h3 : x * c⁻¹ ∈ G
      · simp [f, h1, h3]
      · simp [f, h1, h3]
  let π : Equiv.Perm H := Function.Involutive.toPerm f hf
  have hπ : ∀ x, π x = f x := fun _ => rfl
  have heq : ∀ g ∈ G, ∀ x, π (g * x) = g * π x := by
    intro g hg x
    have e : ∀ b : H, g * x * b⁻¹ ∈ G ↔ x * b⁻¹ ∈ G := fun b => by
      rw [mul_assoc]; exact G.mul_mem_cancel_left hg
    simp only [hπ, f, e]
    split_ifs <;> simp [mul_assoc]
  have h1 : f 1 = 1 := by
    have h2 : a⁻¹ ∉ G := fun h' => ha (by simpa using G.inv_mem h')
    have h3 : c⁻¹ ∉ G := fun h' => hc1 (by simpa using G.inv_mem h')
    simp [f, h2, h3]
  have h2 : f a = c := by simp [f]
  have h3 := h π heq 1
  rw [hπ, hπ, h1, ← ha', h2] at h3
  exact hc2 (by simp [← h3])

end Steiner

end
