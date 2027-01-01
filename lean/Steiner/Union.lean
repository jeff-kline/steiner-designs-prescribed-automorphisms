-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Rigidity

/-!
# The union bound: proof of `RigidityStatement`
-/

@[expose] public section

namespace Steiner

open Finset Classical

/-- Exponential growth beats linear growth. -/
theorem growth (k B : ℕ) : ∃ q₀ : ℕ, ∀ q ≥ q₀, B * q * k ^ q < (k + 1) ^ q := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h := tendsto_self_mul_const_pow_of_abs_lt_one (r := (k : ℝ) / (k + 1))
    (by rw [abs_of_nonneg (by positivity), div_lt_one hk]; linarith)
  have h1 := (h.const_mul (B : ℝ)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
  obtain ⟨q₀, hq⟩ := Filter.eventually_atTop.mp h1
  refine ⟨q₀, fun q hq' => ?_⟩
  have h2 := hq q hq'
  rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at h2
  exact_mod_cast h2

theorem pow_descend {c k N n X : ℕ} (hN : N ≤ n) (h : c * (k + 1) ^ n ≤ k ^ n * X) :
    c * (k + 1) ^ N ≤ k ^ N * X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := d) (Nat.succ_pos k))
  calc c * (k + 1) ^ N * (k + 1) ^ d = c * (k + 1) ^ (N + d) := by rw [pow_add]; ring
    _ ≤ k ^ (N + d) * X := h
    _ = k ^ N * X * k ^ d := by rw [pow_add]; ring
    _ ≤ k ^ N * X * (k + 1) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) _)

/-- For a permutation outside `G`, the designs that it preserves are rare. -/
theorem Ansatz.count_le {k L m : ℕ} {F H : Type*} [Group H] {G : Subgroup H} (D : Ansatz k L m F G)
    [Fintype F] [Fintype H] [Nonempty (Fin m)] (hk : 3 ≤ k) (hkH : k < Fintype.card H)
    (hG : 3 ≤ G.index) (hL : k ≤ L) (hm1 : 2 * L ≤ m) (hm2 : 10 * (Fintype.card F + k) ≤ m)
    (σ : Equiv.Perm (F ⊕ (Fin m × H))) (hσ : σ ∉ G.map (leftAction F (Fin m) H)) {N : ℕ}
    (hN : 60 * L ^ 3 * N ≤ m ^ 2) :
    Nat.card {ω : Ansatz.Sample m G // σ ∈ (D.design ω).aut} * (k + 1) ^ N
      ≤ k ^ N * Fintype.card (Ansatz.Sample m G) := by
  have hL0 : 0 < 60 * L ^ 3 := by have : 0 < L := by omega
                                  positivity
  have finish : ∀ u n : ℕ, m ≤ 10 * L * u → u * m ≤ 6 * L ^ 2 * n → N ≤ n := by
    intro u n h1 h2
    refine Nat.le_of_mul_le_mul_left ?_ hL0
    calc 60 * L ^ 3 * N ≤ m ^ 2 := hN
      _ = m * m := sq m
      _ ≤ 10 * L * u * m := Nat.mul_le_mul_right _ h1
      _ = 10 * L * (u * m) := by ring
      _ ≤ 10 * L * (6 * L ^ 2 * n) := Nat.mul_le_mul_left _ h2
      _ = 60 * L ^ 3 * n := by ring
  set W : Finset (Fin m) := univ.filter fun i => ¬ ∀ x, ∃ y, σ (Sum.inr (i, x)) = Sum.inr (i, y)
    with hW
  by_cases h1 : m ≤ 10 * L * W.card
  · obtain ⟨n, h2, h3⟩ := D.count_displaced hk hkH hL hm1 σ W fun i hi => by
      have := (mem_filter.mp hi).2
      push Not at this ⊢
      exact this
    exact pow_descend (finish _ _ h1 h2) h3
  -- the restrictions to the clusters that are not displaced
  have hτ : ∀ i, ∃ τ : Equiv.Perm H, i ∉ W → ∀ x, σ (Sum.inr (i, x)) = Sum.inr (i, τ x) := by
    intro i
    by_cases hi : i ∈ W
    · exact ⟨1, fun h => absurd hi h⟩
    · have h : ∀ x, ∃ y, σ (Sum.inr (i, x)) = Sum.inr (i, y) := by
        by_contra hcon
        exact hi (mem_filter.mpr ⟨mem_univ _, hcon⟩)
      choose t ht using h
      have hinj : Function.Injective t := fun x y hxy => by
        have := σ.injective ((ht x).trans (by rw [hxy]; exact (ht y).symm))
        simpa using this
      exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hinj), fun _ => ht⟩
  choose τ hτ using hτ
  set S : Finset (Fin m) := univ.filter fun i => i ∉ W ∧ ¬ ∃ g ∈ G, ∀ x, τ i x = g * x with hS
  by_cases h2 : m ≤ 10 * L * S.card
  · obtain ⟨n, h3, h4⟩ := D.count_exceptional hk hG hL (by omega) σ τ W S (by omega) hτ
      fun i hi => (mem_filter.mp hi).2
    exact pow_descend (finish _ _ h2 h3) h4
  have : IsEmpty {ω : Ansatz.Sample m G // σ ∈ (D.design ω).aut} := ⟨fun ω => hσ <| by
    refine D.mem_of_few hk hL hm2 ω.1 ω.2 τ (W ∪ S) ?_ (fun i hi => hτ i fun h =>
      hi (mem_union_left _ h)) fun i hi => ?_
    · have h3 : 5 * L * (W ∪ S).card ≤ 5 * L * (W.card + S.card) :=
        Nat.mul_le_mul_left _ (card_union_le _ _)
      have h4 : 2 * (5 * L * (W.card + S.card)) = 10 * L * W.card + 10 * L * S.card := by ring
      omega
    · by_contra hcon
      exact hi (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun h => hi (mem_union_left _ h), hcon⟩))⟩
  rw [Nat.card_of_isEmpty, zero_mul]
  exact Nat.zero_le _

/-- Section 5 of the paper. No published theorem is assumed. -/
theorem rigidity {k : ℕ} (hk : 3 ≤ k) : RigidityStatement k := by
  intro H _ _ G F _ L hkH hG hL seed E hE
  set f := Fintype.card F with hf
  set h := Fintype.card H with hh
  have hpos : 0 < h := Fintype.card_pos
  have hL0 : 0 < L := by omega
  set A := 60 * L ^ 3 * (f + h) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨q₀, hq₀⟩ := growth k (2 * A * (f + h))
  refine ⟨2 * L + 10 * (f + k) + A * (q₀ + 1), fun m hm ⟨outer⟩ => ?_⟩
  have hm1 : 2 * L ≤ m := by omega
  have hm2 : 10 * (f + k) ≤ m := by omega
  have hm3 : A * (q₀ + 1) ≤ m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀⟩ := this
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
  set v := f + m * h with hv
  set q := m / A with hq
  have hqA : q * A ≤ m := Nat.div_mul_le_self _ _
  have hqq : q₀ + 1 ≤ q := (Nat.le_div_iff_mul_le hA0).mpr (by rw [mul_comm]; exact hm3)
  have hvm : v ≤ (f + h) * m := by
    have : f ≤ f * m := Nat.le_mul_of_pos_right _ (by omega)
    calc v = f + m * h := rfl
      _ ≤ f * m + m * h := Nat.add_le_add_right this _
      _ = (f + h) * m := by ring
  have hN : 60 * L ^ 3 * (q * v) ≤ m ^ 2 := by
    calc 60 * L ^ 3 * (q * v) ≤ 60 * L ^ 3 * (q * ((f + h) * m)) := by gcongr
      _ = q * A * m := by rw [hA]; ring
      _ ≤ m * m := Nat.mul_le_mul_right _ hqA
      _ = m ^ 2 := (sq m).symm
  have hvq : v * k ^ q < (k + 1) ^ q := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (hq₀ q (by omega))
    have h1 : m < A * (q + 1) := Nat.lt_mul_div_succ m hA0
    have h2 : A * (q + 1) ≤ A * (2 * q) := Nat.mul_le_mul_left _ (by omega)
    calc v ≤ (f + h) * m := hvm
      _ ≤ (f + h) * (A * (2 * q)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * A * (f + h) * q := by ring
  have hv0 : v ≠ 0 := by
    have : 0 < m * h := Nat.mul_pos (by omega) hpos
    omega
  have hunion : v.factorial * k ^ (q * v) < (k + 1) ^ (q * v) := by
    calc v.factorial * k ^ (q * v) ≤ v ^ v * k ^ (q * v) :=
          Nat.mul_le_mul_right _ (Nat.factorial_le_pow v)
      _ = (v * k ^ q) ^ v := by rw [mul_pow, pow_mul]
      _ < ((k + 1) ^ q) ^ v := Nat.pow_lt_pow_left hvq hv0
      _ = (k + 1) ^ (q * v) := by rw [pow_mul]
  -- some choice has no automorphism outside `G`
  obtain ⟨ω, hω⟩ : ∃ ω : Ansatz.Sample m G, ∀ σ ∈ (D.design ω).aut,
      σ ∈ G.map (leftAction F (Fin m) H) := by
    by_contra hcon
    push Not at hcon
    have h1 : Fintype.card (Ansatz.Sample m G) ≤
        ∑ σ ∈ univ.filter fun σ : Equiv.Perm (F ⊕ (Fin m × H)) =>
          σ ∉ G.map (leftAction F (Fin m) H),
          Nat.card {ω : Ansatz.Sample m G // σ ∈ (D.design ω).aut} := by
      rw [← card_univ]
      refine le_trans (card_le_card (t := (univ.filter fun σ : Equiv.Perm (F ⊕ (Fin m × H)) =>
          σ ∉ G.map (leftAction F (Fin m) H)).biUnion fun σ =>
          univ.filter fun ω : Ansatz.Sample m G => σ ∈ (D.design ω).aut) fun ω _ => ?_)
        (card_biUnion_le.trans (le_of_eq (sum_congr rfl fun σ _ => ?_)))
      · obtain ⟨σ, h1, h2⟩ := hcon ω
        exact mem_biUnion.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, h2⟩, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Fintype.card (Ansatz.Sample m G) * (k + 1) ^ (q * v) ≤
        v.factorial * (k ^ (q * v) * Fintype.card (Ansatz.Sample m G)) := by
      refine le_trans (Nat.mul_le_mul_right _ h1) ?_
      rw [sum_mul]
      refine le_trans (sum_le_card_nsmul _ _ (k ^ (q * v) * Fintype.card (Ansatz.Sample m G))
        fun σ hσ => D.count_le hk hkH hG hL hm1 hm2 σ (mem_filter.mp hσ).2 hN) ?_
      rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_univ _).trans (le_of_eq ?_))
      rw [Fintype.card_perm]
      congr 1
      simp [hv, hf, hh]
    have h3 : 0 < Fintype.card (Ansatz.Sample m G) := Fintype.card_pos
    have h4 := Nat.mul_lt_mul_of_pos_right hunion h3
    rw [mul_assoc, mul_comm ((k + 1) ^ (q * v))] at h4
    exact absurd h2 (not_le.mpr h4)
  refine ⟨D.design ω, le_antisymm hω ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact D.action_mem_aut ω hg

end Steiner

end
