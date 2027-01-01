-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Counting
public import Steiner.Uniform

/-!
# The two families of tests in Section 5

Each test looks at one row of the sample space, that is, at the coordinate changes used in one
outer block. `card_badTest_le` bounds the rows that pass when the permutation breaks up the outer
block, `card_conjTest_le` when it preserves every cluster but one restriction is not in `λ(G)`.
-/

@[expose] public section

namespace Steiner

open Finset

/-- A count in which the coordinate to be averaged is chosen from the other coordinates. -/
theorem card_adaptive {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [Nonempty C]
    (l : (ι → C) → ι) (hl : ∀ r c, l (Function.update r (l r) c) = l r) (P : (ι → C) → Prop)
    (a b : ℕ)
    (h : ∀ r, Nat.card {c : C // P (Function.update r (l r) c)} * b ≤ a * Fintype.card C) :
    Nat.card {r : ι → C // P r} * b ≤ a * Fintype.card (ι → C) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at *
  have hpos : 0 < Fintype.card C := Fintype.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have split : ∀ f : (ι → C) → ℕ, ∑ r, f r = ∑ i, ∑ r, if l r = i then f r else 0 := fun f => by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => by simp
  have row : ∀ i, ∑ r : ι → C, ∑ c : C, (if l (Function.update r i c) = i then
      (if P (Function.update r i c) then 1 else 0) else 0) * b
      ≤ ∑ r : ι → C, if l r = i then a * Fintype.card C else 0 := by
    intro i
    refine sum_le_sum fun r _ => ?_
    by_cases hi : l r = i
    · subst hi
      rw [ite_eq_left rfl, ← sum_mul]
      refine le_trans (le_of_eq ?_) (h r)
      rw [card_filter]
      exact congrArg (· * b) (sum_congr rfl fun c _ => by rw [hl, ite_eq_left rfl])
    · rw [ite_eq_right hi]
      refine le_of_eq (sum_eq_zero fun c _ => ?_)
      have : l (Function.update r i c) ≠ i := fun h' => hi (by
        have h1 := hl (Function.update r i c) (r i)
        rw [h'] at h1
        simpa using h1)
      rw [ite_eq_right this, zero_mul]
  calc Fintype.card C * ((univ.filter fun r => P r).card * b)
      = ∑ i, (Fintype.card C * ∑ r, if l r = i then (if P r then 1 else 0) else 0) * b := by
        rw [card_filter, split fun r => if P r then 1 else 0, ← mul_assoc, mul_sum, sum_mul]
    _ = ∑ i, ∑ r : ι → C, ∑ c : C, (if l (Function.update r i c) = i then
          (if P (Function.update r i c) then 1 else 0) else 0) * b := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_update i fun r => if l r = i then (if P r then 1 else 0) else 0, sum_mul]
        exact sum_congr rfl fun r _ => sum_mul _ _ _
    _ ≤ ∑ i, ∑ r : ι → C, if l r = i then a * Fintype.card C else 0 := sum_le_sum fun i _ => row i
    _ = ∑ _r : ι → C, a * Fintype.card C := (split fun _ => a * Fintype.card C).symm
    _ = Fintype.card C * (a * Fintype.card (ι → C)) := by
        rw [sum_const, card_univ, smul_eq_mul]; ring

namespace Ansatz

variable {k L m : ℕ} {F H : Type*} [Group H] {G : Subgroup H} (D : Ansatz k L m F G)

/-- A block of one design is a block of another if the two samples agree on the outer block that
joins the clusters of two of its points. -/
theorem blocks_congr {ω ω' : Sample m G} {p q : F ⊕ (Fin m × H)} (hpq : p ≠ q)
    {A : Finset (F ⊕ (Fin m × H))} (hA : A ∈ D.blocks ω) (hp : p ∈ A) (hq : q ∈ A)
    (h : ∀ B ∈ D.outer.blocks, ∀ i ∈ B, ∀ i' ∈ B, i ≠ i' → ∀ x y, p = Sum.inr (i, x) →
      q = Sum.inr (i', y) → ω B = ω' B) : A ∈ D.blocks ω' := by
  rcases hA with ⟨i, A₀, hA₀, rfl⟩ | ⟨B, hB, A₀, hA₀, rfl⟩
  · exact Or.inl ⟨i, A₀, hA₀, rfl⟩
  · rcases p with a | ⟨i, x⟩
    · exact absurd hp (D.inl_notMem_pattern ω hB)
    rcases q with a | ⟨i', y⟩
    · exact absurd hq (D.inl_notMem_pattern ω hB)
    obtain ⟨j, hj, h1⟩ := (D.inr_mem_pattern ω hB).mp hp
    obtain ⟨j', hj', h2⟩ := (D.inr_mem_pattern ω hB).mp hq
    have hii : i ≠ i' := by
      rintro rfl
      obtain rfl := D.enum_inj B hB (hj.trans hj'.symm)
      have := D.pattern.transversal A₀ hA₀ _ h1 _ h2 rfl
      simp only [Prod.mk.injEq, true_and, EmbeddingLike.apply_eq_iff_eq] at this
      exact hpq (this ▸ rfl)
    have e := h B hB i ((D.mem_iff B hB i).mpr ⟨j, hj⟩) i' ((D.mem_iff B hB i').mpr ⟨j', hj'⟩)
      hii x y rfl rfl
    refine Or.inr ⟨B, hB, A₀, hA₀, ?_⟩
    congr 1
    ext p
    simp only [patternEmb, Function.Embedding.coeFn_mk, e]

/-- The images of two points do not lie in two different clusters of `B`. -/
def Breaks (σ : Equiv.Perm (F ⊕ (Fin m × H))) (B : Finset (Fin m)) (p q : F ⊕ (Fin m × H)) : Prop :=
  ¬ ∃ j ∈ B, ∃ j' ∈ B, j ≠ j' ∧ ∃ x y, σ p = Sum.inr (j, x) ∧ σ q = Sum.inr (j', y)

/-- The test at a broken outer block: the block through the two witnesses goes to a block. -/
def BadTest (σ : Equiv.Perm (F ⊕ (Fin m × H))) (p q : F ⊕ (Fin m × H)) (ω : Sample m G) : Prop :=
  ∃ A ∈ D.blocks ω, p ∈ A ∧ q ∈ A ∧ A.map σ.toEmbedding ∈ D.blocks ω

/-- A third point, chosen once for every pair of points of the pattern. -/
theorem exists_third (hk : 3 ≤ k) : ∃ w : Fin L × H → Fin L × H → Fin L × H,
    ∀ u v, u.1 ≠ v.1 → ∀ A ∈ D.pattern.blocks, u ∈ A → v ∈ A →
      w u v ∈ A ∧ (w u v).1 ≠ u.1 ∧ (w u v).1 ≠ v.1 := by
  classical
  have h : ∀ u v : Fin L × H, ∃ w : Fin L × H, u.1 ≠ v.1 → ∀ A ∈ D.pattern.blocks, u ∈ A → v ∈ A →
      w ∈ A ∧ w.1 ≠ u.1 ∧ w.1 ≠ v.1 := by
    intro u v
    by_cases huv : u.1 = v.1
    · exact ⟨u, fun h => absurd huv h⟩
    obtain ⟨A, ⟨hA, hu, hv⟩, huniq⟩ := D.pattern.existsUnique_block u v huv
    have hvu : v ≠ u := fun h => huv (by rw [h])
    obtain ⟨w, hw⟩ : ((A.erase u).erase v).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hvu, hv⟩),
        card_erase_of_mem hu, D.pattern.card_eq A hA]
      omega
    obtain ⟨h1, hw⟩ := mem_erase.mp hw
    obtain ⟨h2, hw⟩ := mem_erase.mp hw
    refine ⟨w, fun _ A' hA' hu' hv' => ?_⟩
    obtain rfl := huniq A' ⟨hA', hu', hv'⟩
    exact ⟨hw, fun h => h2 (D.pattern.transversal _ hA _ hw _ hu h),
      fun h => h1 (D.pattern.transversal _ hA _ hw _ hv h)⟩
  choose w hw using h
  exact ⟨w, hw⟩

/-- First family of tests: at most a fraction `k / |H|` of the rows pass. -/
theorem card_badTest_le [Fintype H] [Nonempty (Fin m)] (hk : 3 ≤ k)
    (σ : Equiv.Perm (F ⊕ (Fin m × H))) {B : Finset (Fin m)} (hB : B ∈ D.outer.blocks)
    {i i' : Fin m} (hi : i ∈ B) (hi' : i' ∈ B) (hii : i ≠ i') (x y : H)
    (hbad : Breaks σ B (Sum.inr (i, x)) (Sum.inr (i', y))) (ω : Sample m G) :
    Nat.card {r : Fin m → equivariant G //
        D.BadTest σ (Sum.inr (i, x)) (Sum.inr (i', y)) (Function.update ω B r)} * Fintype.card H
      ≤ k * Fintype.card (Fin m → equivariant G) := by
  classical
  set p : F ⊕ (Fin m × H) := Sum.inr (i, x) with hp
  set q : F ⊕ (Fin m × H) := Sum.inr (i', y) with hq
  have hpq : p ≠ q := by simp [hp, hq, hii]
  obtain ⟨j, hj⟩ := (D.mem_iff B hB i).mp hi
  obtain ⟨j', hj'⟩ := (D.mem_iff B hB i').mp hi'
  have hjj : j ≠ j' := fun h => hii (by rw [← hj, ← hj', h])
  obtain ⟨w, hw⟩ := D.exists_third hk
  -- the target block does not depend on the row
  obtain ⟨C₀, ⟨hC₀, -, -⟩, huC⟩ := (D.design ω).existsUnique_block (σ p) (σ q)
    (σ.injective.ne hpq)
  let u : (Fin m → equivariant G) → Fin L × H := fun r =>
    w (j, (r i).1.symm x) (j', (r i').1.symm y)
  let l : (Fin m → equivariant G) → Fin m := fun r => D.enum B (u r).1
  have hu : ∀ r, ∃ A₀ ∈ D.pattern.blocks, (j, (r i).1.symm x) ∈ A₀ ∧ (j', (r i').1.symm y) ∈ A₀ ∧
      u r ∈ A₀ ∧ l r ≠ i ∧ l r ≠ i' := fun r => by
    obtain ⟨A₀, ⟨hA₀, h1, h2⟩, -⟩ := D.pattern.existsUnique_block
      (j, (r i).1.symm x) (j', (r i').1.symm y) hjj
    obtain ⟨h3, h4, h5⟩ := hw _ _ hjj A₀ hA₀ h1 h2
    exact ⟨A₀, hA₀, h1, h2, h3, fun h => h4 (D.enum_inj B hB (h.trans hj.symm)),
      fun h => h5 (D.enum_inj B hB (h.trans hj'.symm))⟩
  have u_update : ∀ r c, u (Function.update r (l r) c) = u r := fun r c => by
    obtain ⟨_, _, _, _, _, h1, h2⟩ := hu r
    simp only [u, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
  have l_update : ∀ r c, l (Function.update r (l r) c) = l r := fun r c => by
    simp only [l, u_update]
  -- passing the test puts the image of the third point in the target block
  have pass : ∀ r, D.BadTest σ p q (Function.update ω B r) →
      σ (Sum.inr (l r, (r (l r)).1 (u r).2)) ∈ C₀ := by
    rintro r ⟨A, hA, hpA, hqA, hσA⟩
    have hσA' : A.map σ.toEmbedding ∈ D.blocks ω := by
      refine D.blocks_congr (σ.injective.ne hpq) hσA (mem_map_of_mem _ hpA) (mem_map_of_mem _ hqA) ?_
      intro B' _ c hc c' hc' hcc x' y' e1 e2
      have : B' ≠ B := by
        rintro rfl
        exact hbad ⟨c, hc, c', hc', hcc, x', y', e1, e2⟩
      exact Function.update_of_ne this _ _
    have hC := huC _ ⟨hσA', mem_map_of_mem _ hpA, mem_map_of_mem _ hqA⟩
    obtain ⟨A₀, hA₀, h1, h2, h3, -, -⟩ := hu r
    have hA' : A₀.map (D.patternEmb (Function.update ω B r) hB) ∈
        D.blocks (Function.update ω B r) := Or.inr ⟨B, hB, A₀, hA₀, rfl⟩
    have e : A = A₀.map (D.patternEmb (Function.update ω B r) hB) := by
      refine ((D.design (Function.update ω B r)).existsUnique_block p q hpq).unique
        ⟨hA, hpA, hqA⟩ ⟨hA', ?_, ?_⟩
      · exact (D.inr_mem_pattern _ hB).mpr ⟨j, hj, by simpa using h1⟩
      · exact (D.inr_mem_pattern _ hB).mpr ⟨j', hj', by simpa using h2⟩
    rw [← hC]
    refine mem_map_of_mem σ.toEmbedding ?_
    rw [e]
    exact (D.inr_mem_pattern _ hB).mpr ⟨(u r).1, rfl, by simpa [l] using h3⟩
  refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
    (fun r => (⟨r.1, pass r.1 r.2⟩ : {r : Fin m → equivariant G //
      σ (Sum.inr (l r, (r (l r)).1 (u r).2)) ∈ C₀})) fun r r' h => Subtype.ext (by simpa using h))) ?_
  refine card_adaptive l l_update _ k (Fintype.card H) fun r => ?_
  simp only [u_update, l_update, Function.update_self]
  set Z : Finset H := univ.filter fun z => σ (Sum.inr (l r, z)) ∈ C₀ with hZ
  have hZk : Z.card ≤ k := by
    rw [← (D.design ω).card_eq C₀ hC₀]
    refine card_le_card_of_injOn (fun z => σ (Sum.inr (l r, z))) (fun z hz => by simpa [hZ] using hz) ?_
    intro z _ z' _ h
    simpa using σ.injective h
  have h1 := card_hit_le G (u r).2 Z
  simp only [hZ, mem_filter, mem_univ, true_and] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hZk)

/-- The test at an outer block whose clusters are all preserved. -/
def ConjTest (τ : Fin m → Equiv.Perm H) (B : Finset (Fin m)) (ω : Sample m G) : Prop :=
  ∃ a : H, ∀ i ∈ B, (ω B i).1⁻¹ * τ i * (ω B i).1 = Equiv.mulLeft a

/-- Second family of tests: at most half of the rows pass. -/
theorem card_conjTest_le [Fintype H] (hG : 3 ≤ G.index) (τ : Fin m → Equiv.Perm H)
    {B : Finset (Fin m)} {j i : Fin m} (hj : j ∈ B) (hi : i ∈ B) (hij : i ≠ j)
    (hτ : ¬ ∃ g ∈ G, ∀ x, τ j x = g * x) (ω : Sample m G) :
    Nat.card {r : Fin m → equivariant G // ConjTest τ B (Function.update ω B r)} * 2
      ≤ 1 * Fintype.card (Fin m → equivariant G) := by
  classical
  refine card_adaptive (fun _ => j) (fun _ _ => rfl) _ 1 2 fun r => ?_
  rw [one_mul]
  refine le_trans (Nat.mul_le_mul_right 2 ?_)
    (card_conj_le G hG (τ j) ((r i).1⁻¹ * τ i * (r i).1) hτ)
  refine Nat.card_le_card_of_injective (fun c => ⟨c.1, ?_⟩) fun c c' h => Subtype.ext (by
    simpa using h)
  obtain ⟨a, ha⟩ := c.2
  have h1 := ha j hj
  have h2 := ha i hi
  simp only [Function.update_self, Function.update_of_ne hij] at h1 h2
  rw [h1, h2]

/-- One direction of `conjTest_of_aut`. -/
theorem pattern_map (hk : 3 ≤ k) [Nonempty (Fin m)] (ω : Sample m G)
    {σ : Equiv.Perm (F ⊕ (Fin m × H))} (hσ : σ ∈ (D.design ω).aut) {B : Finset (Fin m)}
    (hB : B ∈ D.outer.blocks) (τ : Fin m → Equiv.Perm H)
    (hτ : ∀ i ∈ B, ∀ x, σ (Sum.inr (i, x)) = Sum.inr (i, τ i x))
    {A₀ : Finset (Fin L × H)} (hA₀ : A₀ ∈ D.pattern.blocks) :
    A₀.map (clusterwise fun j => (ω B (D.enum B j)).1⁻¹ * τ (D.enum B j) *
      (ω B (D.enum B j)).1).toEmbedding ∈ D.pattern.blocks := by
  set t : Fin L → Equiv.Perm H := fun j => (ω B (D.enum B j)).1⁻¹ * τ (D.enum B j) *
    (ω B (D.enum B j)).1 with ht
  have h1 : (A₀.map (D.patternEmb ω hB)).map σ.toEmbedding ∈ D.blocks ω :=
    (hσ _).mpr (Or.inr ⟨B, hB, A₀, hA₀, rfl⟩)
  have e : (A₀.map (D.patternEmb ω hB)).map σ.toEmbedding =
      (A₀.map (clusterwise t).toEmbedding).map (D.patternEmb ω hB) := by
    rw [map_map, map_map]
    congr 1
    ext ⟨j, x⟩
    have := hτ (D.enum B j) ((D.mem_iff B hB _).mpr ⟨j, rfl⟩) ((ω B (D.enum B j)).1 x)
    refine this.trans ?_
    change _ = (Sum.inr (D.enum B j, (ω B (D.enum B j)).1 (t j x)) : F ⊕ (Fin m × H))
    simp [ht]
  rw [e] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp
    (show 1 < A₀.card by rw [D.pattern.card_eq _ hA₀]; omega)
  have huv1 : u.1 ≠ v.1 := fun h => huv (D.pattern.transversal _ hA₀ _ hu _ hv h)
  have hu' : D.patternEmb ω hB (clusterwise t u) ∈
      (A₀.map (clusterwise t).toEmbedding).map (D.patternEmb ω hB) :=
    mem_map_of_mem _ (mem_map_of_mem (clusterwise t).toEmbedding hu)
  have hv' : D.patternEmb ω hB (clusterwise t v) ∈
      (A₀.map (clusterwise t).toEmbedding).map (D.patternEmb ω hB) :=
    mem_map_of_mem _ (mem_map_of_mem (clusterwise t).toEmbedding hv)
  have hne : D.enum B u.1 ≠ D.enum B v.1 := (D.enum_inj B hB).ne huv1
  rcases h1 with ⟨i, A₁, hA₁, h1⟩ | ⟨B', hB', A₁, hA₁, h1⟩
  · rw [← h1] at hu' hv'
    exact absurd ((inr_mem_seed.mp hu').1.symm.trans (inr_mem_seed.mp hv').1) hne
  · have hu'' := hu'
    have hv'' := hv'
    rw [← h1] at hu'' hv''
    obtain ⟨l, hl, -⟩ := (D.inr_mem_pattern ω hB').mp hu''
    obtain ⟨l', hl', -⟩ := (D.inr_mem_pattern ω hB').mp hv''
    obtain rfl := (D.outer.existsUnique_block _ _ hne).unique
      ⟨hB', (D.mem_iff B' hB' _).mpr ⟨l, hl⟩, (D.mem_iff B' hB' _).mpr ⟨l', hl'⟩⟩
      ⟨hB, (D.mem_iff B hB _).mpr ⟨_, rfl⟩, (D.mem_iff B hB _).mpr ⟨_, rfl⟩⟩
    rwa [← (map_injective _ h1)]

/-- An automorphism that preserves every cluster of `B` passes the second test at `B`. -/
theorem conjTest_of_aut (hk : 3 ≤ k) [Nonempty (Fin m)] (ω : Sample m G)
    {σ : Equiv.Perm (F ⊕ (Fin m × H))} (hσ : σ ∈ (D.design ω).aut) {B : Finset (Fin m)}
    (hB : B ∈ D.outer.blocks) (τ : Fin m → Equiv.Perm H)
    (hτ : ∀ i ∈ B, ∀ x, σ (Sum.inr (i, x)) = Sum.inr (i, τ i x)) : ConjTest τ B ω := by
  have hτ' : ∀ i ∈ B, ∀ x, σ⁻¹ (Sum.inr (i, x)) = Sum.inr (i, (τ i)⁻¹ x) := fun i hi x => by
    apply σ.injective
    rw [hτ i hi]
    change σ (σ.symm _) = Sum.inr (i, τ i ((τ i).symm x))
    simp
  obtain ⟨a, ha⟩ := (D.rigid fun j => (ω B (D.enum B j)).1⁻¹ * τ (D.enum B j) *
      (ω B (D.enum B j)).1).mp fun A₀ => by
    refine ⟨fun h => ?_, fun h => D.pattern_map hk ω hσ hB τ hτ h⟩
    have h1 := D.pattern_map hk ω ((D.design ω).aut.inv_mem hσ) hB (fun i => (τ i)⁻¹) hτ' h
    rw [map_map] at h1
    convert h1 using 1
    conv_lhs => rw [← map_refl (s := A₀)]
    congr 1
    ext ⟨j, x⟩
    · rfl
    · simp [clusterwise, Equiv.prodShear]
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := (D.mem_iff B hB i).mp hi
  ext x
  exact ha j x

end Ansatz

end Steiner

end
