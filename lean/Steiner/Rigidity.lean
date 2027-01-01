-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Tests
public import Steiner.FixedPoints

/-!
# The three ranges of Section 5

For a fixed permutation `σ` of the points: many displaced clusters (`count_displaced`), many
clusters with an exceptional restriction (`count_exceptional`), and few of either kind
(`mem_of_few`).
-/

@[expose] public section

namespace Steiner

open Finset Classical

/-- The blocks through a point. -/
noncomputable def Design.through {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (D : Design V k) (x : V) :
    Finset (Finset V) := univ.filter fun B => B ∈ D.blocks ∧ x ∈ B

theorem Design.block_eq {V : Type*} {k : ℕ} (D : Design V k) {x y : V} (h : x ≠ y)
    {B C : Finset V} (hB : B ∈ D.blocks) (hC : C ∈ D.blocks) (h1 : x ∈ B) (h2 : y ∈ B)
    (h3 : x ∈ C) (h4 : y ∈ C) : B = C :=
  (D.existsUnique_block x y h).unique ⟨hB, h1, h2⟩ ⟨hC, h3, h4⟩

theorem Design.replication {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (D : Design V k) (x : V) :
    (D.through x).card * (k - 1) = Fintype.card V - 1 := by
  have h : univ.erase x = (D.through x).biUnion fun B => B.erase x := by
    ext y
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, Design.through, mem_filter, true_and]
    constructor
    · intro hy
      obtain ⟨B, ⟨hB, h1, h2⟩, -⟩ := D.existsUnique_block x y (Ne.symm hy)
      exact ⟨B, ⟨hB, h1⟩, hy, h2⟩
    · rintro ⟨_, _, hy, _⟩
      exact hy
  rw [← card_univ, ← card_erase_of_mem (mem_univ x), h, card_biUnion, sum_const_nat]
  · intro B hB
    obtain ⟨-, hB, hx⟩ := mem_filter.mp hB
    rw [card_erase_of_mem hx, D.card_eq B hB]
  · intro B hB C hC hBC
    obtain ⟨-, hB, hx⟩ := mem_filter.mp hB
    obtain ⟨-, hC, hx'⟩ := mem_filter.mp hC
    refine disjoint_left.mpr fun y h1 h2 => hBC ?_
    obtain ⟨hy, h1⟩ := mem_erase.mp h1
    exact D.block_eq hy hB hC h1 hx (mem_erase.mp h2).2 hx'

/-- The blocks through `i` that contain an element of `W`. -/
noncomputable def Design.spoiled {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (D : Design V k)
    (i : V) (W : Finset V) : Finset (Finset V) := (D.through i).filter fun T => ∃ j ∈ W, j ∈ T

theorem Design.mem_spoiled {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (D : Design V k)
    {i : V} {W T : Finset V} :
    T ∈ D.spoiled i W ↔ T ∈ D.blocks ∧ i ∈ T ∧ ∃ j ∈ W, j ∈ T := by
  simp [Design.spoiled, Design.through, and_assoc]

/-- Each element of `W` spoils at most one block through `i`. -/
theorem Design.card_spoiled_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (D : Design V k) {i : V}
    {W : Finset V} (hi : i ∉ W) :
    (D.spoiled i W).card ≤ W.card := by
  refine card_le_card_of_injOn (fun T => if h : ∃ j ∈ W, j ∈ T then h.choose else i) ?_ ?_
  · intro T hT
    have h := (mem_filter.mp hT).2
    simp only [dite_eq_left h]
    exact h.choose_spec.1
  · intro T hT T' hT' he
    obtain ⟨h1, h⟩ := mem_filter.mp hT
    obtain ⟨h1', h'⟩ := mem_filter.mp hT'
    obtain ⟨-, hB, hx⟩ := mem_filter.mp h1
    obtain ⟨-, hB', hx'⟩ := mem_filter.mp h1'
    simp only [dite_eq_left h, dite_eq_left h'] at he
    have hne : i ≠ h.choose := fun e => hi (e ▸ h.choose_spec.1)
    exact D.block_eq hne hB hB' hx h.choose_spec.2 hx' (he ▸ h'.choose_spec.2)

theorem double_count {m L a : ℕ} (S : Finset (Fin m)) (𝒯 : Finset (Finset (Fin m)))
    (hL : ∀ T ∈ 𝒯, T.card = L) (h : ∀ i ∈ S, a ≤ (𝒯.filter fun T => i ∈ T).card * (L - 1)) :
    S.card * a ≤ 𝒯.card * L * (L - 1) := by
  calc S.card * a ≤ ∑ i ∈ S, (𝒯.filter fun T => i ∈ T).card * (L - 1) := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h
    _ = (∑ T ∈ 𝒯, (S.filter fun i => i ∈ T).card) * (L - 1) := by
        rw [← sum_mul]
        congr 1
        exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun i T => i ∈ T
    _ ≤ 𝒯.card * L * (L - 1) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun T hT => ?_
        rw [← hL T hT]
        exact card_le_card fun _ h => (mem_filter.mp h).2

namespace Ansatz

variable {k L m : ℕ} {F H : Type*} [Group H] {G : Subgroup H} (D : Ansatz k L m F G)

/-- Some two points in distinct clusters of `T` do not go to distinct clusters of `T`. -/
def Bad (σ : Equiv.Perm (F ⊕ (Fin m × H))) (T : Finset (Fin m)) : Prop :=
  ∃ w : (Fin m × H) × (Fin m × H), w.1.1 ∈ T ∧ w.2.1 ∈ T ∧ w.1.1 ≠ w.2.1 ∧
    Breaks σ T (Sum.inr w.1) (Sum.inr w.2)

theorem image_of_not_bad {σ : Equiv.Perm (F ⊕ (Fin m × H))} {T : Finset (Fin m)} (hT : 1 < T.card)
    (h : ¬ Bad σ T) {i : Fin m} (hi : i ∈ T) (x : H) :
    ∃ j ∈ T, ∃ y, σ (Sum.inr (i, x)) = Sum.inr (j, y) := by
  obtain ⟨i', hi', hne⟩ := exists_mem_ne hT i
  by_contra hcon
  refine h ⟨((i, x), (i', 1)), hi, hi', hne.symm, ?_⟩
  rintro ⟨j, hj, _, _, _, y, _, e, _⟩
  exact hcon ⟨j, hj, y, e⟩

/-- First range: the tests at an independent class of bad blocks. -/
theorem count_displaced [Fintype H] [Nonempty (Fin m)] (hk : 3 ≤ k) (hkH : k < Fintype.card H)
    (hL : k ≤ L) (hm : 2 * L ≤ m) (σ : Equiv.Perm (F ⊕ (Fin m × H))) (U : Finset (Fin m))
    (hU : ∀ i ∈ U, ∃ x, ¬ ∃ y, σ (Sum.inr (i, x)) = Sum.inr (i, y)) :
    ∃ n, U.card * m ≤ 6 * L ^ 2 * n ∧
      Nat.card {ω : Sample m G // σ ∈ (D.design ω).aut} * (k + 1) ^ n
        ≤ k ^ n * Fintype.card (Sample m G) := by
  set 𝒯 : Finset (Finset (Fin m)) := univ.filter fun T => T ∈ D.outer.blocks ∧ Bad σ T with h𝒯
  have hdeg : ∀ i ∈ U, m - L ≤ (𝒯.filter fun T => i ∈ T).card * (L - 1) := by
    intro i hi
    obtain ⟨x, hx⟩ := hU i hi
    have hr := D.outer.replication i
    rw [Fintype.card_fin] at hr
    have h1 : ((D.outer.through i).filter fun T => ¬ Bad σ T).card ≤ 1 := by
      refine card_le_one.mpr fun T hT T' hT' => ?_
      obtain ⟨h1, h⟩ := mem_filter.mp hT
      obtain ⟨h1', h'⟩ := mem_filter.mp hT'
      obtain ⟨-, hB, hx1⟩ := mem_filter.mp h1
      obtain ⟨-, hB', hx1'⟩ := mem_filter.mp h1'
      obtain ⟨j, hj, y, e⟩ := image_of_not_bad (by rw [D.outer.card_eq T hB]; omega) h hx1 x
      obtain ⟨j', hj', y', e'⟩ := image_of_not_bad (by rw [D.outer.card_eq T' hB']; omega) h' hx1' x
      have hjj : j = j' := by
        have := e.symm.trans e'
        simp only [Sum.inr.injEq, Prod.mk.injEq] at this
        exact this.1
      subst hjj
      have hij : i ≠ j := by rintro rfl; exact hx ⟨y, e⟩
      exact D.outer.block_eq hij hB hB' hx1 hj hx1' hj'
    have h2 : (D.outer.through i).card ≤ (𝒯.filter fun T => i ∈ T).card + 1 := by
      refine le_trans (card_le_card (t := (𝒯.filter fun T => i ∈ T) ∪
        (D.outer.through i).filter fun T => ¬ Bad σ T) fun T hT => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_left h1 _))
      obtain ⟨-, hB, hx1⟩ := mem_filter.mp hT
      by_cases hb : Bad σ T
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hB, hb⟩, hx1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hT, hb⟩)
    have h3 := Nat.mul_le_mul_right (L - 1) h2
    rw [hr, Nat.succ_mul] at h3
    omega
  have hdc := double_count U 𝒯 (fun T hT => D.outer.card_eq T (mem_filter.mp hT).2.1) hdeg
  -- witnesses, chosen before the random choices
  have hw : ∀ T : Finset (Fin m), ∃ w : (Fin m × H) × (Fin m × H), Bad σ T → w.1.1 ∈ T ∧
      w.2.1 ∈ T ∧ w.1.1 ≠ w.2.1 ∧ Breaks σ T (Sum.inr w.1) (Sum.inr w.2) := fun T => by
    by_cases h : Bad σ T
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
      exact ⟨((i₀, 1), (i₀, 1)), fun h' => absurd h' h⟩
  choose w hw using hw
  -- the outer block that carries the target block
  have hf : ∀ T : Finset (Fin m), ∃ T', ∀ B ∈ D.outer.blocks, ∀ j ∈ B, ∀ j' ∈ B, j ≠ j' → ∀ x y,
      σ (Sum.inr (w T).1) = Sum.inr (j, x) → σ (Sum.inr (w T).2) = Sum.inr (j', y) → B = T' := by
    intro T
    by_cases h : ∃ B ∈ D.outer.blocks, ∃ j ∈ B, ∃ j' ∈ B, j ≠ j' ∧ ∃ x y,
      σ (Sum.inr (w T).1) = Sum.inr (j, x) ∧ σ (Sum.inr (w T).2) = Sum.inr (j', y)
    · obtain ⟨B, hB, j, hj, j', hj', hne, x, y, e1, e2⟩ := h
      refine ⟨B, fun B' hB' l hl l' hl' _ x' y' e1' e2' => ?_⟩
      have h1 := e1.symm.trans e1'
      have h2 := e2.symm.trans e2'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
      obtain rfl := h1.1
      obtain rfl := h2.1
      exact D.outer.block_eq hne hB' hB hl hl' hj hj'
    · exact ⟨T, fun B hB j hj j' hj' hne x y e1 e2 =>
        absurd ⟨B, hB, j, hj, j', hj', hne, x, y, e1, e2⟩ h⟩
  choose f hf using hf
  obtain ⟨I, hI, hcard, hind⟩ := exists_independent f 𝒯
  have hI' : ∀ T ∈ I, T ∈ D.outer.blocks ∧ (w T).1.1 ∈ T ∧ (w T).2.1 ∈ T ∧
      (w T).1.1 ≠ (w T).2.1 ∧ Breaks σ T (Sum.inr (w T).1) (Sum.inr (w T).2) := fun T hT => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp (hI hT)
    exact ⟨h1, hw T h2⟩
  have hpq : ∀ T ∈ I, (Sum.inr (w T).1 : F ⊕ (Fin m × H)) ≠ Sum.inr (w T).2 := fun T hT h =>
    (hI' T hT).2.2.2.1 (by rw [Sum.inr.inj h])
  refine ⟨I.card, ?_, ?_⟩
  · have h1 : m ≤ 2 * (m - L) := by omega
    calc U.card * m ≤ U.card * (2 * (m - L)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (U.card * (m - L)) := by ring
      _ ≤ 2 * (𝒯.card * L * (L - 1)) := Nat.mul_le_mul_left _ hdc
      _ ≤ 2 * (3 * I.card * L * L) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hcard) ?_)
          omega
      _ = 6 * L ^ 2 * I.card := by ring
  have key := card_tests_le I
    (fun T ω => D.BadTest σ (Sum.inr (w T).1) (Sum.inr (w T).2) ω) k (Fintype.card H) ?_ ?_
  · refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hkH _)) key
    refine Nat.card_le_card_of_injective (fun ω => ⟨ω.1, fun T hT => ?_⟩)
      fun ω ω' h => Subtype.ext (by simpa using h)
    obtain ⟨A, ⟨hA, h1, h2⟩, -⟩ := (D.design ω.1).existsUnique_block _ _ (hpq T hT)
    exact ⟨A, hA, h1, h2, (ω.2 A).mpr hA⟩
  · intro T hT S hS hST ω r
    have one : ∀ ω ω' : Sample m G, (∀ B, B ≠ S → ω B = ω' B) →
        D.BadTest σ (Sum.inr (w T).1) (Sum.inr (w T).2) ω →
        D.BadTest σ (Sum.inr (w T).1) (Sum.inr (w T).2) ω' := by
      rintro ω ω' h ⟨A, hA, hp, hq, hσ⟩
      obtain ⟨hT1, h1, h2, h3, -⟩ := hI' T hT
      refine ⟨A, D.blocks_congr (hpq T hT) hA hp hq ?_, hp, hq,
        D.blocks_congr (σ.injective.ne (hpq T hT)) hσ (mem_map_of_mem _ hp)
          (mem_map_of_mem _ hq) ?_⟩
      · intro B hB i hi i' hi' _ x y e1 e2
        refine h B ?_
        rw [Sum.inr.inj e1] at h1 h3
        rw [Sum.inr.inj e2] at h2 h3
        rw [D.outer.block_eq h3 hB hT1 hi hi' h1 h2]
        exact hST.symm
      · intro B hB i hi i' hi' hii x y e1 e2
        refine h B ?_
        rintro rfl
        have h4 := hf T B hB i hi i' hi' hii x y e1 e2
        exact hST (h4.trans (hind T hT (h4 ▸ hS)))
    exact ⟨one _ _ fun B hB => Function.update_of_ne hB _ _,
      one _ _ fun B hB => (Function.update_of_ne hB _ _).symm⟩
  · intro T hT ω
    obtain ⟨hT1, h1, h2, h3, h4⟩ := hI' T hT
    exact D.card_badTest_le hk σ hT1 h1 h2 h3 _ _ h4 ω

/-- Second range: the tests at the preserved blocks that contain an exceptional cluster. -/
theorem count_exceptional [Fintype H] [Nonempty (Fin m)] (hk : 3 ≤ k) (hG : 3 ≤ G.index)
    (hL : k ≤ L) (hm : 4 ≤ m) (σ : Equiv.Perm (F ⊕ (Fin m × H))) (τ : Fin m → Equiv.Perm H)
    (W S : Finset (Fin m)) (hW : 10 * L * W.card ≤ m)
    (hτ : ∀ i ∉ W, ∀ x, σ (Sum.inr (i, x)) = Sum.inr (i, τ i x))
    (hS : ∀ i ∈ S, i ∉ W ∧ ¬ ∃ g ∈ G, ∀ x, τ i x = g * x) :
    ∃ n, S.card * m ≤ 6 * L ^ 2 * n ∧
      Nat.card {ω : Sample m G // σ ∈ (D.design ω).aut} * (k + 1) ^ n
        ≤ k ^ n * Fintype.card (Sample m G) := by
  set 𝒯 : Finset (Finset (Fin m)) := univ.filter fun T =>
    T ∈ D.outer.blocks ∧ (∀ j ∈ T, j ∉ W) ∧ ∃ i ∈ S, i ∈ T with h𝒯
  have hW' : (L - 1) * W.card * 10 ≤ m := by
    refine le_trans ?_ hW
    calc (L - 1) * W.card * 10 ≤ L * W.card * 10 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = 10 * L * W.card := by ring
  have hdeg : ∀ i ∈ S, m - 1 - (L - 1) * W.card ≤ (𝒯.filter fun T => i ∈ T).card * (L - 1) := by
    intro i hi
    have hr := D.outer.replication i
    rw [Fintype.card_fin] at hr
    have h2 : (D.outer.through i).card ≤ (𝒯.filter fun T => i ∈ T).card + W.card := by
      refine le_trans (card_le_card (t := (𝒯.filter fun T => i ∈ T) ∪
        D.outer.spoiled i W) fun T hT => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_left (D.outer.card_spoiled_le (hS i hi).1) _))
      obtain ⟨-, hB, hx1⟩ := mem_filter.mp hT
      by_cases hb : ∃ j ∈ W, j ∈ T
      · exact mem_union_right _ (D.outer.mem_spoiled.mpr ⟨hB, hx1, hb⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hB,
          fun j h1 h2 => hb ⟨j, h2, h1⟩, i, hi, hx1⟩, hx1⟩)
    have h3 := Nat.mul_le_mul_right (L - 1) h2
    rw [hr, Nat.add_mul, mul_comm W.card] at h3
    omega
  have hdc := double_count S 𝒯 (fun T hT => D.outer.card_eq T (mem_filter.mp hT).2.1) hdeg
  refine ⟨𝒯.card, ?_, ?_⟩
  · have h1 : m ≤ 2 * (m - 1 - (L - 1) * W.card) := by omega
    calc S.card * m ≤ S.card * (2 * (m - 1 - (L - 1) * W.card)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (S.card * (m - 1 - (L - 1) * W.card)) := by ring
      _ ≤ 2 * (𝒯.card * L * (L - 1)) := Nat.mul_le_mul_left _ hdc
      _ ≤ 6 * (𝒯.card * L * L) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = 6 * L ^ 2 * 𝒯.card := by ring
  have key := card_tests_le 𝒯 (fun T (ω : Sample m G) => ConjTest τ T ω) 1 2 ?_ ?_
  · have h1 : Nat.card {ω : Sample m G // σ ∈ (D.design ω).aut} ≤
        Nat.card {ω : Sample m G // ∀ T ∈ 𝒯, ConjTest τ T ω} := by
      refine Nat.card_le_card_of_injective (fun ω => ⟨ω.1, fun T hT => ?_⟩)
        fun ω ω' h => Subtype.ext (by simpa using h)
      obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hT
      exact D.conjTest_of_aut hk ω.1 ω.2 h1 τ fun i hi => hτ i (h2 i hi)
    rw [one_pow, one_mul] at key
    calc _ ≤ Nat.card {ω : Sample m G // ∀ T ∈ 𝒯, ConjTest τ T ω} * (k * 2) ^ 𝒯.card :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by omega) _)
      _ = k ^ 𝒯.card * (Nat.card {ω : Sample m G // ∀ T ∈ 𝒯, ConjTest τ T ω} * 2 ^ 𝒯.card) := by
          rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ key
  · intro T _ S' _ hST ω r
    simp only [ConjTest, Function.update_of_ne hST.symm]
  · intro T hT ω
    obtain ⟨-, h1, -, j, hj, hjT⟩ := mem_filter.mp hT
    obtain ⟨i, hi, hij⟩ := exists_mem_ne
      (show 1 < T.card by rw [D.outer.card_eq T h1]; omega) j
    exact card_conjTest_le hG τ hjT hi hij (hS j hj).2 ω

/-- Third range: with few displaced or exceptional clusters, an automorphism lies in `G`. -/
theorem mem_of_few [Fintype F] [Fintype H] [Nonempty (Fin m)] (hk : 3 ≤ k) (hL : k ≤ L)
    (hm : 10 * (Fintype.card F + k) ≤ m) (ω : Sample m G) {σ : Equiv.Perm (F ⊕ (Fin m × H))}
    (hσ : σ ∈ (D.design ω).aut) (τ : Fin m → Equiv.Perm H) (Z : Finset (Fin m))
    (hZ : 5 * L * Z.card ≤ m)
    (hτ : ∀ i ∉ Z, ∀ x, σ (Sum.inr (i, x)) = Sum.inr (i, τ i x))
    (hg : ∀ i ∉ Z, ∃ g ∈ G, ∀ x, τ i x = g * x) :
    σ ∈ G.map (leftAction F (Fin m) H) := by
  have hg' : ∀ i, ∃ g, i ∉ Z → g ∈ G ∧ ∀ x, τ i x = g * x := fun i => by
    by_cases h : i ∈ Z
    · exact ⟨1, fun h' => absurd h h'⟩
    · obtain ⟨g, h1, h2⟩ := hg i h
      exact ⟨g, fun _ => ⟨h1, h2⟩⟩
  choose g hg' using hg'
  -- one block
  have block : ∀ T ∈ D.outer.blocks, (∀ z ∈ T, z ∉ Z) → ∀ i ∈ T, ∀ j ∈ T, g i = g j := by
    intro T hT hTZ
    obtain ⟨a, ha⟩ := D.conjTest_of_aut hk ω hσ hT τ fun i hi => hτ i (hTZ i hi)
    have : ∀ i ∈ T, g i = a := fun i hi => by
      obtain ⟨h1, h2⟩ := hg' i (hTZ i hi)
      have h3 : (ω T i).1⁻¹ (τ i ((ω T i).1 1)) = a * 1 :=
        congrArg (fun f : Equiv.Perm H => f 1) (ha i hi)
      rw [h2, ← (ω T i).2 _ h1] at h3
      simpa using h3
    exact fun i hi j hj => (this i hi).trans (this j hj).symm
  have hZ3 : 15 * Z.card ≤ m :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 15 ≤ 5 * L)) hZ
  -- any two ordinary indices have a common neighbour
  have conn : ∀ i ∉ Z, ∀ i' ∉ Z, g i = g i' := by
    intro i hi i' hi'
    let N : Fin m → Finset (Fin m) := fun i =>
      (D.outer.spoiled i Z).biUnion id
    have hN : ∀ i ∉ Z, (N i).card ≤ Z.card * L := fun i hi => by
      refine (card_biUnion_le_card_mul _ _ L fun T hT => ?_).trans
        (Nat.mul_le_mul_right _ (D.outer.card_spoiled_le hi))
      exact (D.outer.card_eq T (D.outer.mem_spoiled.mp hT).1).le
    have hlt : (N i ∪ N i' ∪ {i, i'}).card < Fintype.card (Fin m) := by
      have h1 := card_union_le (N i ∪ N i') {i, i'}
      have h2 := card_union_le (N i) (N i')
      have h3 := hN i hi
      have h4 := hN i' hi'
      have h5 : ({i, i'} : Finset (Fin m)).card ≤ 2 := card_le_two
      have h6 : 5 * (Z.card * L) ≤ m := by rw [← mul_assoc, mul_right_comm]; exact hZ
      rw [Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ : ∃ j, j ∉ N i ∪ N i' ∪ {i, i'} := by
      by_contra hcon
      push Not at hcon
      rw [eq_univ_iff_forall.mpr hcon, card_univ] at hlt
      exact lt_irrefl _ hlt
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hj
    have step : ∀ l ∉ Z, l ≠ j → j ∉ N l → g l = g j := fun l _ hlj hjN => by
      obtain ⟨T, ⟨hT, h1, h2⟩, -⟩ := D.outer.existsUnique_block l j hlj
      refine block T hT (fun z hz hzZ => hjN ?_) l h1 j h2
      exact mem_biUnion.mpr ⟨T, D.outer.mem_spoiled.mpr ⟨hT, h1, z, hzZ, hz⟩, h2⟩
    exact (step i hi (Ne.symm hj.2.1) hj.1.1).trans (step i' hi' (Ne.symm hj.2.2) hj.1.2).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ Z := by
    by_contra hcon
    push Not at hcon
    have := congrArg card (eq_univ_iff_forall.mpr hcon)
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨hG₀, -⟩ := hg' i₀ hi₀
  refine ⟨g i₀, hG₀, ?_⟩
  by_contra hne
  set π : Equiv.Perm (F ⊕ (Fin m × H)) := (leftAction F (Fin m) H (g i₀))⁻¹ * σ with hπ
  have hπa : π ∈ (D.design ω).aut :=
    (D.design ω).aut.mul_mem ((D.design ω).aut.inv_mem (D.action_mem_aut ω hG₀)) hσ
  obtain ⟨p, hp⟩ : ∃ p, π p ≠ p := by
    by_contra hcon
    push Not at hcon
    have : π = 1 := Equiv.ext hcon
    exact hne (inv_mul_eq_one.mp this)
  have hfix := card_fixed_le hk (D.design ω) hπa hp
  have hsub : ((univ \ Z) ×ˢ (univ : Finset H)).card ≤ (univ.filter fun y => π y = y).card := by
    refine card_le_card_of_injOn (fun q => Sum.inr q) (fun q hq => ?_)
      fun _ _ _ _ h => Sum.inr.inj h
    have hq1 : q.1 ∉ Z := (mem_sdiff.mp (mem_product.mp hq).1).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (leftAction F (Fin m) H (g i₀))⁻¹ (σ (Sum.inr (q.1, q.2))) = Sum.inr q
    rw [Equiv.Perm.inv_eq_iff_eq, hτ _ hq1, (hg' _ hq1).2, conn _ hq1 _ hi₀]
    rfl
  rw [card_product, card_univ, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin] at hsub
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hfix
  have hh : 0 < Fintype.card H := Fintype.card_pos
  generalize Fintype.card H = h at *
  generalize Fintype.card F = f at *
  generalize (univ.filter fun y => π y = y).card = Φ at *
  generalize Z.card = z at *
  have h1 : (k - 1) * ((m - z) * h) ≤ f + m * h + (k - 1) * (k - 3) :=
    (Nat.mul_le_mul_left _ hsub).trans (hfix.trans (Nat.add_le_add_right (Nat.sub_le _ _) _))
  have h2 : 14 * (m * h) ≤ 15 * ((m - z) * h) := by
    rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h3 : m ≤ m * h := Nat.le_mul_of_pos_right _ hh
  have h4 : (k - 1) * (k - 3) * 10 ≤ (k - 1) * (m * h) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have h5 : (k - 1) * (14 * (m * h)) ≤ (k - 1) * (15 * ((m - z) * h)) := Nat.mul_le_mul_left _ h2
  have h6 : 2 * ((m - z) * h) ≤ (k - 1) * ((m - z) * h) := Nat.mul_le_mul_right _ (by omega)
  have h7 : (k - 1) * (14 * (m * h)) = 14 * ((k - 1) * (m * h)) := by ring
  have h8 : (k - 1) * (15 * ((m - z) * h)) = 15 * ((k - 1) * ((m - z) * h)) := by ring
  omega

end Ansatz

end Steiner

end
