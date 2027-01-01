-- SPDX-License-Identifier: GPL-3.0-only
module

public import GBRD.Definitions

/-! The full set of blocks and complementation (Sections 2 and 6). -/

@[expose] public section

namespace GBRD

variable {k v t : ℕ} {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
/-- A block is determined by its support and its quotients. -/
theorem SBlock.eq_of_quot (b b' : SBlock k v G) (hs : b.supp = b'.supp)
    (h : ∀ a ∈ b.supp, ∀ c ∈ b.supp, b.pot a * (b.pot c)⁻¹ = b'.pot a * (b'.pot c)⁻¹) :
    b = b' := by
  obtain ⟨u, _, hu⟩ := normalize b.supp b.card_supp b.pot
  exact (hu b ⟨rfl, fun _ _ _ _ => rfl⟩).trans
    (hu b' ⟨hs.symm, fun a ha c hc => (h a ha c hc).symm⟩).symm

/-- Exactly `P` signed blocks use a given tag (Section 2). -/
theorem card_filter_uses (hk : 2 ≤ k) (i j : Fin v) (hij : i < j) (x : G) :
    (Finset.univ.filter (fun b : SBlock k v G => b.Uses i j x)).card
      = P k v (Fintype.card G) := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  set R : Finset (Fin v) := (Finset.univ.erase i).erase j with hR
  set s := (R.powersetCard (k - 2)).sigma (fun T : Finset (Fin v) =>
    Fintype.piFinset (fun a => if a ∈ T then (Finset.univ : Finset G) else {1})) with hsdef
  have hRcard : R.card = v - 2 := by
    rw [hR, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hscard : s.card = P k v (Fintype.card G) := by
    have h1 : ∀ T ∈ R.powersetCard (k - 2),
        (Fintype.piFinset (fun a => if a ∈ T then (Finset.univ : Finset G) else {1})).card
          = Fintype.card G ^ (k - 2) := by
      intro T hT
      rw [Fintype.card_piFinset]
      have h2 : ∀ a : Fin v, (if a ∈ T then (Finset.univ : Finset G) else {1}).card
          = if a ∈ T then Fintype.card G else 1 := by
        intro a
        split_ifs <;> simp
      simp only [h2]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
        (Finset.mem_powersetCard.1 hT).2]
    rw [hsdef, Finset.card_sigma, Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.card_powersetCard, hRcard, smul_eq_mul, P]
  rw [← hscard]
  refine Finset.card_bij (fun b _ =>
      ⟨(b.supp.erase i).erase j,
        fun a => if a ∈ (b.supp.erase i).erase j then b.pot a * (b.pot j)⁻¹ else 1⟩) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hi, hj, _⟩ := (Finset.mem_filter.1 hb).2
    rw [hsdef, Finset.mem_sigma, Finset.mem_powersetCard, Fintype.mem_piFinset]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha
      simp only [Finset.mem_erase] at ha
      simp only [hR, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨ha.1, ha.2.1⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hj⟩),
        Finset.card_erase_of_mem hi, b.card_supp]
      omega
    · intro a
      dsimp only
      split_ifs <;> simp
  · intro b hb b' hb' h
    obtain ⟨hi, hj, hx⟩ := (Finset.mem_filter.1 hb).2
    obtain ⟨hi', hj', hx'⟩ := (Finset.mem_filter.1 hb').2
    obtain ⟨hT, hf⟩ := Sigma.mk.inj_iff.1 h
    have hf := eq_of_heq hf
    have hrec : ∀ S : Finset (Fin v), i ∈ S → j ∈ S → insert i (insert j ((S.erase i).erase j)) = S := by
      intro S h1 h2
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hne.symm, h2⟩), Finset.insert_erase h1]
    have hs : b.supp = b'.supp := by
      rw [← hrec b.supp hi hj, ← hrec b'.supp hi' hj', hT]
    have hq : ∀ a ∈ b.supp, b.pot a * (b.pot j)⁻¹ = b'.pot a * (b'.pot j)⁻¹ := by
      intro a ha
      by_cases hai : a = i
      · rw [hai, hx, hx']
      by_cases haj : a = j
      · rw [haj, mul_inv_cancel, mul_inv_cancel]
      have h1 : a ∈ (b.supp.erase i).erase j :=
        Finset.mem_erase.2 ⟨haj, Finset.mem_erase.2 ⟨hai, ha⟩⟩
      have h2 : a ∈ (b'.supp.erase i).erase j := hT ▸ h1
      have h3 := congrFun hf a
      simp only [ite_eq_left h1, ite_eq_left h2] at h3
      exact h3
    refine SBlock.eq_of_quot b b' hs (fun a ha c hc => ?_)
    have e : ∀ p : Fin v → G, p a * (p c)⁻¹ = (p a * (p j)⁻¹) * (p c * (p j)⁻¹)⁻¹ := by
      intro p
      group
    rw [e b.pot, e b'.pot, hq a ha, hq c hc]
  · rintro ⟨T, f⟩ hTf
    rw [hsdef, Finset.mem_sigma, Finset.mem_powersetCard, Fintype.mem_piFinset] at hTf
    obtain ⟨⟨hTR, hTc⟩, hf⟩ := hTf
    dsimp only at hTR hTc hf
    have hiT : i ∉ T := fun h => by
      have := hTR h
      simp [hR] at this
    have hjT : j ∉ T := fun h => by
      have := hTR h
      simp [hR] at this
    have hijT : i ∉ insert j T := by
      rw [Finset.mem_insert]
      exact not_or.2 ⟨hne, hiT⟩
    have hcard : (insert i (insert j T)).card = k := by
      rw [Finset.card_insert_of_notMem hijT, Finset.card_insert_of_notMem hjT, hTc]
      omega
    set g : Fin v → G := fun a => if a = i then x else if a = j then 1 else f a with hg
    obtain ⟨b, ⟨hbs, hbq⟩, _⟩ := normalize (insert i (insert j T)) hcard g
    have hi : i ∈ insert i (insert j T) := Finset.mem_insert_self _ _
    have hj : j ∈ insert i (insert j T) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hgj : g j = 1 := by simp [hg, hne.symm]
    have hgi : g i = x := by simp [hg]
    have huse : b.Uses i j x := by
      refine ⟨hbs.symm ▸ hi, hbs.symm ▸ hj, ?_⟩
      rw [hbq i hi j hj, hgi, hgj, inv_one, mul_one]
    have hT : (b.supp.erase i).erase j = T := by
      rw [hbs, Finset.erase_insert hijT, Finset.erase_insert hjT]
    refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, huse⟩, ?_⟩
    refine Sigma.ext hT (heq_of_eq (funext fun a => ?_))
    dsimp only
    rw [hT]
    by_cases ha : a ∈ T
    · have haS : a ∈ insert i (insert j T) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
      have hai : a ≠ i := fun h => hiT (h ▸ ha)
      have haj : a ≠ j := fun h => hjT (h ▸ ha)
      rw [ite_eq_left ha, hbq a haS j hj, hgj, inv_one, mul_one]
      simp [hg, hai, haj]
    · rw [ite_eq_right ha]
      have := hf a
      rw [ite_eq_right ha, Finset.mem_singleton] at this
      exact this.symm

/-- The full set of signed blocks is a simple design of multiplicity `P`. -/
theorem isSimpleDesign_univ (hk : 2 ≤ k) :
    IsSimpleDesign (Finset.univ : Finset (SBlock k v G)) (P k v (Fintype.card G)) := by
  intro i j hij x
  exact card_filter_uses hk i j hij x

/-- One copy of every signed block is a design of multiplicity `P`. -/
theorem isDesign_one (hk : 2 ≤ k) :
    IsDesign (fun _ : SBlock k v G => 1) (P k v (Fintype.card G)) := by
  intro i j hij x
  rw [← Finset.card_eq_sum_ones]
  exact card_filter_uses hk i j hij x

/-- Complementation exchanges multiplicities `t` and `P - t`. -/
theorem isSimpleDesign_compl_iff (hk : 2 ≤ k) (hv : 2 ≤ v)
    (ht : t ≤ P k v (Fintype.card G)) (B : Finset (SBlock k v G)) :
    IsSimpleDesign Bᶜ (P k v (Fintype.card G) - t) ↔ IsSimpleDesign B t := by
  have _ := hv
  have key : ∀ i j : Fin v, i < j → ∀ x : G,
      (B.filter (fun b => b.Uses i j x)).card + (Bᶜ.filter (fun b => b.Uses i j x)).card
        = P k v (Fintype.card G) := by
    intro i j hij x
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right),
      ← Finset.filter_union, Finset.union_compl, card_filter_uses hk i j hij x]
  constructor
  · intro h i j hij x
    have h1 := h i j hij x
    have h2 := key i j hij x
    omega
  · intro h i j hij x
    have h1 := h i j hij x
    have h2 := key i j hij x
    omega

set_option linter.unusedSectionVars false in
/-- The only simple design of multiplicity `0` is empty. -/
theorem isSimpleDesign_zero_iff (hk : 2 ≤ k) (B : Finset (SBlock k v G)) :
    IsSimpleDesign B 0 ↔ B = ∅ := by
  constructor
  · intro h
    refine Finset.eq_empty_of_forall_notMem (fun b hb => ?_)
    have h2 : 1 < b.supp.card := by
      rw [b.card_supp]
      omega
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 h2
    have main : ∀ i ∈ b.supp, ∀ j ∈ b.supp, i < j → False := by
      intro i hi j hj hij
      have h0 := h i j hij (b.pot i * (b.pot j)⁻¹)
      rw [Finset.card_eq_zero] at h0
      have hm : b ∈ B.filter (fun b' => b'.Uses i j (b.pot i * (b.pot j)⁻¹)) :=
        Finset.mem_filter.2 ⟨hb, hi, hj, rfl⟩
      rw [h0] at hm
      simp at hm
    rcases lt_or_gt_of_ne hac with h3 | h3
    · exact main a ha c hc h3
    · exact main c hc a ha h3
  · rintro rfl i j _ x
    simp

/-- The only simple design of multiplicity `P` is the full set. -/
theorem isSimpleDesign_P_iff (hk : 2 ≤ k) (hv : 2 ≤ v) (B : Finset (SBlock k v G)) :
    IsSimpleDesign B (P k v (Fintype.card G)) ↔ B = Finset.univ := by
  have h := isSimpleDesign_compl_iff hk hv (le_refl (P k v (Fintype.card G))) B
  rw [Nat.sub_self, isSimpleDesign_zero_iff hk, Finset.compl_eq_empty_iff] at h
  exact h.symm

/-- The numbers of simple designs of multiplicities `t` and `P - t` agree. -/
theorem card_simpleDesign_symm (hk : 2 ≤ k) (hv : 2 ≤ v)
    (ht : t ≤ P k v (Fintype.card G)) :
    Nat.card {B : Finset (SBlock k v G) // IsSimpleDesign B t}
      = Nat.card {B : Finset (SBlock k v G) //
          IsSimpleDesign B (P k v (Fintype.card G) - t)} := by
  exact Nat.card_congr (Equiv.subtypeEquiv
    (⟨compl, compl, compl_compl, compl_compl⟩ :
      Finset (SBlock k v G) ≃ Finset (SBlock k v G))
    (fun B => (isSimpleDesign_compl_iff hk hv ht B).symm))

/-- The endpoint counts are one (Theorem 2, last sentence). -/
theorem card_simpleDesign_endpoints (hk : 2 ≤ k) (hv : 2 ≤ v) :
    Nat.card {B : Finset (SBlock k v G) // IsSimpleDesign B 0} = 1 ∧
      Nat.card {B : Finset (SBlock k v G) //
          IsSimpleDesign B (P k v (Fintype.card G))} = 1 := by
  constructor
  · exact Nat.card_eq_one_iff_exists.2
      ⟨⟨∅, (isSimpleDesign_zero_iff hk _).2 rfl⟩,
        fun y => Subtype.ext ((isSimpleDesign_zero_iff hk _).1 y.2)⟩
  · exact Nat.card_eq_one_iff_exists.2
      ⟨⟨Finset.univ, isSimpleDesign_univ hk⟩,
        fun y => Subtype.ext ((isSimpleDesign_P_iff hk hv _).1 y.2)⟩

end GBRD

end
