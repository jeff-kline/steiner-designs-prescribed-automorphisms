-- SPDX-License-Identifier: GPL-3.0-only
module

public import GBRD.Complement

/-! Necessity: the "only if" direction of Theorem 1. -/

@[expose] public section

namespace GBRD

variable {k v t : ℕ} {G : Type} [Group G] [Fintype G]

/-- The pairs `i < j` of points. -/
def pairs (v : ℕ) : Finset (Fin v × Fin v) := Finset.univ.filter (fun p => p.1 < p.2)

theorem mem_pairs (p : Fin v × Fin v) : p ∈ pairs v ↔ p.1 < p.2 := by
  simp [pairs]

/-- The number of pairs inside a set of points. -/
theorem card_pairs_in (S : Finset (Fin v)) :
    ((pairs v).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card = S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, mem_pairs] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hp.2.1
    · exact hp.2.2
  · intro p hp q hq h
    rw [Finset.mem_filter, mem_pairs] at hp hq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin v)) := h ▸ Finset.mem_insert_self _ _
    have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin v)) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hp1 := hp.1
    have hq1 := hq.1
    apply Prod.ext <;> omega
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hT.2
    have hx : x ∈ S := hT.1 (Finset.mem_insert_self _ _)
    have hy : y ∈ S := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨(x, y), Finset.mem_filter.2 ⟨(mem_pairs _).2 h, hx, hy⟩, rfl⟩
    · exact ⟨(y, x), Finset.mem_filter.2 ⟨(mem_pairs _).2 h, hy, hx⟩, Finset.pair_comm _ _⟩

/-- The number of pairs inside a set of points that contain a given one of its points. -/
theorem card_pairs_at (S : Finset (Fin v)) (a : Fin v) (ha : a ∈ S) :
    ((pairs v).filter (fun p => (p.1 ∈ S ∧ p.2 ∈ S) ∧ (p.1 = a ∨ p.2 = a))).card
      = S.card - 1 := by
  rw [← Finset.card_erase_of_mem ha]
  symm
  refine Finset.card_bij (fun c _ => if c < a then (c, a) else (a, c)) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_erase] at hc
    rw [Finset.mem_filter, mem_pairs]
    by_cases h : c < a
    · rw [ite_eq_left h]
      exact ⟨h, ⟨hc.2, ha⟩, Or.inr rfl⟩
    · rw [ite_eq_right h]
      have h' : a < c := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hc.1)
      exact ⟨h', ⟨ha, hc.2⟩, Or.inl rfl⟩
  · intro c hc d hd h
    rw [Finset.mem_erase] at hc hd
    have h1 := hc.1
    have h2 := hd.1
    split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega
  · intro p hp
    rw [Finset.mem_filter, mem_pairs] at hp
    obtain ⟨hlt, ⟨h1, h2⟩, h | h⟩ := hp
    · refine ⟨p.2, Finset.mem_erase.2 ⟨by omega, h2⟩, ?_⟩
      rw [ite_eq_right (by omega), ← h]
    · refine ⟨p.1, Finset.mem_erase.2 ⟨by omega, h1⟩, ?_⟩
      rw [ite_eq_left (by omega), ← h]

/-- A weighted count of the tags, evaluated block by block. -/
theorem weigh (c : SBlock k v G → ℤ) (t : ℤ) (h : IsIntDesign c t)
    (w : Fin v → Fin v → G → ℤ) :
    ∑ p ∈ pairs v, ∑ x : G, w p.1 p.2 x * t
      = ∑ b : SBlock k v G, c b * ∑ p ∈ pairs v,
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then w p.1 p.2 (b.pot p.1 * (b.pot p.2)⁻¹) else 0) := by
  have h1 : ∀ p ∈ pairs v, ∑ x : G, w p.1 p.2 x * t
      = ∑ b : SBlock k v G, c b *
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then w p.1 p.2 (b.pot p.1 * (b.pot p.2)⁻¹) else 0) := by
    intro p hp
    have h2 : ∀ x : G, w p.1 p.2 x * t
        = ∑ b : SBlock k v G, (if b.Uses p.1 p.2 x then w p.1 p.2 x * c b else 0) := by
      intro x
      rw [← h p.1 p.2 ((mem_pairs p).1 hp) x, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : p.1 ∈ b.supp ∧ p.2 ∈ b.supp
    · rw [ite_eq_left hb, Finset.sum_eq_single (b.pot p.1 * (b.pot p.2)⁻¹)]
      · have hu : b.Uses p.1 p.2 (b.pot p.1 * (b.pot p.2)⁻¹) := ⟨hb.1, hb.2, rfl⟩
        rw [ite_eq_left hu, mul_comm]
      · intro x _ hx
        exact ite_eq_right (fun hu => hx hu.2.2.symm)
      · intro hx
        exact absurd (Finset.mem_univ _) hx
    · rw [ite_eq_right hb, mul_zero]
      exact Finset.sum_eq_zero (fun x _ => ite_eq_right (fun hu => hb ⟨hu.1, hu.2.1⟩))
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => (Finset.mul_sum _ _ _).symm)

/-- A group of order twice an odd number has an additive map to `ZMod 2` taking the value `1`
on half of its elements. -/
theorem exists_sign (hn : Fintype.card G % 4 = 2) :
    ∃ s : G → ZMod 2, (∀ a b, s (a * b⁻¹) = s a + s b) ∧
      (Finset.univ.filter (fun g => s g = 1)).card * 2 = Fintype.card G := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : G, orderOf z = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact exists_prime_orderOf_dvd_card 2 (by omega)
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hz
    omega
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hφ : ∀ a b : G, φ a b = a * b := fun _ _ => rfl
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 := Equiv.congr_fun hab 1
    rwa [hφ, hφ, mul_one, mul_one] at h1
  have hord : orderOf (φ z) = 2 := by rw [orderOf_injective φ hφinj, hz]
  have hsupp : (φ z).support = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun a => ?_)
    rw [Equiv.Perm.mem_support, hφ]
    intro h
    exact hz1 (mul_eq_right.1 h)
  have hsign : Equiv.Perm.sign (φ z) = -1 := by
    obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (σ := φ z) (by rw [hord]; exact Nat.prime_two)
    have hsum := Equiv.Perm.sum_cycleType (φ z)
    rw [hm, hord, hsupp, Finset.card_univ, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [Equiv.Perm.sign_of_cycleType, hm, hord, Multiset.sum_replicate, Multiset.card_replicate,
      smul_eq_mul]
    exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψz : ψ z = -1 := hsign
  let s : G → ZMod 2 := fun g => if ψ g = 1 then 0 else 1
  have hu : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
  have h01 : (-1 : ℤˣ) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hmul : ∀ a b, s (a * b) = s a + s b := by
    intro a b
    simp only [s, map_mul]
    rcases hu (ψ a) with ha | ha <;> rcases hu (ψ b) with hb | hb <;> simp [ha, hb, h01, h11]
  have hinv : ∀ b, s b⁻¹ = s b := by
    intro b
    simp only [s, map_inv, inv_eq_one]
  refine ⟨s, fun a b => by rw [hmul, hinv], ?_⟩
  have hsz : s z = 1 := by simp [s, hψz, h01]
  have hflip : ∀ g, s (z * g) = 1 ↔ ¬ s g = 1 := by
    intro g
    have h2 : ∀ y : ZMod 2, (1 + y = 1 ↔ ¬ y = 1) := by decide
    rw [hmul, hsz]
    exact h2 (s g)
  have heq : (Finset.univ.filter (fun g => s g = 1)).card
      = (Finset.univ.filter (fun g => ¬ s g = 1)).card := by
    refine Finset.card_equiv (Equiv.mulLeft z) (fun g => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
    rw [hflip, not_not]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (fun g => s g = 1)
  rw [Finset.card_univ] at htot
  omega

/-- Necessity for integer combinations of signed blocks. -/
theorem admissible_of_isIntDesign (hk : 3 ≤ k) (hv : k < v) (c : SBlock k v G → ℤ)
    (h : IsIntDesign c (t : ℤ)) : Admissible k v (Fintype.card G) t := by
  have hpairs : (pairs v).card = v.choose 2 := by
    have h1 := card_pairs_in (Finset.univ : Finset (Fin v))
    simpa using h1
  refine ⟨?_, ?_, ?_⟩
  · have a : Fin v := ⟨0, by omega⟩
    have hw := weigh c (t : ℤ) h (fun i j _ => if i = a ∨ j = a then 1 else 0)
    have hL : ∑ p ∈ pairs v, ∑ _x : G, (if p.1 = a ∨ p.2 = a then (1 : ℤ) else 0) * (t : ℤ)
        = ((Fintype.card G * t * (v - 1) : ℕ) : ℤ) := by
      have h1 : ((pairs v).filter (fun p => p.1 = a ∨ p.2 = a)).card = v - 1 := by
        have h2 := card_pairs_at (Finset.univ : Finset (Fin v)) a (Finset.mem_univ _)
        simpa using h2
      have h3 : ∀ p : Fin v × Fin v,
          ∑ _x : G, (if p.1 = a ∨ p.2 = a then (1 : ℤ) else 0) * (t : ℤ)
            = if p.1 = a ∨ p.2 = a then (Fintype.card G : ℤ) * t else 0 := by
        intro p
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun p _ => h3 p), ← Finset.sum_filter, Finset.sum_const, h1,
        nsmul_eq_mul]
      push_cast
      ring
    have hR : ∀ b : SBlock k v G, c b * ∑ p ∈ pairs v,
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then (if p.1 = a ∨ p.2 = a then (1 : ℤ) else 0) else 0)
        = ((k - 1 : ℕ) : ℤ) * (if a ∈ b.supp then c b else 0) := by
      intro b
      have h4 : ∀ p : Fin v × Fin v,
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then (if p.1 = a ∨ p.2 = a then (1 : ℤ) else 0) else 0)
            = if (p.1 ∈ b.supp ∧ p.2 ∈ b.supp) ∧ (p.1 = a ∨ p.2 = a) then 1 else 0 :=
        fun p => (ite_and _ _ _ _).symm
      rw [Finset.sum_congr rfl (fun p _ => h4 p), Finset.sum_boole]
      by_cases ha : a ∈ b.supp
      · rw [card_pairs_at b.supp a ha, b.card_supp, ite_eq_left ha, mul_comm]
      · have h5 : (pairs v).filter
            (fun p => (p.1 ∈ b.supp ∧ p.2 ∈ b.supp) ∧ (p.1 = a ∨ p.2 = a)) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 (fun p _ hp => ?_)
          obtain ⟨⟨h1, h2⟩, h3 | h3⟩ := hp
          · exact ha (h3 ▸ h1)
          · exact ha (h3 ▸ h2)
        rw [h5, ite_eq_right ha]
        simp
    rw [hL, Finset.sum_congr rfl (fun b _ => hR b), ← Finset.mul_sum] at hw
    exact Int.natCast_dvd_natCast.1 ⟨_, hw⟩
  · have hw := weigh c (t : ℤ) h (fun _ _ _ => 1)
    have hL : ∑ _p ∈ pairs v, ∑ _x : G, (1 : ℤ) * (t : ℤ)
        = ((Fintype.card G * t * v.choose 2 : ℕ) : ℤ) := by
      simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hpairs]
      push_cast
      ring
    have hR : ∀ b : SBlock k v G, c b * ∑ p ∈ pairs v,
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then (1 : ℤ) else 0)
        = ((k.choose 2 : ℕ) : ℤ) * c b := by
      intro b
      rw [Finset.sum_boole, card_pairs_in, b.card_supp, mul_comm]
    rw [hL, Finset.sum_congr rfl (fun b _ => hR b), ← Finset.mul_sum] at hw
    exact Int.natCast_dvd_natCast.1 ⟨_, hw⟩
  · intro hkodd hn htodd
    obtain ⟨s, hs, hcard⟩ := exists_sign (G := G) hn
    set m := (Finset.univ.filter (fun g => s g = 1)).card with hm
    have hw := weigh c (t : ℤ) h (fun _ _ x => if s x = 1 then 1 else 0)
    have hL : ∑ _p ∈ pairs v, ∑ x : G, (if s x = 1 then (1 : ℤ) else 0) * (t : ℤ)
        = ((v.choose 2 * m * t : ℕ) : ℤ) := by
      have h1 : ∑ x : G, (if s x = 1 then (1 : ℤ) else 0) * (t : ℤ) = (m : ℤ) * t := by
        rw [← Finset.sum_mul, Finset.sum_boole, hm]
      rw [Finset.sum_const, h1, hpairs, nsmul_eq_mul]
      push_cast
      ring
    have h2 : ∀ y : ZMod 2, (((if y = 1 then (1 : ℤ) else 0) : ℤ) : ZMod 2) = y := by decide
    have hk1 : ((k - 1 : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff_even]
      obtain ⟨q, hq⟩ := hkodd
      exact ⟨q, by omega⟩
    have hR : ∀ b : SBlock k v G, ((∑ p ∈ pairs v,
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then
            (if s (b.pot p.1 * (b.pot p.2)⁻¹) = 1 then (1 : ℤ) else 0) else 0) : ℤ) : ZMod 2)
        = 0 := by
      intro b
      set f : Fin v → ZMod 2 := fun a => s (b.pot a) with hf
      have h3 : ∀ p ∈ pairs v,
          (((if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then
            (if s (b.pot p.1 * (b.pot p.2)⁻¹) = 1 then (1 : ℤ) else 0) else 0) : ℤ) : ZMod 2)
          = ∑ a ∈ b.supp,
              (if (p.1 ∈ b.supp ∧ p.2 ∈ b.supp) ∧ (p.1 = a ∨ p.2 = a) then f a else 0) := by
        intro p hp
        have hne : p.1 ≠ p.2 := ne_of_lt ((mem_pairs p).1 hp)
        by_cases hb : p.1 ∈ b.supp ∧ p.2 ∈ b.supp
        · have h4 : ∀ a : Fin v,
              (if (p.1 ∈ b.supp ∧ p.2 ∈ b.supp) ∧ (p.1 = a ∨ p.2 = a) then f a else 0)
                = (if p.1 = a then f a else 0) + (if p.2 = a then f a else 0) := by
            intro a
            by_cases h1 : p.1 = a
            · have h5 : ¬ p.2 = a := fun h => hne (h1.trans h.symm)
              rw [ite_eq_left ⟨hb, Or.inl h1⟩, ite_eq_left h1, ite_eq_right h5, add_zero]
            · by_cases h5 : p.2 = a
              · rw [ite_eq_left ⟨hb, Or.inr h5⟩, ite_eq_right h1, ite_eq_left h5, zero_add]
              · rw [ite_eq_right (fun h => h.2.elim h1 h5), ite_eq_right h1, ite_eq_right h5, add_zero]
          rw [ite_eq_left hb, h2, hs, Finset.sum_congr rfl (fun a _ => h4 a), Finset.sum_add_distrib,
            Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left hb.1, ite_eq_left hb.2]
        · rw [ite_eq_right hb, Int.cast_zero]
          exact (Finset.sum_eq_zero (fun a _ => ite_eq_right (fun h => hb h.1))).symm
      have h6 : ∀ a ∈ b.supp, ∑ p ∈ pairs v,
          (if (p.1 ∈ b.supp ∧ p.2 ∈ b.supp) ∧ (p.1 = a ∨ p.2 = a) then f a else 0) = 0 := by
        intro a ha
        rw [← Finset.sum_filter, Finset.sum_const, card_pairs_at b.supp a ha, b.card_supp,
          nsmul_eq_mul, hk1, zero_mul]
      rw [Int.cast_sum, Finset.sum_congr rfl h3, Finset.sum_comm]
      exact Finset.sum_eq_zero h6
    have h7 := congrArg (fun z : ℤ => (z : ZMod 2)) hw
    rw [hL, Int.cast_sum] at h7
    have h8 : ∑ b : SBlock k v G, ((c b * ∑ p ∈ pairs v,
          (if p.1 ∈ b.supp ∧ p.2 ∈ b.supp then
            (if s (b.pot p.1 * (b.pot p.2)⁻¹) = 1 then (1 : ℤ) else 0) else 0) : ℤ) : ZMod 2)
        = 0 :=
      Finset.sum_eq_zero (fun b _ => by rw [Int.cast_mul, hR b, mul_zero])
    rw [h8, Int.cast_natCast, ZMod.natCast_eq_zero_iff_even, Nat.even_mul, Nat.even_mul] at h7
    have hmodd : ¬ Even m := by
      rw [Nat.even_iff]
      omega
    have heven : Even (v.choose 2) :=
      (h7.resolve_right (Nat.not_even_iff_odd.2 htodd)).resolve_right hmodd
    have h9 : v * (v - 1) % 4 = 0 := by
      have h10 : 2 * v.choose 2 = v * (v - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self v).two_dvd
      have h11 := Nat.even_iff.1 heven
      omega
    rw [Nat.mul_mod] at h9
    have h12 : (v - 1) % 4 = (v % 4 + 3) % 4 := by omega
    rw [h12] at h9
    have h13 : v % 4 < 4 := Nat.mod_lt _ (by omega)
    by_contra hcon
    have h14 : v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases h14 with h15 | h15 <;> rw [h15] at h9 <;> omega

/-- Theorem 1, "only if", repeated blocks allowed. -/
theorem admissible_of_isDesign (hk : 3 ≤ k) (hv : k < v) (μ : SBlock k v G → ℕ)
    (h : IsDesign μ t) : Admissible k v (Fintype.card G) t := by
  refine admissible_of_isIntDesign hk hv (fun b => (μ b : ℤ)) (fun i j hij x => ?_)
  rw [← Nat.cast_sum, h i j hij x]

/-- A simple design uses a tag at most `P` times. -/
theorem le_P_of_isSimpleDesign (hk : 3 ≤ k) (hv : k < v) (B : Finset (SBlock k v G))
    (h : IsSimpleDesign B t) : t ≤ P k v (Fintype.card G) := by
  have hij : (⟨0, by omega⟩ : Fin v) < ⟨1, by omega⟩ := Nat.zero_lt_one
  rw [← h _ _ hij 1, ← card_filter_uses (G := G) (by omega : 2 ≤ k) _ _ hij 1]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

/-- Theorem 1, "only if", simple designs. -/
theorem theorem_one_necessity_simple (hk : 3 ≤ k) (hv : k < v) (B : Finset (SBlock k v G))
    (h : IsSimpleDesign B t) :
    Admissible k v (Fintype.card G) t ∧ t ≤ P k v (Fintype.card G) := by
  refine ⟨admissible_of_isIntDesign hk hv (fun b => if b ∈ B then 1 else 0)
    (fun i j hij x => ?_), le_P_of_isSimpleDesign hk hv B h⟩
  have h1 : (Finset.univ.filter (fun b : SBlock k v G => b.Uses i j x)).filter (fun b => b ∈ B)
      = B.filter (fun b => b.Uses i j x) := by
    ext b
    simp [and_comm]
  rw [Finset.sum_boole, h1, h i j hij x]

end GBRD

end
