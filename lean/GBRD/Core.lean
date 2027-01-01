-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-!
# The algebraic core of the integral theorem

`E i j x` is the class of the tag with pair `ij` and quotient `x` in an abelian group in which every
signed block vanishes. The main result `Vanishing.total` says that the constant target `t` vanishes
there as soon as `t` is admissible. Section 7 of the paper ("Repetitions") uses this statement;
the argument for the nonidentity quotients is a shorter one that works for all `v ≥ k + 1`.
-/

@[expose] public section

namespace GBRD
namespace Core

open Finset

universe u w

variable {V : Type u} [Fintype V] [LinearOrder V] {Q : Type w} [AddCommGroup Q]

/-- The sum of `F i j` over the pairs `i < j` of `S`. -/
def pairSum (S : Finset V) (F : V → V → Q) : Q :=
  ∑ i ∈ S, ∑ j ∈ S, if i < j then F i j else 0

omit [Fintype V] in
theorem pairSum_congr {S : Finset V} {F F' : V → V → Q}
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → F i j = F' i j) : pairSum S F = pairSum S F' := by
  unfold pairSum
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases hij : i < j
  · simp [hij, h i hi j hj hij]
  · simp [hij]

omit [Fintype V] in
theorem pairSum_add (S : Finset V) (F F' : V → V → Q) :
    pairSum S (fun i j => F i j + F' i j) = pairSum S F + pairSum S F' := by
  unfold pairSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

omit [Fintype V] in
theorem pairSum_nsmul (S : Finset V) (m : ℕ) (F : V → V → Q) :
    pairSum S (fun i j => m • F i j) = m • pairSum S F := by
  unfold pairSum
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

omit [Fintype V] in
theorem pairSum_insert {S : Finset V} {F : V → V → Q} (hF : ∀ i j, i ≠ j → F i j = F j i)
    {a : V} (ha : a ∉ S) : pairSum (insert a S) F = pairSum S F + ∑ j ∈ S, F a j := by
  have h : ∑ j ∈ S, F a j
      = ∑ j ∈ S, (if a < j then F a j else 0) + ∑ j ∈ S, (if j < a then F j a else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun e => ha (e ▸ hj)
    rcases lt_or_gt_of_ne hne with h1 | h1
    · simp [h1, h1.asymm]
    · simp [h1, h1.asymm, hF a j hne]
  rw [h]
  unfold pairSum
  simp only [sum_insert ha, sum_add_distrib, lt_irrefl, ↓reduceIte]
  abel

omit [Fintype V] in
/-- Closed form of the pair sum of `B + u i + u j`. -/
theorem pairSum_form (B : Q) (u : V → Q) (S : Finset V) :
    pairSum S (fun i j => B + u i + u j)
      = S.card.choose 2 • B + (S.card - 1) • ∑ i ∈ S, u i := by
  induction S using Finset.induction_on with
  | empty => simp [pairSum]
  | insert a S ha ih =>
    rw [pairSum_insert (fun i j _ => by abel) ha, ih, card_insert_of_notMem ha, sum_insert ha]
    have hs : (S.card - 1) • ∑ i ∈ S, u i + ∑ i ∈ S, u i = S.card • ∑ i ∈ S, u i := by
      rcases S.eq_empty_or_nonempty with rfl | h
      · simp
      · rw [← succ_nsmul, Nat.sub_add_cancel h.card_pos]
    have hc : (S.card + 1).choose 2 = S.card + S.card.choose 2 := by
      rw [Nat.choose_succ_succ' S.card 1, Nat.choose_one_right]
    have hb : ∑ j ∈ S, (B + u a + u j) = S.card • B + S.card • u a + ∑ j ∈ S, u j := by
      rw [sum_add_distrib, sum_const, smul_add]
    rw [hb, hc, Nat.add_sub_cancel, smul_add, add_smul, ← hs]
    abel

omit [LinearOrder V] in
theorem exists_avoid [DecidableEq V] (A : Finset V) (m : ℕ) (h : m + A.card ≤ Fintype.card V) :
    ∃ R : Finset V, R.card = m ∧ ∀ x ∈ A, x ∉ R := by
  obtain ⟨R, hR, hc⟩ := Finset.exists_subset_card_eq (s := Aᶜ) (n := m)
    (by rw [card_compl]; omega)
  exact ⟨R, hc, fun x hx hxR => (mem_compl.mp (hR hxR)) hx⟩

theorem nsmul_zero_of_dvd {a b : ℕ} (h : a ∣ b) {q : Q} (hq : a • q = 0) : b • q = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.mul_comm, mul_nsmul', hq, smul_zero]

section Homomorphisms

variable {G : Type*} [Group G] [Fintype G]

/-- A homomorphism to `ZMod 2` sums to zero over a group of order divisible by four. -/
theorem sum_zmod_two (χ : G → ZMod 2) (hχ : ∀ x y, χ (x * y) = χ x + χ y)
    (h4 : 4 ∣ Fintype.card G) : ∑ x, χ x = 0 := by
  classical
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_cases h : ∀ x, χ x = 0
  · simp [h]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    have ha1 : χ a = 1 := (two _).resolve_left ha
    have e : (univ.filter fun x => χ x = 0).card = (univ.filter fun x => χ x = 1).card := by
      refine card_bij (fun x _ => a * x) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [hχ, ha1, hx, add_zero]
      · intro x _ y _ hxy
        exact mul_left_cancel hxy
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        refine ⟨a⁻¹ * y, ?_, by group⟩
        simp only [mem_filter, mem_univ, true_and]
        have h2 := hχ a (a⁻¹ * y)
        rw [mul_inv_cancel_left, hy, ha1] at h2
        exact (left_eq_add.mp h2)
    have tot : (univ.filter fun x => χ x = 0).card + (univ.filter fun x => χ x = 1).card
        = Fintype.card G := by
      rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (fun x => χ x = 0)]
      congr 2
      ext x
      simp only [mem_filter, mem_univ, true_and]
      rcases two (χ x) with h0 | h0 <;> simp [h0]
    have hs : ∑ x, χ x = ((univ.filter fun x => χ x = 1).card : ZMod 2) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun x _ => ?_
      rcases two (χ x) with h0 | h0 <;> simp [h0]
    rw [hs, ZMod.natCast_eq_zero_iff]
    omega

/-- The same for a homomorphism into an abelian group killed by two. -/
theorem sum_two_torsion (φ : G → Q) (hφ : ∀ x y, φ (x * y) = φ x + φ y)
    (h2 : ∀ x, 2 • φ x = 0) (h4 : 4 ∣ Fintype.card G) : ∑ x, φ x = 0 := by
  let A : AddSubgroup Q := (nsmulAddMonoidHom (α := Q) 2).ker
  have hA : ∀ a : A, 2 • a = 0 := fun a => Subtype.ext a.2
  let _ : Module (ZMod 2) A := AddCommGroup.zmodModule hA
  let φ' : G → A := fun x => ⟨φ x, h2 x⟩
  have key : ∑ x, φ' x = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
    intro ψ
    rw [map_sum]
    refine sum_zmod_two (fun x => ψ (φ' x)) (fun x y => ?_) h4
    rw [← map_add]
    congr 1
    exact Subtype.ext (hφ x y)
  have := congrArg (A.subtype) key
  rw [map_sum, map_zero] at this
  exact this

end Homomorphisms

section Main

variable {G : Type*} [Group G]

/-- What the class of a tag satisfies when every signed block vanishes. -/
structure Vanishing (k : ℕ) (E : V → V → G → Q) : Prop where
  symm : ∀ i j x, i ≠ j → E i j x = E j i x⁻¹
  block : ∀ S : Finset V, S.card = k → ∀ g : V → G,
    pairSum S (fun i j => E i j (g i * (g j)⁻¹)) = 0

variable {k : ℕ} {E : V → V → G → Q}

omit [Fintype V] in
/-- One block with arbitrary potentials at two points and trivial ones elsewhere. -/
theorem Vanishing.two (h : Vanishing k E) (hk : 3 ≤ k) {R : Finset V} (hR : R.card = k - 2)
    {i j : V} (hi : i ∉ R) (hj : j ∉ R) (hij : i ≠ j) (x y : G) :
    pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l y + (E i j (x * y⁻¹) + ∑ l ∈ R, E i l x)
      = 0 := by
  have hi' : i ∉ insert j R := by simp [hij, hi]
  let g : V → G := fun l => if l = i then x else if l = j then y else 1
  have gi : g i = x := by simp [g]
  have gj : g j = y := by simp [g, hij.symm]
  have gR : ∀ l ∈ R, g l = 1 := by
    intro l hl
    have h1 : l ≠ i := fun e => hi (e ▸ hl)
    have h2 : l ≠ j := fun e => hj (e ▸ hl)
    simp [g, h1, h2]
  have hs : ∀ a b, a ≠ b → E a b (g a * (g b)⁻¹) = E b a (g b * (g a)⁻¹) := by
    intro a b hab
    rw [h.symm a b _ hab, mul_inv_rev, inv_inv]
  have hb := h.block (insert i (insert j R))
    (by rw [card_insert_of_notMem hi', card_insert_of_notMem hj, hR]; omega) g
  rw [pairSum_insert hs hi', pairSum_insert hs hj, sum_insert hj, gi, gj] at hb
  have e1 : pairSum R (fun a b => E a b (g a * (g b)⁻¹)) = pairSum R (fun a b => E a b 1) :=
    pairSum_congr fun a ha b hb' _ => by rw [gR a ha, gR b hb', inv_one, mul_one]
  have e2 : ∑ l ∈ R, E j l (y * (g l)⁻¹) = ∑ l ∈ R, E j l y :=
    sum_congr rfl fun l hl => by rw [gR l hl, inv_one, mul_one]
  have e3 : ∑ l ∈ R, E i l (x * (g l)⁻¹) = ∑ l ∈ R, E i l x :=
    sum_congr rfl fun l hl => by rw [gR l hl, inv_one, mul_one]
  rw [e1, e2, e3] at hb
  exact hb

/-- The part of the class that depends on the quotient. -/
def dev (E : V → V → G → Q) (i j : V) (x : G) : Q := E i j x - E i j 1

omit [Fintype V] [LinearOrder V] in
theorem dev_one (i j : V) : dev E i j 1 = 0 := sub_self _

theorem Vanishing.dev_mul (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {i j : V} (hij : i ≠ j) (x y : G) : dev E i j (x * y) = dev E i j x + dev E i j y := by
  obtain ⟨R, hR, ha⟩ := exists_avoid ({i, j} : Finset V) (k - 2)
    (by have := card_le_two (a := i) (b := j); omega)
  have hi : i ∉ R := ha i (by simp)
  have hj : j ∉ R := ha j (by simp)
  have a1 := h.two hk hR hi hj hij x y⁻¹
  have a2 := h.two hk hR hi hj hij x 1
  have a3 := h.two hk hR hi hj hij 1 y⁻¹
  have a4 := h.two hk hR hi hj hij 1 1
  simp only [inv_inv, inv_one, mul_one, one_mul] at a1 a2 a3 a4
  unfold dev
  rw [← sub_eq_zero]
  have e : (pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l y⁻¹ + (E i j (x * y) + ∑ l ∈ R, E i l x))
      - (pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l 1 + (E i j x + ∑ l ∈ R, E i l x))
      - (pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l y⁻¹ + (E i j y + ∑ l ∈ R, E i l 1))
      + (pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l 1 + (E i j 1 + ∑ l ∈ R, E i l 1)) = 0 := by
    rw [a1, a2, a3, a4]; simp
  rw [← e]
  abel

omit [Fintype V] in
theorem Vanishing.dev_sum (h : Vanishing k E) (hk : 3 ≤ k) {R : Finset V} (hR : R.card = k - 2)
    {i j : V} (hi : i ∉ R) (hj : j ∉ R) (hij : i ≠ j) (x : G) :
    dev E i j x + ∑ l ∈ R, dev E i l x = 0 := by
  have a1 := h.two hk hR hi hj hij x 1
  have a2 := h.two hk hR hi hj hij 1 1
  simp only [inv_one, mul_one] at a1 a2
  unfold dev
  rw [sum_sub_distrib]
  have e : (pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l 1 + (E i j x + ∑ l ∈ R, E i l x))
      - (pairSum R (fun a b => E a b 1) + ∑ l ∈ R, E j l 1 + (E i j 1 + ∑ l ∈ R, E i l 1)) = 0 := by
    rw [a1, a2, sub_zero]
  rw [← e]
  abel

theorem Vanishing.dev_right (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {i a b : V} (hia : i ≠ a) (hib : i ≠ b) (x : G) : dev E i a x = dev E i b x := by
  obtain ⟨R, hR, hA⟩ := exists_avoid ({i, a, b} : Finset V) (k - 2)
    (by have := card_le_three (a := i) (b := a) (c := b); omega)
  have a1 := h.dev_sum hk hR (hA i (by simp)) (hA a (by simp)) hia x
  have a2 := h.dev_sum hk hR (hA i (by simp)) (hA b (by simp)) hib x
  exact add_right_cancel (a1.trans a2.symm)

theorem Vanishing.dev_swap (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {i j : V} (hij : i ≠ j) (x : G) : dev E j i x = -dev E i j x := by
  have h1 : dev E j i x = dev E i j x⁻¹ := by
    unfold dev
    rw [h.symm j i x hij.symm, h.symm j i 1 hij.symm, inv_one]
  have h2 := h.dev_mul hk hv hij x x⁻¹
  rw [mul_inv_cancel, dev_one] at h2
  rw [h1]
  exact (neg_eq_of_add_eq_zero_right h2.symm).symm

/-- The quotient-dependent parts agree up to sign, and the sign does not matter. -/
theorem Vanishing.dev_two (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {i j : V} (hij : i ≠ j) (x : G) : dev E i j x = -dev E i j x := by
  obtain ⟨R, hR, hA⟩ := exists_avoid ({i, j} : Finset V) 1
    (by have := card_le_two (a := i) (b := j); omega)
  obtain ⟨l, rfl⟩ := card_eq_one.mp hR
  have hil : i ≠ l := fun e => hA i (by simp) (by simp [e])
  have hjl : j ≠ l := fun e => hA j (by simp) (by simp [e])
  calc dev E i j x = dev E i l x := h.dev_right hk hv hij hil x
    _ = -dev E l i x := h.dev_swap hk hv hil.symm x
    _ = -dev E l j x := by rw [h.dev_right hk hv hil.symm hjl.symm x]
    _ = dev E j l x := (h.dev_swap hk hv hjl.symm x).symm
    _ = dev E j i x := h.dev_right hk hv hjl hij.symm x
    _ = -dev E i j x := h.dev_swap hk hv hij x

theorem Vanishing.dev_const (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {i j a b : V} (hij : i ≠ j) (hab : a ≠ b) (x : G) : dev E i j x = dev E a b x := by
  have sw : ∀ {p q : V}, p ≠ q → dev E p q x = dev E q p x := fun {p q} hpq => by
    rw [h.dev_swap hk hv hpq x]
    exact h.dev_two hk hv hpq x
  by_cases hib : i = b
  · subst hib
    rw [h.dev_right hk hv hij hab.symm x, sw hab]
  · rw [h.dev_right hk hv hij hib x, sw hib, h.dev_right hk hv (Ne.symm hib) hab.symm x, sw hab]

theorem Vanishing.dev_kill (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {p q : V} (hpq : p ≠ q) (x : G) : (k - 1) • dev E p q x = 0 := by
  obtain ⟨R, hR, hA⟩ := exists_avoid ({p, q} : Finset V) (k - 2)
    (by have := card_le_two (a := p) (b := q); omega)
  have a1 := h.dev_sum hk hR (hA p (by simp)) (hA q (by simp)) hpq x
  rw [sum_congr rfl fun l hl => h.dev_const hk hv
    (fun e : p = l => hA p (by simp) (e ▸ hl)) hpq x, sum_const, hR, ← succ_nsmul'] at a1
  rwa [show k - 2 + 1 = k - 1 by omega] at a1

/-- Four-term relation for the identity quotients. -/
theorem Vanishing.four (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 2 ≤ Fintype.card V)
    {i j a b : V} (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) : E i a 1 - E j a 1 = E i b 1 - E j b 1 := by
  obtain ⟨R, hR, hA⟩ := exists_avoid ({i, j, a, b} : Finset V) (k - 2)
    (by have := card_le_four (a := i) (b := j) (c := a) (d := b); omega)
  have hi := hA i (by simp)
  have hj := hA j (by simp)
  have ha := hA a (by simp)
  have hb := hA b (by simp)
  have a1 := h.two hk hR hi ha hia 1 1
  have a2 := h.two hk hR hj ha hja 1 1
  have a3 := h.two hk hR hi hb hib 1 1
  have a4 := h.two hk hR hj hb hjb 1 1
  simp only [inv_one, mul_one] at a1 a2 a3 a4
  rw [← sub_eq_zero]
  have e := congrArg₂ (· - ·) (congrArg₂ (· - ·) a1 a2) (congrArg₂ (· - ·) a3 a4)
  simp only [sub_self] at e
  rw [← e]
  abel

/-- Structure of the identity quotients for at least `k + 2` points. -/
theorem Vanishing.unsigned (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 2 ≤ Fintype.card V) :
    ∃ (B : Q) (u : V → Q), (∀ i j, i ≠ j → E i j 1 = B + u i + u j) ∧
      (∀ i, (k - 1) • u i = 0) ∧ k.choose 2 • B = 0 := by
  have hs : ∀ i j : V, i ≠ j → E i j 1 = E j i 1 := fun i j hij => by
    simpa using h.symm i j 1 hij
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨o⟩ := hne
  have third : ∀ i : V, ∃ a : V, a ≠ i ∧ a ≠ o := fun i => by
    obtain ⟨R, hR, hA⟩ := exists_avoid ({i, o} : Finset V) 1
      (by have := card_le_two (a := i) (b := o); omega)
    obtain ⟨l, rfl⟩ := card_eq_one.mp hR
    exact ⟨l, fun e => hA i (by simp) (by simp [e]), fun e => hA o (by simp) (by simp [e])⟩
  choose s hs1 hs2 using third
  let u : V → Q := fun i => if i = o then 0 else E i (s i) 1 - E o (s i) 1
  have uo : u o = 0 := by simp [u]
  have hu : ∀ i b, i ≠ o → b ≠ i → b ≠ o → E i b 1 - E o b 1 = u i := by
    intro i b hio hbi hbo
    have : u i = E i (s i) 1 - E o (s i) 1 := by simp [u, hio]
    rw [this]
    by_cases hb : b = s i
    · rw [hb]
    · exact h.four hk hv hbi.symm (hs1 i).symm hbo.symm (hs2 i).symm
  let p := s o
  have hpo : p ≠ o := hs1 o
  let B : Q := E o p 1 - u p
  have hB : ∀ j, j ≠ o → E o j 1 = B + u j := by
    intro j hjo
    by_cases hjp : j = p
    · subst hjp; simp [B]
    · have e1 := hu j p hjo (Ne.symm hjp) hpo
      have e2 := hu p j hpo hjp hjo
      rw [hs p j (Ne.symm hjp)] at e2
      simp only [B]
      rw [← e1, ← e2]
      abel
  have form : ∀ i j, i ≠ j → E i j 1 = B + u i + u j := by
    intro i j hij
    by_cases hio : i = o
    · subst hio; rw [hB j hij.symm, uo, add_zero]
    · by_cases hjo : j = o
      · subst hjo; rw [hs i j hij, hB i hij, uo, add_zero]
      · have e1 := hu i j hio hij.symm hjo
        rw [sub_eq_iff_eq_add] at e1
        rw [e1, hB j hjo]
        abel
  have hku : ∀ i, (k - 1) • u i = 0 := by
    intro i
    by_cases hio : i = o
    · rw [hio, uo, smul_zero]
    · obtain ⟨R, hR, hA⟩ := exists_avoid ({i, o, s i} : Finset V) (k - 2)
        (by have := card_le_three (a := i) (b := o) (c := s i); omega)
      have a1 := h.two hk hR (hA i (by simp)) (hA (s i) (by simp)) (hs1 i).symm 1 1
      have a2 := h.two hk hR (hA o (by simp)) (hA (s i) (by simp)) (hs2 i).symm 1 1
      simp only [inv_one, mul_one] at a1 a2
      have e := a1.trans a2.symm
      have e' : E i (s i) 1 + ∑ l ∈ R, E i l 1 = E o (s i) 1 + ∑ l ∈ R, E o l 1 :=
        add_left_cancel e
      have hd : (E i (s i) 1 - E o (s i) 1) + ∑ l ∈ R, (E i l 1 - E o l 1) = 0 := by
        rw [sum_sub_distrib, ← sub_eq_zero.mpr e']
        abel
      rw [hu i (s i) hio (hs1 i) (hs2 i), sum_congr rfl fun l hl => hu i l hio
        (fun e => hA i (by simp) (e ▸ hl)) (fun e => hA o (by simp) (e ▸ hl)), sum_const, hR,
        ← succ_nsmul'] at hd
      rwa [show k - 2 + 1 = k - 1 by omega] at hd
  refine ⟨B, u, form, hku, ?_⟩
  obtain ⟨S, hS, -⟩ := exists_avoid (∅ : Finset V) k (by simp; omega)
  have hb := h.block S hS (fun _ => 1)
  simp only [inv_one, mul_one] at hb
  rw [pairSum_congr (fun i _ j _ hij => form i j hij.ne), pairSum_form, hS, smul_sum,
    sum_eq_zero (fun i _ => hku i), add_zero] at hb
  exact hb

/-- The identity quotients contribute nothing to an admissible target. -/
theorem Vanishing.unsigned_total (h : Vanishing k E) (hk : 3 ≤ k) (hv : k + 1 ≤ Fintype.card V)
    {m : ℕ} (h1 : k - 1 ∣ m * (Fintype.card V - 1))
    (h2 : k.choose 2 ∣ m * (Fintype.card V).choose 2) :
    m • pairSum univ (fun i j => E i j 1) = 0 := by
  have hs : ∀ i j : V, i ≠ j → E i j 1 = E j i 1 := fun i j hij => by
    simpa using h.symm i j 1 hij
  rcases Nat.eq_or_lt_of_le hv with hv1 | hv2
  · -- exactly `k + 1` points
    set T := pairSum univ (fun i j : V => E i j 1) with hT
    have deg : ∀ i : V, ∑ j ∈ univ.erase i, E i j 1 = T := by
      intro i
      have hb := h.block (univ.erase i)
        (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega) (fun _ => 1)
      simp only [inv_one, mul_one] at hb
      have hi := pairSum_insert (F := fun i j => E i j 1) hs (notMem_erase i univ)
      rw [insert_erase (mem_univ i), hb, zero_add] at hi
      exact hi.symm
    have hand : ∀ S : Finset V, ∑ i ∈ S, ∑ j ∈ S.erase i, E i j 1
        = 2 • pairSum S (fun i j => E i j 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [pairSum]
      | insert a S ha ih =>
        rw [sum_insert ha, erase_insert ha, pairSum_insert hs ha, smul_add, ← ih]
        have : ∀ i ∈ S, ∑ j ∈ (insert a S).erase i, E i j 1
            = E a i 1 + ∑ j ∈ S.erase i, E i j 1 := by
          intro i hi
          have hai : a ≠ i := fun e => ha (e ▸ hi)
          rw [erase_insert_of_ne hai, sum_insert (fun e => ha (mem_of_mem_erase e)), hs i a hai.symm]
        rw [sum_congr rfl this, sum_add_distrib, two_nsmul]
        abel
    have hsum := hand univ
    rw [sum_congr rfl (fun i _ => deg i), sum_const, card_univ, ← hT] at hsum
    have hT0 : (k - 1) • T = 0 := by
      have e : Fintype.card V = (k - 1) + 2 := by omega
      rw [e, add_smul] at hsum
      exact add_eq_right.mp hsum
    have hdvd : k - 1 ∣ m := by
      have e : Fintype.card V - 1 = (k - 1) + 1 := by omega
      rw [e, Nat.mul_add, Nat.mul_one] at h1
      exact (Nat.dvd_add_right (Dvd.intro_left m rfl)).mp h1
    exact nsmul_zero_of_dvd hdvd hT0
  · obtain ⟨B, u, form, hku, hB⟩ := h.unsigned hk hv2
    rw [pairSum_congr (fun i _ j _ hij => form i j hij.ne), pairSum_form, card_univ, smul_add,
      ← mul_nsmul', ← mul_nsmul', nsmul_zero_of_dvd h2 hB, zero_add, smul_sum]
    exact sum_eq_zero fun i _ => nsmul_zero_of_dvd h1 (hku i)

theorem even_choose_two {v : ℕ} (h : v % 4 = 0 ∨ v % 4 = 1) : Even (v.choose 2) := by
  have h4 : 4 ∣ v * (v - 1) := by
    rcases h with h | h
    · exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _
    · exact Dvd.dvd.mul_left (by omega) _
  obtain ⟨w, hw⟩ := h4
  rw [Nat.choose_two_right, hw]
  exact ⟨w, by omega⟩

/-- **Core of the integral theorem.** An admissible constant target vanishes. -/
theorem Vanishing.total [Fintype G] (h : Vanishing k E) (hk : 3 ≤ k)
    (hv : k + 1 ≤ Fintype.card V) {t : ℕ}
    (h1 : k - 1 ∣ Fintype.card G * t * (Fintype.card V - 1))
    (h2 : k.choose 2 ∣ Fintype.card G * t * (Fintype.card V).choose 2)
    (h3 : Odd k → Fintype.card G % 4 = 2 → Odd t →
      Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1) :
    t • pairSum univ (fun i j => ∑ x, E i j x) = 0 := by
  obtain ⟨p, q, hpq⟩ : ∃ p q : V, p ≠ q :=
    Fintype.one_lt_card_iff.mp (by omega)
  let φ : G → Q := dev E p q
  have hφ : ∀ x y, φ (x * y) = φ x + φ y := fun x y => h.dev_mul hk hv hpq x y
  have h2φ : ∀ x, 2 • φ x = 0 := fun x => by
    rw [two_nsmul]
    exact add_eq_zero_iff_eq_neg.mpr (h.dev_two hk hv hpq x)
  have hkφ : ∀ x, (k - 1) • φ x = 0 := h.dev_kill hk hv hpq
  have split : pairSum univ (fun i j : V => ∑ x, E i j x)
      = Fintype.card G • pairSum univ (fun i j : V => E i j 1)
        + (Fintype.card V).choose 2 • ∑ x, φ x := by
    have e : pairSum univ (fun i j : V => ∑ x, E i j x)
        = pairSum univ (fun i j : V => Fintype.card G • E i j 1 + ((∑ x, φ x) + 0 + 0)) := by
      refine pairSum_congr fun i _ j _ hij => ?_
      have : ∀ x, E i j x = E i j 1 + φ x := fun x => by
        have := h.dev_const hk hv hij.ne hpq x
        simp only [φ]
        rw [← this]
        unfold dev
        abel
      rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_const, card_univ, add_zero, add_zero]
    rw [e, pairSum_add, pairSum_nsmul, pairSum_form (∑ x, φ x) (fun _ => 0) univ, card_univ]
    simp
  have hΦ : (t * (Fintype.card V).choose 2) • ∑ x, φ x = 0 := by
    have h2Φ : 2 • ∑ x, φ x = 0 := by
      rw [smul_sum]; exact sum_eq_zero fun x _ => h2φ x
    by_cases hko : Odd k
    · by_cases hto : Odd t
      · by_cases hn2 : Fintype.card G % 4 = 2
        · exact nsmul_zero_of_dvd (Dvd.dvd.mul_left (even_choose_two (h3 hko hn2 hto)).two_dvd t) h2Φ
        · by_cases hn0 : Fintype.card G % 4 = 0
          · rw [sum_two_torsion φ hφ h2φ (Nat.dvd_of_mod_eq_zero hn0), smul_zero]
          · have hφ1 : φ 1 = 0 := dev_one p q
            have pow : ∀ (x : G) (m : ℕ), φ (x ^ m) = m • φ x := by
              intro x m
              induction m with
              | zero => simp [hφ1]
              | succ m ih => rw [pow_succ, hφ, ih, succ_nsmul]
            have z : ∀ x, φ x = 0 := fun x => by
              have hn := pow x (Fintype.card G)
              rw [pow_card_eq_one, hφ1] at hn
              obtain ⟨w, hw⟩ : ∃ w, Fintype.card G = w * 2 + 1 := ⟨Fintype.card G / 2, by omega⟩
              rw [hw, add_smul, mul_nsmul', h2φ, smul_zero, zero_add, one_smul] at hn
              exact hn.symm
            simp [z]
      · exact nsmul_zero_of_dvd
          (Dvd.dvd.mul_right (Nat.not_odd_iff_even.mp hto).two_dvd _) h2Φ
    · have z : ∀ x, φ x = 0 := fun x => by
        obtain ⟨w, hw⟩ := Nat.not_odd_iff_even.mp hko
        have hx := hkφ x
        rw [show k - 1 = (w - 1) * 2 + 1 by omega, add_smul, mul_nsmul', h2φ, smul_zero, zero_add,
          one_smul] at hx
        exact hx
      simp [z]
  rw [split, smul_add, ← mul_nsmul', ← mul_nsmul', hΦ, add_zero, Nat.mul_comm t]
  exact h.unsigned_total hk hv h1 h2

end Main

end Core
end GBRD
