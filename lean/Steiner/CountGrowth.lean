-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Union

/-! # Two factorial bounds and the exponential lower bound -/

@[expose] public section
namespace Steiner

private theorem factorial_bound {k v q : ℕ} (hv : 0 < v)
    (h : 2 * v * k ^ q ≤ (k+1)^q) :
    2 * v.factorial * k^(q*v) ≤ (k+1)^(q*v) := by
  have h2 : 2 ≤ 2 ^ v := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hv
  calc 2 * v.factorial * k^(q*v) ≤ 2^v * v^v * k^(q*v) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 (Nat.factorial_le_pow v))
    _ = (2 * v * k^q)^v := by rw [mul_pow, mul_pow, pow_mul]
    _ ≤ ((k+1)^q)^v := Nat.pow_le_pow_left h v
    _ = _ := (pow_mul _ _ _).symm

private theorem exp_count {v q B : ℕ} (hb : 0 < B) (hv : v ≤ B*q) :
    Real.exp (Real.log 2 / B * (v : ℝ)^2) ≤ ((2 ^ (q*v) : ℕ) : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv' : (v : ℝ) ≤ B*(q : ℝ) := by exact_mod_cast hv
  calc Real.exp (Real.log 2 / B * (v : ℝ)^2)
      ≤ Real.exp (((q*v : ℕ) : ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), Nat.cast_mul, sq]
        calc Real.log 2 * ((v : ℝ) * v) ≤ Real.log 2 * ((B * (q : ℝ)) * v) := by gcongr
          _ = _ := by ring
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_cast

/-- A single exponent N pays for the union bound. A second copy of N is available
from the outer blocks and remains after the cost of passing to isomorphism classes. -/
theorem count_growth (k f h L : ℕ) (hh : 2 ≤ h) (hl : 0 < L) :
    ∃ (c : ℝ) (M : ℕ), 0 < c ∧ ∀ m ≥ M, ∀ v : ℕ, v = f + m*h →
      ∃ N : ℕ, 60 * L^3 * N ≤ m^2 ∧ 2 * v.factorial * k^N ≤ (k+1)^N ∧
        ∀ b u : ℕ, m^2 ≤ b * L^2 → h^b ≤ 2 * u * v.factorial →
          Real.exp (c * (v : ℝ)^2) ≤ u := by
  let A := 60 * L^3 * (f+h)
  let B := 2 * A * (f+h)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨q₀,h₀⟩ := growth k (2*B)
  obtain ⟨q₁,h₁⟩ := growth 1 (2*B)
  refine ⟨Real.log 2 / B, A*(q₀+q₁+1),
    div_pos (Real.log_pos (by norm_num)) (by positivity), ?_⟩
  intro m hm v hv
  let q := m/A
  have hq : q₀+q₁+1 ≤ q := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hm)
  have hqa : q*A ≤ m := Nat.div_mul_le_self _ _
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hv0 : 0 < v := by rw [hv]; positivity
  have hvm : v ≤ (f+h) * m := by
    rw [hv, add_mul, mul_comm h m]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hm0) _
  have hvq : v ≤ B*q := by
    have h1 : m < A*(q+1) := Nat.lt_mul_div_succ m ha
    have h2 : A*(q+1) ≤ A*(2*q) := Nat.mul_le_mul_left _ (by omega)
    calc v ≤ (f+h)*m := hvm
      _ ≤ (f+h)*(A*(2*q)) := Nat.mul_le_mul_left _ (by omega)
      _ = B*q := by unfold B; ring
  have htwice : 2*v ≤ 2*B*q := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hvq
  have bound : 60 * L^3 * (q*v) ≤ m^2 := by
    calc 60 * L^3 * (q*v) ≤ 60 * L^3 * (q*((f+h)*m)) := by gcongr
      _ = q*A*m := by unfold A; ring
      _ ≤ m*m := Nat.mul_le_mul_right _ hqa
      _ = _ := (sq _).symm
  refine ⟨q*v,bound,factorial_bound hv0
    ((Nat.mul_le_mul_right _ htwice).trans (h₀ q (by omega)).le), ?_⟩
  intro b u hsize hcount
  have fac : 2*v.factorial ≤ 2^(q*v) := by
    have h1 := factorial_bound (k := 1) hv0
      ((Nat.mul_le_mul_right _ htwice).trans (h₁ q (by omega)).le)
    simpa using h1
  have h2 : q*v + q*v ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
    calc (q*v+q*v)*L^2 = (2 * L^2)*(q*v) := by ring
      _ ≤ (60 * L^3)*(q*v) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hl (by decide)))
      _ ≤ _ := bound.trans hsize
  have hu : 2^(q*v) ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*v.factorial by positivity)
    calc 2^(q*v)*(2*v.factorial) ≤ 2^(q*v)*2^(q*v) := Nat.mul_le_mul_left _ fac
      _ = 2^(q*v+q*v) := (pow_add _ _ _).symm
      _ ≤ 2^b := Nat.pow_le_pow_right (by decide) h2
      _ ≤ h^b := Nat.pow_le_pow_left hh _
      _ ≤ 2*u*v.factorial := hcount
      _ = _ := by ring
  exact (exp_count hb hvq).trans (by exact_mod_cast hu)

end Steiner
end
