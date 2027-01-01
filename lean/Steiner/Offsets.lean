-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-! # Distinct differences for the path construction

We use a finite initial segment of the sequence 2^i − 1. Translates of a pair
of distinct offsets determine the two offsets and the translating element.
-/

@[expose] public section
open scoped Fin.CommRing
namespace Steiner.Offsets

private theorem upper {a b : ℕ} (h : a < b) : 2^a + 2^a ≤ (2:ℕ)^b := by
  rw [← Nat.mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) h

private theorem sum_unique {a b c d : ℕ} (h : 2^a + 2^b = (2:ℕ)^c + 2^d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have bound (i j r s : ℕ) (he : 2^i + 2^j = (2:ℕ)^r + 2^s) : i ≤ r ∨ i ≤ s := by
    by_contra! hh
    have hr := upper hh.1
    have hs := upper hh.2
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have e1 := bound a b c d h
  have e2 := bound b a c d (by omega)
  have e3 := bound c d a b h.symm
  have e4 := bound d c a b (by omega)
  have inj : Function.Injective (fun x : ℕ => (2:ℕ)^x) :=
    (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective
  have : a = c ∨ a = d ∨ b = c ∨ b = d := by omega
  rcases this with h'|h'|h'|h'
  · subst c; exact .inl ⟨rfl, inj (Nat.add_left_cancel h)⟩
  · subst d; rw [add_comm _ (2^a)] at h
    exact .inr ⟨rfl, inj (Nat.add_left_cancel h)⟩
  · subst c; rw [add_comm _ (2^b)] at h
    exact .inr ⟨inj (Nat.add_left_cancel h), rfl⟩
  · subst d; exact .inl ⟨inj (Nat.add_right_cancel h), rfl⟩

def off (i : ℕ) : ℕ := 2^i - 1

theorem off_pair {a b c d : ℕ} (h : off a + off b = off c + off d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  apply sum_unique
  have p (x : ℕ) : 0 < (2:ℕ)^x := by positivity
  unfold off at h
  have := p a
  have := p b
  have := p c
  have := p d
  omega

variable {n : ℕ} [NeZero n]

def atIndex (i : Fin n) (a : ℕ) : Fin n := i + (off a : Fin n)

theorem recover {i j : Fin n} {a b c d : ℕ} (ha : 2 * off a < n) (hb : 2 * off b < n)
    (hc : 2 * off c < n) (hd : 2 * off d < n) (hne : a ≠ b)
    (e : atIndex i a = atIndex j c) (f : atIndex i b = atIndex j d) :
    i = j ∧ a = c ∧ b = d := by
  unfold atIndex at e f
  have h : ((off a + off d : ℕ) : Fin n) = ((off c + off b : ℕ) : Fin n) := by
    rw [Nat.cast_add, Nat.cast_add]
    apply add_left_cancel (a := i)
    rw [← add_assoc, e, add_assoc, add_comm (off c : Fin n), ← add_assoc, ← f]
    abel
  have hh := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : off a + off d < n),
    Nat.mod_eq_of_lt (by omega : off c + off b < n)] at hh
  obtain ⟨rfl,rfl⟩ | ⟨h',_⟩ := off_pair hh
  · exact ⟨add_right_cancel e,rfl,rfl⟩
  · contradiction

end Steiner.Offsets
end
