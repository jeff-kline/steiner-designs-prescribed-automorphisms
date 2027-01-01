-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-!
# Two counting tools for Section 5

`card_tests_le` replaces the probability estimates: tests on different coordinates of a finite
product, each passed by at most a fraction `a / b` of the values of its own coordinate.
`exists_independent` is the choice of an independent class among the bad blocks.
-/

@[expose] public section

namespace Steiner

open Finset

section Product

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [Fintype R]

/-- Averaging over one coordinate. -/
theorem sum_update (t : ι) (f : (ι → R) → ℕ) :
    ∑ ω : ι → R, ∑ r : R, f (Function.update ω t r) = Fintype.card R * ∑ ω, f ω := by
  rw [← Finset.sum_product', Finset.mul_sum]
  classical
  have h : ∀ ω : ι → R, Fintype.card R * f ω = ∑ _r : R, f ω := fun ω => by simp
  simp_rw [h]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (Function.update p.1 t p.2, p.1 t))
    (fun p => (Function.update p.1 t p.2, p.1 t)) ?_ ?_ ?_ ?_ ?_ <;> intro p _ <;> simp

/-- If test `t` looks only at coordinate `t` and at coordinates outside `I`, and passes for at most
a fraction `a / b` of the values of coordinate `t`, then all tests in `I` pass for at most a
fraction `(a / b) ^ |I|` of the points. -/
theorem card_tests_le (I : Finset ι) (Q : ι → (ι → R) → Prop) (a b : ℕ)
    (local_ : ∀ t ∈ I, ∀ s ∈ I, s ≠ t → ∀ ω r, Q t (Function.update ω s r) ↔ Q t ω)
    (bound : ∀ t ∈ I, ∀ ω, Nat.card {r : R // Q t (Function.update ω t r)} * b
      ≤ a * Fintype.card R) :
    Nat.card {ω : ι → R // ∀ t ∈ I, Q t ω} * b ^ I.card ≤ a ^ I.card * Fintype.card (ι → R) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at *
  induction I using Finset.induction_on with
  | empty => simp
  | insert t I ht ih =>
    have ih' := ih (fun u hu s hs => local_ u (mem_insert_of_mem hu) s (mem_insert_of_mem hs))
      (fun u hu => bound u (mem_insert_of_mem hu))
    rcases Nat.eq_zero_or_pos (Fintype.card R) with h0 | hpos
    · have : IsEmpty R := Fintype.card_eq_zero_iff.mp h0
      have : IsEmpty (ι → R) := ⟨fun ω => isEmptyElim (ω t)⟩
      simp
    have key : (univ.filter fun ω : ι → R => ∀ s ∈ insert t I, Q s ω).card * b
        ≤ a * (univ.filter fun ω : ι → R => ∀ s ∈ I, Q s ω).card := by
      refine Nat.le_of_mul_le_mul_left ?_ hpos
      rw [← mul_assoc, card_filter, ← sum_update t, sum_mul, mul_left_comm, card_filter, mul_sum,
        mul_sum]
      refine sum_le_sum fun ω _ => ?_
      by_cases hω : ∀ s ∈ I, Q s ω
      · have e : ∀ r : R, (∀ s ∈ insert t I, Q s (Function.update ω t r)) ↔
            Q t (Function.update ω t r) := fun r => by
          refine ⟨fun h => h t (mem_insert_self t I), fun h s hs => ?_⟩
          rcases mem_insert.mp hs with rfl | hs
          · exact h
          · exact (local_ s (mem_insert_of_mem hs) t (mem_insert_self t I)
              (fun h' => ht (h' ▸ hs)) ω r).mpr (hω s hs)
        simp_rw [e]
        rw [← card_filter, ite_eq_left hω, mul_one]
        exact bound t (mem_insert_self t I) ω
      · have e : ∀ r : R, ¬ ∀ s ∈ insert t I, Q s (Function.update ω t r) := fun r h =>
          hω fun s hs => (local_ s (mem_insert_of_mem hs) t (mem_insert_self t I)
            (fun h' => ht (h' ▸ hs)) ω r).mp (h s (mem_insert_of_mem hs))
        have z : ∀ r : R, (if ∀ s ∈ insert t I, Q s (Function.update ω t r) then 1 else 0) = 0 :=
          fun r => ite_eq_right (e r)
        rw [sum_congr rfl fun r _ => z r, sum_const_zero, zero_mul]
        exact Nat.zero_le _
    rw [card_insert_of_notMem ht, pow_succ, pow_succ]
    calc _ = (univ.filter fun ω : ι → R => ∀ s ∈ insert t I, Q s ω).card * b * b ^ I.card := by ring
      _ ≤ a * (univ.filter fun ω : ι → R => ∀ s ∈ I, Q s ω).card * b ^ I.card :=
        Nat.mul_le_mul_right _ key
      _ = a * ((univ.filter fun ω : ι → R => ∀ s ∈ I, Q s ω).card * b ^ I.card) := by ring
      _ ≤ a * (a ^ I.card * Fintype.card (ι → R)) := Nat.mul_le_mul_left _ ih'
      _ = _ := by ring

end Product

/-- The underlying graph of a function is three-colourable, so some third of any finite set sends
no arrow inside itself. A fixed point of `f` stands for a vertex without an arrow. -/
theorem exists_independent {α : Type*} [DecidableEq α] (f : α → α) (S : Finset α) :
    ∃ J ⊆ S, S.card ≤ 3 * J.card ∧ ∀ x ∈ J, f x ∈ J → f x = x := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, Subset.rfl, by simpa using hn.symm.le, by simp⟩
    -- a vertex with at most one arrow coming in
    obtain ⟨x, hx, hin⟩ : ∃ x ∈ S, (S.filter fun y => f y = x).card ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ x ∈ S, (S.filter fun y => f y = x).card ≤ S.card := by
        rw [← card_biUnion]
        · exact card_le_card fun y hy => by
            obtain ⟨_, _, h⟩ := mem_biUnion.mp hy
            exact (mem_filter.mp h).1
        · intro u _ v _ huv
          refine disjoint_left.mpr fun y h1 h2 => huv ?_
          rw [← (mem_filter.mp h1).2, (mem_filter.mp h2).2]
      have h2 : ∑ _x ∈ S, 2 ≤ ∑ x ∈ S, (S.filter fun y => f y = x).card :=
        sum_le_sum fun x hx => hcon x hx
      rw [sum_const, smul_eq_mul] at h2
      have := hS.card_pos
      omega
    set N := S.filter fun y => f y = x with hN
    set S' := S \ (insert x (insert (f x) N)) with hS'
    have hlt : S'.card < n := by
      rw [← hn]
      exact card_lt_card ⟨sdiff_subset, fun h => by simpa [hS'] using h hx⟩
    obtain ⟨J, hJS, hJ, hJf⟩ := ih S'.card hlt S' rfl
    have hxJ : x ∉ J := fun h => by simpa [hS'] using hJS h
    refine ⟨insert x J, ?_, ?_, ?_⟩
    · exact insert_subset hx (hJS.trans sdiff_subset)
    · have h3 : (insert x (insert (f x) N)).card ≤ 3 := by
        have h1 := card_insert_le x (insert (f x) N)
        have h2 := card_insert_le (f x) N
        omega
      have h4 : S.card ≤ S'.card + (insert x (insert (f x) N)).card := by
        have := le_card_sdiff (insert x (insert (f x) N)) S
        rw [← hS'] at this; omega
      rw [card_insert_of_notMem hxJ]; omega
    · intro y hy hfy
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_insert.mp hfy with h | h
        · exact h
        · exact absurd (hJS h) (by simp [hS'])
      · rcases mem_insert.mp hfy with h | h
        · have h1 := mem_sdiff.mp (hJS hy)
          exact absurd (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨h1.1, h⟩))) h1.2
        · exact hJf y hy h

end Steiner

end
