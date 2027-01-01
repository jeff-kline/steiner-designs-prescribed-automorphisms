-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Offsets
public import Steiner.Extend

/-! # A simultaneous placement of path cliques -/

@[expose] public section
open scoped Classical Fin.CommRing
open Finset
namespace Steiner.Offsets
variable {n k : ℕ} {P : Type} [Fintype P]

def bound (k : ℕ) (P : Type) [Fintype P] := 2 + Fintype.card (P × Fin (k-2))

noncomputable def code (d : P) (t : Fin (k-2)) : ℕ :=
  2 + ((Fintype.equivFin (P × Fin (k-2))) (d,t)).val

theorem code_inj {d e : P} {s t : Fin (k-2)} (h : code d s = code e t) :
    d = e ∧ s = t := by
  have eq := (Fintype.equivFin (P × Fin (k-2))).injective
    (Fin.ext (Nat.add_left_cancel h))
  exact Prod.mk.inj eq

noncomputable def slots (k : ℕ) (d : P) : Finset ℕ :=
  insert 0 (insert 1 (univ.image (code (k := k) d)))

@[simp] theorem zero_slot (d : P) : 0 ∈ slots k d := by simp [slots]
@[simp] theorem one_slot (d : P) : 1 ∈ slots k d := by simp [slots]

theorem slot_bound (d : P) {u : ℕ} (hu : u ∈ slots k d) : u < bound k P := by
  simp only [slots, mem_insert, mem_image, mem_univ, true_and] at hu
  rcases hu with rfl|rfl|⟨t,rfl⟩
  · unfold bound; omega
  · unfold bound; omega
  · exact Nat.add_lt_add_left (Fin.isLt _) 2

theorem common_slot {d e : P} (hne : d ≠ e) {u : ℕ}
    (hd : u ∈ slots k d) (he : u ∈ slots k e) : u = 0 ∨ u = 1 := by
  simp only [slots, mem_insert, mem_image, mem_univ, true_and] at hd he
  rcases hd with h|h|⟨t,rfl⟩
  · exact .inl h
  · exact .inr h
  rcases he with h|h|⟨s,h⟩
  · exact .inl h
  · exact .inr h
  exact (hne (code_inj h.symm).1).elim

theorem slots_card (hk : 3 ≤ k) (d : P) : (slots k d).card = k := by
  have inj : Function.Injective (code (k := k) d) := fun _ _ h => (code_inj h).2
  have big (t : Fin (k-2)) : 2 ≤ code d t := by unfold code; omega
  unfold slots
  rw [card_insert_of_notMem, card_insert_of_notMem, card_image_of_injective _ inj,
    card_univ, Fintype.card_fin]
  · omega
  · simp only [mem_image, mem_univ, true_and]
    rintro ⟨t,h⟩
    have := big t
    omega
  · simp only [mem_insert, mem_image, mem_univ, true_and]
    rintro (h|⟨t,h⟩)
    · contradiction
    · have := big t
      omega

variable [NeZero n]

def Large (k n : ℕ) (P : Type) [Fintype P] :=
  ∀ u < bound k P, 2 * off u < n

omit [NeZero n] in
theorem large_of_le (h : 2 * 2^(bound k P) < n) : Large k n P := by
  intro u hu
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hu.le
  unfold off
  omega

theorem index_inj (hl : Large k n P) (i : Fin n) {u v : ℕ}
    (hu : u < bound k P) (hv : v < bound k P) (e : atIndex i u = atIndex i v) : u = v := by
  by_contra h
  exact h (recover (hl u hu) (hl v hv) (hl v hv) (hl u hu) h e e.symm).2.1

noncomputable def support (k : ℕ) (i : Fin n) (d : P) :=
  (slots k d).image (atIndex i)

theorem size (hk : 3 ≤ k) (hl : Large k n P) (i : Fin n) (d : P) :
    (support k i d).card = k :=
  (card_image_of_injOn (fun _ hu _ hv h => index_inj hl i
    (slot_bound d hu) (slot_bound d hv) h)).trans (slots_card hk d)

@[simp] theorem first (i : Fin n) (d : P) : i ∈ support k i d :=
  mem_image.mpr ⟨0,zero_slot _,by simp [atIndex,off]⟩

@[simp] theorem second (i : Fin n) (d : P) : i+1 ∈ support k i d :=
  mem_image.mpr ⟨1,one_slot _,by simp [atIndex,off]⟩

theorem diff (hl : Large k n P) (i : Fin n) : i ≠ i+1 := by
  have h : 1 < bound k P := by unfold bound; omega
  intro e
  have bad : atIndex i 0 = atIndex i 1 := by simpa [atIndex,off] using e
  exact Nat.zero_ne_one (index_inj hl i (by omega) h bad)

theorem support_distinct (hk : 3 ≤ k) (hl : Large k n P)
    (i : Fin n) {d e : P} (h : support k i d = support k i e) : d = e := by
  by_contra he
  have hs : support k i d ⊆ {i,i+1} := by
    intro x hx
    obtain ⟨r,hr,er⟩ := mem_image.mp hx
    rw [h] at hx
    obtain ⟨s,hs,es⟩ := mem_image.mp hx
    have ers := index_inj hl i (slot_bound d hr) (slot_bound e hs) (er.trans es.symm)
    subst s
    rcases common_slot he hr hs with rfl|rfl <;> simp [← er, atIndex, off]
  have c := card_le_card hs
  rw [size hk hl, card_pair (diff hl i)] at c
  omega


theorem overlap (hl : Large k n P) {i j x y : Fin n} {d e : P}
    (hx : x ∈ support k i d) (hy : y ∈ support k i d)
    (hx' : x ∈ support k j e) (hy' : y ∈ support k j e) (hne : x ≠ y) :
    i = j ∧ (d = e ∨ (x = i ∧ y = i+1) ∨ (y = i ∧ x = i+1)) := by
  obtain ⟨a,ha,ea⟩ := mem_image.mp hx
  obtain ⟨b,hb,eb⟩ := mem_image.mp hy
  obtain ⟨c,hc,ec⟩ := mem_image.mp hx'
  obtain ⟨r,hr,er⟩ := mem_image.mp hy'
  have hab : a ≠ b := by rintro rfl; exact hne (ea.symm.trans eb)
  obtain ⟨rfl,rfl,rfl⟩ := recover (hl a (slot_bound d ha)) (hl b (slot_bound d hb))
    (hl c (slot_bound e hc)) (hl r (slot_bound e hr)) hab (ea.trans ec.symm) (eb.trans er.symm)
  refine ⟨rfl, ?_⟩
  by_cases h : d = e
  · exact .inl h
  right
  rcases common_slot h ha hc with rfl | rfl <;>
    rcases common_slot h hb hr with h' | h' <;> subst b <;>
    first | contradiction | simp [← ea, ← eb, atIndex, off]

variable [Group P]

noncomputable def label (i : Fin n) (d : P) (j : Fin n) : P := if j = i+1 then d else 1

theorem label_start (hl : Large k n P) (i : Fin n) (d : P) :
    label i d i = 1 := ite_eq_right (diff hl i)

omit [Fintype P] in
@[simp] theorem label_end (i : Fin n) (d : P) : label i d (i+1) = d := by simp [label]

noncomputable def plant (hk : 3 ≤ k) (hl : Large k n P) : Plant k n P where
  family := {c | ∃ i d, c = tags (support k i d) (label i d)}
  good := by
    rintro c ⟨i,d,rfl⟩
    exact ⟨_,_,size hk hl i d,rfl⟩
  sep := by
    rintro _ ⟨i,d,rfl⟩ _ ⟨j,e,rfl⟩ ⟨x,y,z⟩ ⟨hx,hy,hne,hz⟩ ⟨hx',hy',_,hz'⟩
    change z = (label i d x)⁻¹ * label i d y at hz
    change z = (label j e x)⁻¹ * label j e y at hz'
    obtain ⟨rfl,h⟩ := overlap (x := x) (y := y) hl hx hy hx' hy' hne
    have de : d = e := by
      rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · simpa [label_start hl] using hz.symm.trans hz'
      · simpa [label_start hl] using hz.symm.trans hz'
    rw [de]

end Steiner.Offsets
end
