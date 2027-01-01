-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Scheme

/-! # Putting a layer on every coordinate line -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner.Scheme

variable {k : ℕ} {F P M : Type} [Group P] (A : Scheme k F P)

abbrev Grid := ∀ r, (A.piece r).I
abbrev X (M : Type) := A.Grid × M
abbrev V (M : Type) := F ⊕ A.X M × P
abbrev Local (r : A.R) := F ⊕ (A.piece r).I × P

noncomputable def put (r : A.R) (z : A.X M) (u : (A.piece r).I) : A.X M :=
  (Function.update z.1 r u,z.2)

@[simp] theorem read_put (r : A.R) (z : A.X M) (u : (A.piece r).I) :
    (A.put r z u).1 r = u := by simp [put]

@[simp] theorem put_read (r : A.R) (z : A.X M) :
    A.put r z (z.1 r) = z := by simp [put]

@[simp] theorem put_twice (r : A.R) (z : A.X M) (u v : (A.piece r).I) :
    A.put r (A.put r z u) v = A.put r z v := by simp [put]

theorem put_add [AddCommGroup M] (r : A.R) (z y : A.X M) (u : (A.piece r).I) :
    A.put r (y+z) (y.1 r + u) = y + A.put r z u := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases h : i = r
  · subst i; simp [put]
  · simp [put,Function.update_of_ne h]

noncomputable def line (r : A.R) (z : A.X M) : A.Local r ↪ A.V M where
  toFun
    | .inl x => .inl x
    | .inr (u,y) => .inr (A.put r z u,y)
  inj' := by
    rintro (x|⟨i,x⟩) (y|⟨j,y⟩) h <;> simp at h ⊢
    · exact h
    · exact ⟨by simpa using congrArg (fun v => v.1 r) h.1,h.2⟩

variable {A}

@[simp] theorem on_left {r : A.R} {z : A.X M} {B : Finset (A.Local r)} (x : F) :
    Sum.inl x ∈ B.map (A.line r z) ↔ Sum.inl x ∈ B := by
  constructor
  · intro hx
    obtain ⟨(u|⟨u,y⟩),hu,h⟩ := mem_map.mp hx
    · obtain rfl := Sum.inl.inj (show Sum.inl u = (Sum.inl x : A.V M) from h)
      exact hu
    · contradiction
  · exact mem_map_of_mem _

@[simp] theorem on_right {r : A.R} {z : A.X M} {B : Finset (A.Local r)} (i : A.X M) (x : P) :
    Sum.inr (i,x) ∈ B.map (A.line r z) ↔
      A.put r z (i.1 r) = i ∧ Sum.inr (i.1 r,x) ∈ B := by
  constructor
  · intro hx
    obtain ⟨(u|⟨u,y⟩),hu,h⟩ := mem_map.mp hx
    · contradiction
    · change (Sum.inr (A.put r z u,y) : A.V M) = Sum.inr (i,x) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
      simpa
  · rintro ⟨h,hi⟩
    exact mem_map.mpr ⟨_,hi, congrArg (fun v => Sum.inr (v,x)) h⟩

theorem rebase {r : A.R} {z i : A.X M} (h : A.put r z (i.1 r) = i) :
    A.line r z = A.line r i := by
  ext v
  rcases v with v|⟨u,v⟩
  · rfl
  · change (Sum.inr (A.put r z u,v) : A.V M) = .inr (A.put r i u,v)
    conv => rhs; rw [← h,A.put_twice]

theorem same_axis {r s : A.R} {i j z w : A.X M} (hne : i ≠ j)
    (hi : A.put r z (i.1 r) = i) (hj : A.put r z (j.1 r) = j)
    (hi' : A.put s w (i.1 s) = i) (hj' : A.put s w (j.1 s) = j) : r = s := by
  by_contra hrs
  apply hne
  have e : i.1 r = j.1 r := by
    conv => lhs; rw [← hi']
    conv => rhs; rw [← hj']
    simp [put,Function.update_of_ne hrs]
  exact hi.symm.trans ((congrArg _ e).trans hj)

variable (A)
def rows (M : Type) : Set (Finset (A.V M)) :=
  {B | ∃ (r : A.R) (z : A.X M) (D : Finset (A.Local r)),
    D ∈ (A.piece r).layer.blocks ∧ B = D.map (A.line r z)}

/-- Any point in the moving part lets us use its index as the base of the line. -/
theorem row_at {B : Finset (A.V M)} (h : B ∈ A.rows M) {i x} (hx : Sum.inr (i,x) ∈ B) :
    ∃ (r : A.R) (D : Finset (A.Local r)),
      D ∈ (A.piece r).layer.blocks ∧ B = D.map (A.line r i) ∧ Sum.inr (i.1 r,x) ∈ D := by
  obtain ⟨r,z,D,hd,rfl⟩ := h
  have he := (on_right ..).mp hx
  exact ⟨r,D,hd,by rw [rebase he.1],he.2⟩

theorem row_mark {B : Finset (A.V M)} (h : B ∈ A.rows M) {x y : F}
    (hx : Sum.inl x ∈ B) (hy : Sum.inl y ∈ B) : x = y := by
  obtain ⟨r,z,D,hd,rfl⟩ := h
  have e := (A.piece r).layer.one_fixed D hd
  exact Option.some.inj ((e _ ((on_left _).mp hx)).symm.trans (e _ ((on_left _).mp hy)))

theorem row_uniq {B D : Finset (A.V M)} (hb : B ∈ A.rows M) (hd : D ∈ A.rows M)
    {i x} {y : A.V M} (hx : Sum.inr (i,x) ∈ B) (hy : y ∈ B)
    (hne : Sum.inr (i,x) ≠ y) (hu : Sum.inr (i,x) ∈ D) (hv : y ∈ D) : B = D := by
  obtain ⟨r,U,hU,rfl,hx'⟩ := A.row_at hb hx
  obtain ⟨s,W,hW,rfl,hu'⟩ := A.row_at hd hu
  rcases y with y|⟨j,y⟩
  · have hy' := (on_left _).mp hy
    have hv' := (on_left _).mp hv
    have e := (A.fixed y).unique ((A.piece r).layer.one_fixed _ hU _ hy')
      ((A.piece s).layer.one_fixed _ hW _ hv')
    subst s
    rw [(A.piece r).layer.uniq _ hU _ hW _ hx' _ hy' (by simp) hu' hv']
  · have ey := (on_right ..).mp hy
    have ev := (on_right ..).mp hv
    have ers : r = s := by
      by_cases he : i = j
      · subst j
        have hxy : x ≠ y := fun h => hne (by rw [h])
        exact (A.inside x y hxy).unique
          (((A.piece r).layer.inside _ _ _ hxy).mp ⟨U,hU,hx',ey.2⟩)
          (((A.piece s).layer.inside _ _ _ hxy).mp ⟨W,hW,hu',ev.2⟩)
      · exact same_axis he (A.put_read _ _) ey.1 (A.put_read _ _) ev.1
    subst s
    have neq : (Sum.inr (i.1 r,x) : A.Local r) ≠ .inr (j.1 r,y) := by
      intro e
      obtain ⟨hi,hx''⟩ := Prod.mk.inj (Sum.inr.inj e)
      have hij : i = j := (A.put_read r i).symm.trans ((congrArg _ hi).trans ey.1)
      exact hne (by rw [hij,hx''])
    rw [(A.piece r).layer.uniq _ hU _ hW _ hx' _ ey.2 neq hu' ev.2]

end Steiner.Scheme
end
