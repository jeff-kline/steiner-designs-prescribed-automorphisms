-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions

/-!
# The designs of Section 5

A point of the sample space assigns a `G`-equivariant permutation of `H` to every pair
(block of the outer design, cluster). Each choice gives a Steiner design on which `G` acts.
-/

@[expose] public section

namespace Steiner

/-- The group `C` of Section 4: the permutations of `H` that commute with left multiplication by
`G`. -/
def equivariant {H : Type*} [Group H] (G : Subgroup H) : Subgroup (Equiv.Perm H) where
  carrier := {π | ∀ g ∈ G, ∀ x, π (g * x) = g * π x}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {a b} ha hb g hg x => by
    change a (b (g * x)) = g * a (b x)
    rw [hb g hg, ha g hg]
  inv_mem' := fun {a} ha g hg x => by
    apply a.injective
    rw [ha g hg]
    simp

/-- The data fixed before the random choices. -/
structure Ansatz (k L m : ℕ) (F : Type*) {H : Type*} [Group H] (G : Subgroup H) where
  /-- The seed. -/
  seed : Seed k F G
  /-- The pattern. -/
  pattern : Filling L k H
  rigid : pattern.Rigid
  /-- The outer design on the clusters. -/
  outer : Design (Fin m) L
  /-- An enumeration of every outer block. -/
  enum : Finset (Fin m) → Fin L → Fin m
  enum_inj : ∀ B ∈ outer.blocks, Function.Injective (enum B)
  mem_iff : ∀ B ∈ outer.blocks, ∀ i, i ∈ B ↔ ∃ j, enum B j = i

namespace Ansatz

variable {k L m : ℕ} {F H : Type*} [Group H] {G : Subgroup H} (D : Ansatz k L m F G)

/-- The sample space. Coordinates at pairs that are not incident are not used. -/
abbrev Sample (m : ℕ) {H : Type*} [Group H] (G : Subgroup H) : Type _ :=
  Finset (Fin m) → Fin m → equivariant G

/-- The copy of the seed at cluster `i`. -/
def seedEmb (F H : Type*) {m : ℕ} (i : Fin m) : F ⊕ H ↪ F ⊕ (Fin m × H) where
  toFun := Sum.map id (fun x => (i, x))
  inj' := by
    rintro (a | x) (b | y) h
    · simpa using h
    · simp at h
    · simp at h
    · simpa using h

/-- The copy of the pattern on the clusters of the outer block `B`, with changed coordinates. -/
def patternEmb (ω : Sample m G) {B : Finset (Fin m)} (hB : B ∈ D.outer.blocks) :
    Fin L × H ↪ F ⊕ (Fin m × H) where
  toFun p := Sum.inr (D.enum B p.1, (ω B (D.enum B p.1)).1 p.2)
  inj' := by
    rintro ⟨j, x⟩ ⟨j', y⟩ h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := D.enum_inj B hB h1
    rw [(ω B (D.enum B j)).1.injective h2]

/-- The blocks for the choice `ω`. -/
def blocks (ω : Sample m G) : Set (Finset (F ⊕ (Fin m × H))) :=
  {A | (∃ i : Fin m, ∃ A₀ ∈ D.seed.design.blocks, A₀.map (seedEmb F H i) = A) ∨
    ∃ (B : Finset (Fin m)) (hB : B ∈ D.outer.blocks), ∃ A₀ ∈ D.pattern.blocks,
      A₀.map (D.patternEmb ω hB) = A}

omit [Group H] in
theorem inl_mem_seed {i : Fin m} {A : Finset (F ⊕ H)} {a : F} :
    Sum.inl a ∈ A.map (seedEmb F H i) ↔ Sum.inl a ∈ A := by
  simp [seedEmb, Finset.mem_map]

omit [Group H] in
theorem inr_mem_seed {i j : Fin m} {A : Finset (F ⊕ H)} {x : H} :
    Sum.inr (j, x) ∈ A.map (seedEmb F H i) ↔ i = j ∧ Sum.inr x ∈ A := by
  simp only [Finset.mem_map, seedEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a | y, hy, h⟩
    · simp at h
    · simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨h.1, h.2 ▸ hy⟩
  · rintro ⟨rfl, h⟩
    exact ⟨_, h, rfl⟩

theorem inl_notMem_pattern (ω : Sample m G) {B : Finset (Fin m)} (hB : B ∈ D.outer.blocks)
    {A : Finset (Fin L × H)} {a : F} : Sum.inl a ∉ A.map (D.patternEmb ω hB) := by
  simp [patternEmb, Finset.mem_map]

theorem inr_mem_pattern (ω : Sample m G) {B : Finset (Fin m)} (hB : B ∈ D.outer.blocks)
    {A : Finset (Fin L × H)} {i : Fin m} {x : H} :
    Sum.inr (i, x) ∈ A.map (D.patternEmb ω hB) ↔
      ∃ j, D.enum B j = i ∧ (j, (ω B i).1.symm x) ∈ A := by
  simp only [Finset.mem_map, patternEmb, Function.Embedding.coeFn_mk, Sum.inr.injEq,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨j, y, hy, rfl, rfl⟩
    exact ⟨j, rfl, by simpa using hy⟩
  · rintro ⟨j, rfl, h⟩
    exact ⟨j, _, h, rfl, by simp⟩

/-- Two points of one seed copy lie in exactly one block. -/
theorem existsUnique_seed (ω : Sample m G) (i : Fin m) {p q : F ⊕ H} (hpq : p ≠ q) :
    ∃! A, A ∈ D.blocks ω ∧ seedEmb F H i p ∈ A ∧ seedEmb F H i q ∈ A := by
  obtain ⟨A₀, ⟨hA₀, hp, hq⟩, hu⟩ := D.seed.design.existsUnique_block p q hpq
  refine ⟨A₀.map (seedEmb F H i), ⟨Or.inl ⟨i, A₀, hA₀, rfl⟩, Finset.mem_map_of_mem _ hp,
    Finset.mem_map_of_mem _ hq⟩, ?_⟩
  rintro A ⟨⟨i', A₁, hA₁, rfl⟩ | ⟨B, hB, A₁, hA₁, rfl⟩, h1, h2⟩
  · -- another seed copy
    have back : ∀ r : F ⊕ H, seedEmb F H i r ∈ A₁.map (seedEmb F H i') →
        r ∈ A₁ ∧ (i' = i ∨ ∃ a, r = Sum.inl a) := by
      rintro (a | x) h
      · exact ⟨inl_mem_seed.mp h, Or.inr ⟨a, rfl⟩⟩
      · obtain ⟨h1, h2⟩ := inr_mem_seed.mp h
        exact ⟨h2, Or.inl h1⟩
    obtain ⟨b1, c1⟩ := back p h1
    obtain ⟨b2, c2⟩ := back q h2
    obtain rfl := hu A₁ ⟨hA₁, b1, b2⟩
    rcases c1 with rfl | ⟨a, rfl⟩
    · rfl
    rcases c2 with rfl | ⟨b, rfl⟩
    · rfl
    have hF := D.seed.closed A₁ hA₁ a b (fun h => hpq (h ▸ rfl)) b1 b2
    ext z
    simp only [Finset.mem_map]
    refine ⟨?_, ?_⟩ <;>
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := hF w hw
      exact ⟨_, hw, rfl⟩
  · -- a pattern block meets each cluster at most once and misses `F`
    rcases p with a | x
    · exact absurd h1 (D.inl_notMem_pattern ω hB)
    rcases q with a | y
    · exact absurd h2 (D.inl_notMem_pattern ω hB)
    obtain ⟨j, hj, h1⟩ := (D.inr_mem_pattern ω hB).mp h1
    obtain ⟨j', hj', h2⟩ := (D.inr_mem_pattern ω hB).mp h2
    obtain rfl := D.enum_inj B hB (hj.trans hj'.symm)
    have := D.pattern.transversal A₁ hA₁ _ h1 _ h2 rfl
    simp only [Prod.mk.injEq, true_and, EmbeddingLike.apply_eq_iff_eq] at this
    exact absurd (this ▸ rfl) hpq

/-- Two points of different clusters lie in exactly one block. -/
theorem existsUnique_pattern (ω : Sample m G) {i i' : Fin m} (hi : i ≠ i') (x y : H) :
    ∃! A, A ∈ D.blocks ω ∧ Sum.inr (i, x) ∈ A ∧ Sum.inr (i', y) ∈ A := by
  obtain ⟨B, ⟨hB, hiB, hiB'⟩, huB⟩ := D.outer.existsUnique_block i i' hi
  obtain ⟨j, hj⟩ := (D.mem_iff B hB i).mp hiB
  obtain ⟨j', hj'⟩ := (D.mem_iff B hB i').mp hiB'
  have hjj : j ≠ j' := fun h => hi (by rw [← hj, ← hj', h])
  obtain ⟨A₀, ⟨hA₀, h1, h2⟩, hu⟩ := D.pattern.existsUnique_block
    (j, (ω B i).1.symm x) (j', (ω B i').1.symm y) hjj
  refine ⟨A₀.map (D.patternEmb ω hB), ⟨Or.inr ⟨B, hB, A₀, hA₀, rfl⟩,
    (D.inr_mem_pattern ω hB).mpr ⟨j, hj, h1⟩, (D.inr_mem_pattern ω hB).mpr ⟨j', hj', h2⟩⟩, ?_⟩
  rintro A ⟨⟨l, A₁, hA₁, rfl⟩ | ⟨B', hB', A₁, hA₁, rfl⟩, h3, h4⟩
  · exact absurd ((inr_mem_seed.mp h3).1.symm.trans (inr_mem_seed.mp h4).1) hi
  · obtain ⟨l, hl, h3⟩ := (D.inr_mem_pattern ω hB').mp h3
    obtain ⟨l', hl', h4⟩ := (D.inr_mem_pattern ω hB').mp h4
    obtain rfl := huB B' ⟨hB', (D.mem_iff B' hB' i).mpr ⟨l, hl⟩, (D.mem_iff B' hB' i').mpr ⟨l', hl'⟩⟩
    obtain rfl := D.enum_inj _ hB (hl.trans hj.symm)
    obtain rfl := D.enum_inj _ hB (hl'.trans hj'.symm)
    rw [hu A₁ ⟨hA₁, h3, h4⟩]

/-- The Steiner design for the choice `ω`. -/
def design [Nonempty (Fin m)] (ω : Sample m G) : Design (F ⊕ (Fin m × H)) k where
  blocks := D.blocks ω
  card_eq := by
    rintro A (⟨i, A₀, hA₀, rfl⟩ | ⟨B, hB, A₀, hA₀, rfl⟩)
    · rw [Finset.card_map, D.seed.design.card_eq _ hA₀]
    · rw [Finset.card_map, D.pattern.card_eq _ hA₀]
  existsUnique_block := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin m)›
    rintro (a | ⟨i, x⟩) (b | ⟨i', y⟩) h
    · exact D.existsUnique_seed ω i₀ (p := Sum.inl a) (q := Sum.inl b) (fun h' => h (by simpa using h'))
    · exact D.existsUnique_seed ω i' (p := Sum.inl a) (q := Sum.inr y) (by simp)
    · exact D.existsUnique_seed ω i (p := Sum.inr x) (q := Sum.inl b) (by simp)
    · by_cases hi : i = i'
      · subst hi
        exact D.existsUnique_seed ω i (p := Sum.inr x) (q := Sum.inr y)
          (fun h' => h (by simpa using h'))
      · exact D.existsUnique_pattern ω hi x y

/-- The prescribed action preserves every one of the designs. -/
theorem action_mem_aut [Nonempty (Fin m)] (ω : Sample m G) {g : H} (hg : g ∈ G) :
    leftAction F (Fin m) H g ∈ (D.design ω).aut := by
  -- it is enough to treat one direction, for `g` and for `g⁻¹`
  have one : ∀ g ∈ G, ∀ A ∈ D.blocks ω, A.map (leftAction F (Fin m) H g).toEmbedding ∈ D.blocks ω := by
    rintro g hg A (⟨i, A₀, hA₀, rfl⟩ | ⟨B, hB, A₀, hA₀, rfl⟩)
    · refine Or.inl ⟨i, _, (D.seed.invariant g hg A₀).mpr hA₀, ?_⟩
      rw [Finset.map_map, Finset.map_map]
      congr 1
      ext (a | x) <;> rfl
    · have h1 := ((D.rigid fun _ => Equiv.mulLeft g).mpr ⟨g, fun _ _ => rfl⟩ A₀).mpr hA₀
      refine Or.inr ⟨B, hB, _, h1, ?_⟩
      rw [Finset.map_map, Finset.map_map]
      congr 1
      ext ⟨j, x⟩
      exact congrArg (fun z => (Sum.inr (D.enum B j, z) : F ⊕ (Fin m × H)))
        ((ω B (D.enum B j)).2 g hg x)
  intro A
  refine ⟨fun h => ?_, one g hg A⟩
  have := one g⁻¹ (G.inv_mem hg) _ h
  rw [Finset.map_map] at this
  have e : (leftAction F (Fin m) H g).toEmbedding.trans
      (leftAction F (Fin m) H g⁻¹).toEmbedding = Function.Embedding.refl _ := by
    ext p
    change (leftAction F (Fin m) H g⁻¹ * leftAction F (Fin m) H g) p = p
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rwa [e, Finset.map_refl] at this

end Ansatz

end Steiner

end
