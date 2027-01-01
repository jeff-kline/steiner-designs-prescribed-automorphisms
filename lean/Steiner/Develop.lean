-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Definitions

/-! # Development of a partition of tags -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner

variable {n k : ℕ} {P : Type} [Group P]

def tags (S : Finset (Fin n)) (a : Fin n → P) : Set (Fin n × Fin n × P) :=
  {t | IsCliqueTag S a t}

def graphBlock (S : Finset (Fin n)) (a : Fin n → P) : Finset (Fin n × P) :=
  S.map ⟨fun i => (i,a i), fun _ _ h => congrArg Prod.fst h⟩

omit [Group P] in
@[simp] theorem mem_graphBlock {S : Finset (Fin n)} {a : Fin n → P} {i : Fin n} {x : P} :
    (i,x) ∈ graphBlock S a ↔ i ∈ S ∧ a i = x := by
  rw [graphBlock, Finset.mem_map]
  change (∃ j ∈ S, (j, a j) = (i,x)) ↔ _
  simp

/-- Translation does not affect any tag. -/
theorem tags_left (S : Finset (Fin n)) (a : Fin n → P) (g : P) :
    tags S (fun i => g * a i) = tags S a := by
  ext ⟨i,j,x⟩
  simp [tags, IsCliqueTag, mul_assoc]

theorem graphBlock_eq_of_shared {S R : Finset (Fin n)} {a b : Fin n → P}
    (e : tags S a = tags R b) {i : Fin n} (hi : i ∈ S) (hj : i ∈ R) (he : a i = b i) :
    graphBlock S a = graphBlock R b := by
  ext ⟨j,y⟩
  rw [mem_graphBlock, mem_graphBlock]
  by_cases h : i = j
  · subst j; simp [hi,hj,he]
  have eq := Set.ext_iff.mp e (i,j,(a i)⁻¹ * y)
  simpa [tags, IsCliqueTag, hi, hj, h, he, eq_comm] using eq


/-- Chosen tag cliques, with unique membership for each required tag. -/
structure TagFamily (k : ℕ) (J : Set (Fin n × Fin n × P)) where
  cliques : Set (Set (Fin n × Fin n × P))
  valid : ∀ c ∈ cliques, ∃ (S : Finset (Fin n)) (a : Fin n → P), S.card = k ∧ c = tags S a
  cover : ∀ t ∈ J, ∃! c, c ∈ cliques ∧ t ∈ c
  subset : ∀ c ∈ cliques, c ⊆ J

variable {J : Set (Fin n × Fin n × P)}

theorem family_of_partitions (h : Partitions k J) : Nonempty (TagFamily k J) := by
  obtain ⟨C,v,e,s⟩ := h
  exact ⟨⟨C,v,e,s⟩⟩

namespace TagFamily
variable (C : TagFamily k J)

/-- The blocks corresponding to the cliques, including every simultaneous left translate. -/
def blocks : Set (Finset (Fin n × P)) :=
  {B | ∃ (S : Finset (Fin n)) (a : Fin n → P),
    S.card = k ∧ tags S a ∈ C.cliques ∧ B = graphBlock S a}

theorem card_eq (B) (hB : B ∈ C.blocks) : B.card = k := by
  obtain ⟨S,a,hS,_,rfl⟩ := hB
  simpa [graphBlock]

theorem transv (B) (hB : B ∈ C.blocks) :
    ∀ x ∈ B, ∀ y ∈ B, x.1 = y.1 → x = y := by
  obtain ⟨S,a,_,_,rfl⟩ := hB
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
  change i = j at h
  subst j
  exact Prod.ext rfl ((mem_graphBlock.mp hx).2.symm.trans (mem_graphBlock.mp hy).2)

theorem pair_mem {B} (hB : B ∈ C.blocks) {i j : Fin n} {x y : P}
    (hi : (i,x) ∈ B) (hj : (j,y) ∈ B) (hne : i ≠ j) : (i,j,x⁻¹*y) ∈ J := by
  obtain ⟨S,a,_,ha,rfl⟩ := hB
  obtain ⟨hu,rfl⟩ := mem_graphBlock.mp hi
  obtain ⟨hv,rfl⟩ := mem_graphBlock.mp hj
  exact C.subset _ ha ⟨hu,hv,hne,rfl⟩

theorem pair_unique {i j : Fin n} {x y : P} (ht : (i,j,x⁻¹*y) ∈ J) :
    ∃! B, B ∈ C.blocks ∧ (i,x) ∈ B ∧ (j,y) ∈ B := by
  obtain ⟨c, ⟨hc,h⟩, uniq⟩ := C.cover _ ht
  obtain ⟨S,a,hS,rfl⟩ := C.valid c hc
  obtain ⟨hi,hj,hne,hd⟩ := h
  change x⁻¹*y = (a i)⁻¹ * a j at hd
  let b := fun l => x * (a i)⁻¹ * a l
  have hb : b i = x := by simp [b]
  have hb' : b j = y := by rw [show b j = x * ((a i)⁻¹ * a j) by simp [b,mul_assoc], ← hd]; simp
  have eb : tags S b = tags S a := tags_left _ _ _
  refine ⟨graphBlock S b, ⟨⟨S,b,hS,eb.symm ▸ hc,rfl⟩, mem_graphBlock.mpr ⟨hi,hb⟩,
    mem_graphBlock.mpr ⟨hj,hb'⟩⟩, ?_⟩
  rintro B ⟨⟨R,d,_,hd',rfl⟩,hu,hv⟩
  obtain ⟨hu,hx⟩ := mem_graphBlock.mp hu
  obtain ⟨hv,hy⟩ := mem_graphBlock.mp hv
  have eq := uniq (tags R d) ⟨hd',hu,hv,hne,by change x⁻¹*y = (d i)⁻¹ * d j; rw [hx,hy]⟩
  exact graphBlock_eq_of_shared (eq.trans eb.symm) hu hi (hx.trans hb.symm)

omit [Group P] in
theorem image_graph (S : Finset (Fin n)) (a : Fin n → P) (τ : Fin n → Equiv.Perm P) :
    (graphBlock S a).map (clusterwise τ).toEmbedding = graphBlock S (fun i => τ i (a i)) := by
  rw [graphBlock, Finset.map_map]
  rfl

theorem invariant (g : P) (B) (hB : B ∈ C.blocks) :
    B.map (clusterwise (fun _ => Equiv.mulLeft g)).toEmbedding ∈ C.blocks := by
  obtain ⟨S,a,hS,ha,rfl⟩ := hB
  exact ⟨S,fun i => g * a i,hS,by rw [tags_left]; exact ha,image_graph S a _⟩

end TagFamily
end Steiner
end
