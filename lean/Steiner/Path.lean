-- SPDX-License-Identifier: GPL-3.0-only
module

public import Steiner.Develop
public import Steiner.Outer
public import Steiner.Toolkit

/-! # The clusterwise stabilizer of a filling with prescribed path supports -/

@[expose] public section
open scoped Classical
open Finset
namespace Steiner

variable {n k : ℕ} {P : Type} [Group P]

omit [Group P] in
theorem graphBlock_inj {S R : Finset (Fin n)} {a b : Fin n → P}
    (e : graphBlock S a = graphBlock R b) : S = R ∧ ∀ i ∈ S, a i = b i := by
  have f (i x) := Finset.ext_iff.mp e (i,x)
  simp only [mem_graphBlock] at f
  refine ⟨?_, fun i hi => ((f i (b i)).mpr ⟨?_,rfl⟩).2⟩
  · exact Finset.ext fun i => ⟨fun hi => ((f i (a i)).mp ⟨hi,rfl⟩).1,
      fun hi => ((f i (b i)).mpr ⟨hi,rfl⟩).1⟩
  · exact ((f i (a i)).mp ⟨hi,rfl⟩).1

namespace TagFamily
variable (C : TagFamily k (allTags (n+1) P))

def filling : Filling (n+1) k P where
  blocks := C.blocks
  card_eq := C.card_eq
  transversal := C.transv
  existsUnique_block := fun ⟨i,x⟩ ⟨j,y⟩ h => C.pair_unique (i := i) (j := j) (x := x) (y := y) h

/-- For each matching above a path edge, some support records that matching unambiguously. -/
def HasPath : Prop :=
  ∀ i : Fin n, ∀ d : P, ∃ (S : Finset (Fin (n+1))) (a : Fin (n+1) → P),
    S.card = k ∧ tags S a ∈ C.cliques ∧ i.castSucc ∈ S ∧ i.succ ∈ S ∧
    a i.castSucc = 1 ∧ a i.succ = d ∧
    ∀ b, tags S b ∈ C.cliques → (b i.castSucc)⁻¹ * b i.succ = d

theorem rigid (hn : 0 < n) (path : C.HasPath) : C.filling.Rigid := by
  intro τ
  constructor
  · intro h
    apply path_translation hn
    intro i x d
    obtain ⟨S,a,hS,ha,hi,hj,h1,hd,uniq⟩ := path i d
    have orig : graphBlock S a ∈ C.blocks := ⟨S,a,hS,ha,rfl⟩
    have ht := C.invariant x _ orig
    rw [image_graph] at ht
    have hs := (h _).mpr ht
    rw [image_graph] at hs
    obtain ⟨R,b,_,hb,eq⟩ := hs
    obtain ⟨rfl,he⟩ := graphBlock_inj eq
    have eu := uniq b hb
    rw [← he _ hi, ← he _ hj] at eu
    change (τ i.castSucc (x * a i.castSucc))⁻¹ * τ i.succ (x * a i.succ) = d at eu
    rw [h1,hd,mul_one] at eu
    exact inv_mul_eq_iff_eq_mul.mp eu
  · rintro ⟨g,hg⟩ B
    have hτ : τ = fun _ => Equiv.mulLeft g := funext fun i => Equiv.ext (hg i)
    rw [hτ]
    refine ⟨fun h => ?_, C.invariant g B⟩
    have hr := C.invariant g⁻¹ _ h
    have e : (clusterwise (fun _ : Fin (n+1) => Equiv.mulLeft g)).toEmbedding.trans
        (clusterwise (fun _ => Equiv.mulLeft g⁻¹)).toEmbedding =
        Function.Embedding.refl _ := by
      ext ⟨i,x⟩
      · rfl
      · change g⁻¹ * (g * x) = x
        simp
    rwa [map_map, e, map_refl] at hr

end TagFamily
end Steiner
end
