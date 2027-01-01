# Cold examination: automorphism groups of Steiner designs

2027-01-01. Examiner: Claude (Opus 5.6), one pass, working only from `PROMPT.md` and `packet/`. All checks were by reading and hand calculation.

| Item | Verdict |
|---|---|
| 1. Keevash Theorem 3.1 implies `KeevashInput` | VERIFIED |
| 2. The Lean statements | VERIFIED |
| 3. Progression, action, Corollary 6 | VERIFIED |
| 4. Sections 3–5 and introduction | VERIFIED (quick read) |

I found no gap. That means this pass did not find one. It is not a certificate, and everything remains conditional on Keevash's theorem.

## 1. External input: VERIFIED

Notation: q = k, r = 2, D = p = |P|, Σ = S_k, Φ = all injections, one pattern for each a ∈ P^k with a_1 = 1.

- **Cliques.** `IsCliqueTag` gives (i, j, a_i⁻¹a_j) in both directions, as in Section 2. Left multiplication normalizes a_1 = 1, so molecules correspond exactly to labelled cliques. J is a 0/1 vector, so a decomposition cannot repeat a clique, and it yields the set C in `Partitions`.
- **Lattice.** `InLattice` is the ℤ-span over all cliques of the full complex. This is ⟨γ(Φ)⟩ of Def. 2.21, which also has no support restriction. f ↦ (ψ ↦ Σ_d f(ψ(s),ψ(t),d)e_d) is injective and linear, and it sends clique indicators to molecules, so membership transfers both ways.
- **Elementarity (Def. 2.22).** On one orbit the atom of tag d is e_d in forward slots and e_{d⁻¹} in reverse slots. Distinct d have disjoint supports, including when d and d' = d⁻¹ ≠ d, and when d is an involution.
- **Regularity (Def. 2.37).** M = k!·C(n−2,k−2)·p^(k−2) is right. A lost embedding has a second damaged pair: at most 2Δ choices for one sharing an endpoint, O(nΔ) for one disjoint (k ≥ 4 only). The loss is O(n^(k−3)). This holds when the fixed tag lies on a damaged pair. Missing types get exactly 0, as (1 ± c)·0 requires. The weight 1/M ~ n^(2−k)/(k(k−1)p^(k−2)) is in range once ω is small in terms of k and p.
- **Extendability (Defs. 2.9, 2.10, 2.25).** Constraints come from H \ H[F], so each constrained pair has a free vertex. Undamaged pairs carry every tag, so avoiding damaged pairs satisfies all constraints together. Singletons and triples are unconstrained, since γ[G]^A lives only on pairs. F = ∅ and no free vertices are both fine.
- **Constants.** ω₀(k,p); then ω; then c ≤ ω^(h^20); then n₀, depending on k, P, Δ. This matches the theorem and the quantifiers `∀ P Δ, ∃ n₀, ∀ n J`. All error terms are uniform in J. The values of h and δ are copied correctly.
- **Every finite P.** Perfectness is used only to prove lattice membership, which `KeevashInput` assumes. The other checks do not use it.

Attempts to make `KeevashInput` false: P trivial; P abelian (the obstruction is caught by `InLattice`); k = 3; a pair retaining only some of its tags; involution tags; diagonal tags (excluded by `IsTagSet`); small n (absorbed by n₀). None worked.

I also checked the paper's lattice computation (F a homomorphism, (k−1)u_i = 0, KW = 0, class of J zero). It is correct.

## 2. Lean statements: VERIFIED

- `Design` is the usual definition. `Design.aut` is the full group of block-preserving permutations, not a chosen subgroup.
- `BabaiStatement k` says: for every finite G and every N there is a design on v ≥ N points with `D.aut ≃* G`. This is the first sentence of Theorem 1. Taking `G : Type` loses nothing for finite groups.
- **Triviality.** Designs with no block or one block exist only for v ≤ 1 or v = k, and arbitrary N excludes them. `babai_one` excludes them by k < v.
- **Vacuity.** The theorems would be empty only if `KeevashInput j` failed for some j ≥ 3. Item 1 found no such case. Assuming it for all j ≥ 3 is necessary as the proof is arranged, because L is chosen inside it.
- `babai_of_keevash` does not state the progression, the action or Corollary 6.

## 3. What only the paper proves: VERIFIED

- **Progression.** f, h and L are fixed before m. Lemma 2 with trivial P and block size L gives the outer design for all large m ≡ 1 mod L(L−1), so v = f + mh. All three are at least k: h > k by Lemma 4, L is large, and f ≡ 1 mod k(k−1) with f ≥ z ≥ 15 forces f > k.
- **Action.** G fixes F pointwise, F carries a subdesign, and left multiplication on each X_i is free. The coordinate changes commute with λ(G), so the action survives, and the proof gives Aut D equal to this copy of G.
- **Corollary 6.** The stabilizer of D₀ in C^L is C^L ∩ diag λ(H) by Lemma 5, so R ≥ |C|^L/h ≥ h^(L−1) > 1. Fillings are uniform and independent, and can be read off the labelled design. There are R^(m(m−1)/(L(L−1))) labelled designs, a 1 − o(1) fraction have full group G, and each class contains at most v! of them. Since log v! = O(v log v), the bound exp(cv²) follows, with c depending only on the choices fixed for k and G.

## 4. Sections 3–5 and introduction: VERIFIED on a quick read

- **Lemma 3.** The use limit and bounded marked degree leave a valid choice at every step.
- **Lemma 4.** Block sizes, stabilizers, tag counts (including K − 1 = 2(k−2) + C(k−2,2)) and both divisibilities hold for k odd and even. Δ does not depend on j, so there is no circularity.
- **Lemma 5.** All h tags on each path edge are used, so each prescribed support carries one orbit, and the recursion gives left translations. Equation (1) does need [H:G] ≥ 3, which is supplied.
- **Many displaced.** Targets of tests in I lie outside I, so they are fixed by the conditioning. The third point is uniform and the tests are independent.
- **Many exceptional.** The orbit size of at least 2 follows from (1). r − u is linear in m.
- **Few of either.** Minimum degree above m/2 gives connectivity. The fixed-point bound is correct and is about v/(k−1) ≤ v/2, below the agreement (1 − 1/(5L))mh.

## Wording only (no mathematical effect)

1. Lemma 2 is stated for perfect P, while `KeevashInput` is for all finite P. One sentence should say that the regularity and extendability arguments do not use perfectness.
2. Abstract and p. 2: "at each order v that we construct" / "at each of these orders". Corollary 6 says "all sufficiently large m". Say that the threshold on m may be raised.
3. Theorem 1: "fixed integers f, h, L ≥ k" can be read as bounding only L.
4. First rigidity bullet, p. 2: "fails to preserve many of the clusters" is ambiguous. Suggest "if there are many clusters that σ does not preserve".
5. u is a number of points in Section 3 and of displaced indices in Section 5; d is both a tag label and ⌊k/2⌋.
6. The paper does not mention the Lean proof. If the release does, it should name the assumption and say that the progression and Corollary 6 are outside the final Lean theorem. "No separate reviewer" in "Role of AI" may also need updating; this report is by an AI, not a human expert.

## Not checked

- Keevash's proof, and whether later versions of his paper change Theorem 3.1. I read pp. 10–19 of v1 only.
- The Lean build, its axioms, and the imported files `Steiner.Seed` and `Steiner.Union`, which are not in the packet. I took the compilation as given.
- The bibliography and history: what Babai, Kantor, Mendelsohn, Doyen–Kantor and Frucht state, the quotation from Kantor, novelty, and the comparison with Kline [7].
- Explicit thresholds; the paper claims none.
