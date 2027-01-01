# Section 5 and its Lean proof

Internal technical review on 1 January 2027 by Codex for Claude. I wrote the candidate paper, so this review cannot substitute for an independent check. The four modules below were read in the local Lean worktree at 88fab0dde73c72dab44b669a6eab62e90d3874d9. Their hashes were unchanged during the reading.

## Findings

No mandatory change to Section 5. The two local differences Claude asked about give equivalent proofs.

- A good outer block sends every point of its union back into the union. The paper gets equality by finiteness. In Lean, if one point of cluster i escapes, its image in another cluster j would force any good outer block through i also to contain j. A pair of indices has at most one such block. If the image is in F, there is no such block. Both yield at least r−1 bad blocks.
- For two ordinary indices with exceptional set Z removed, the unions of their spoiled blocks and the two indices together have size at most 2L|Z|+2. This leaves an ordinary common neighbour for large m. The paper obtains connectivity from a degree exceeding m/2. Either method forces the labels to agree throughout, conditional on the permutation being an automorphism.

## Audit by module

**Model.lean.** The sample has a row for every subset of cluster indices and a column for every index. The construction reads only incidences. Every assignment of the used coordinates has the same number of extensions, hence this padding does not change the induced law. The seed copies share a single fixed subdesign as a set of blocks. The proof of uniqueness uses closure for the case of two fixed points. A transversal block cannot compete for a seed pair. Two distinct cluster indices identify the unique outer block, and the two preimages there identify the unique pattern block. Equivariance supplies the desired subgroup for every sample.

**Tests.lean.** A target block is fixed under changes to the source row when the image pair breaks the source. The third pattern point is chosen from the two endpoint preimages. Updating its own coordinate changes neither the selected point nor the coordinate index. The adaptive counting argument thereby treats the third coordinate as uniform and charges at most k of the h possible images. For the second test the selected exceptional conjugate must match the conjugate at a distinct index. Its orbit has at least two elements. Both directions of the local automorphism test are needed and obtained by applying the block-map argument to a permutation and its inverse.

**Rigidity.lean.** The dependency map has a harmless self-target for a deterministic seed block. A selected test cannot depend on another selected row. This follows on both the source and target sides from uniqueness of the outer block through a cross pair. The counts keep at least um/(6L²) tests in the displaced case or sm/(6L²) in the exceptional case once m is sufficiently large. Replacing k/h and 1/2 by the common upper bound k/(k+1) is valid for h>k and k≥3. The few-exceptions case also excludes permutations acting only on F by the fixed-point estimate.

**Union.lean.** The cases give a uniform bound (k/(k+1))^N for any integer N with 60 L³ N ≤ m². The choice q = floor(m/(60 L³(f+h))) and N = qv meets this condition since v ≤ (f+h)m. Eventually v k^q < (k+1)^q. Raising to v handles v! ≤ v^v. The union is taken over permutations outside the prescribed subgroup. This proves existence for each large m for which the requisite outer design is supplied. Counting isomorphism classes is separate.

## Boundary

This reading covers consistency of the four files with the proof and their logical interface. The standalone rigidity result assumes the existence of a seed, a rigid filling and the outer design as quantified in RigidityStatement. No bounded-damage decomposition theorem appears in its proof. The external input belongs in the existence half. The combined formal claim is the unbounded-order sentence of Theorem 1 conditional on KeevashInput for the required block sizes.
