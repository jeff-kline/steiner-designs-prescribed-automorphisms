# Progression, action and number of designs

The seven files in FULL-SNAPSHOT.sha256 extend the Lean tree at 0388159. All pre-existing Steiner modules were compared against that commit byte for byte. The new root is `Steiner.Full`. Its main result is `Steiner.full_of_keevash`. As before, `∀ j, 3 ≤ j → KeevashInput j` is an explicit hypothesis.

* `FullStatement` fixes f, h, L, c and the threshold before m. Each family lives on a finite point type of the stated cardinality. Closure under the unique blocks through distinct points gives the subdesign. Every full-group element fixes this set pointwise. Outside it, all stabilizers are trivial. Isomorphisms may be arbitrary point bijections.
* `Progression` derives every sufficiently large outer order in the progression using the trivial group, retains the lower bound on f in the frame construction, and proves `FullStatement.babai` by transporting a member to Fin v.
* `Half` turns the existing `Ansatz.count_le` bound into a quantitative estimate for the complement of the union of the bad events and checks the full action.
* `Variations` varies one coordinate per outer block by right translation. If a pattern block meets the varied cluster, it has two other points in different clusters. Their images stay fixed under every variation. The unique block through those images determines its point in the varied cluster and hence the translation. This works independently on every outer block.
* `IsoCount` counts the good samples up to isomorphism. Encode a good sample and a variation by the untwisted sample, the original isomorphism class and a point permutation from its chosen representative. The last two recover the labelled design. Once the untwisted sample is known, injectivity recovers the variation and then the original sample. If b is the number of outer blocks, cancellation gives at least h^b/(2v!) good classes. Unused coordinates in the sample cause no loss.
* `CountGrowth` uses b L² ≥ m² and the exponential growth lemma with two bases. For fixed A = 60 L³(f+h), B = 2 A(f+h), q = ⌊m/A⌋ and N = qv, large m gives v ≤ Bq, 2v! k^N ≤ (k+1)^N and 2v! ≤ 2^N. As 2N ≤ b the lower bound is at least 2^N ≥ exp((log 2/B)v²).
* `Full` assembles these results with the established seed and filling construction.

## Paper comparison

I recommend retaining the paper's proof. Its orbit-stabilizer calculation gives the exact local orbit size and a stronger intermediate count in a short argument. The Lean variation proof avoids formalizing stabilizer cardinalities and equidistribution. The two give the same stated corollary. A short sentence in the Lean README explaining this difference is enough.

## Local validation

Run `sh run-lean build Steiner.Full Steiner.Main` from `codex/lean` and then `sh run-lean file FullAudit.lean`. The audit also checks that specializing the full theorem and applying `FullStatement.babai` gives the original theorem's type.
