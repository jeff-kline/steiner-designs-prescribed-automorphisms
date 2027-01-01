# Review of the external input to Steiner.babai_of_keevash

**Verdict.** Theorem 3.1 implies the exact `Steiner.KeevashInput k` for each \(k\ge3\). I found no missing group hypothesis or small-parameter exception. This is a mathematical check of the specialization. Lean still assumes this input, and this review takes Theorem 3.1 itself as given.

I compared `lean/Steiner/Definitions.lean` at 2bca116 (unchanged at 0388159) with Peter Keevash, *The existence of designs II*, arXiv 1802.05900v1, pp. 10–18, especially the displayed statement on p. 18. I used the local PDF `reviews/release-bhaskar-rao-2026-12-29/review-work/keevash.pdf`, SHA-256 `744d8140676ef2b6c6ffc8c729feec618502b3c42fd93da32e0d3aebd5cea3db`. The Lean file has SHA-256 `2bf7f2e0a8f0b69d711b02ac6b29c6618e1ac5dec4b7f89b0abdff6fe7e45009`.

## Parameters in dependency order

1. Fix \(k\ge3\), a finite group \(P\) and \(\Delta\in\mathbb N\). Choose an enumeration of \(P\), set \(p=|P|\ge1\), and use \(q=k,r=2,D=p\). Write \(K=\binom{k}{2}\) and \(a=k(k-1)p^{k-2}\).
2. Take \(\omega_0,N_*\) from Theorem 3.1 for these parameters. Its prescribed values are \(h=2^{50k^3}\), \(\delta=2^{-10^3 k^5}\). Put \(m=kh\).
3. Choose a fixed \(0<\omega<\min(\omega_0,1/2,1/a,a/2^{k-2})\) and \(c=\omega^{h^{20}}/2\).
4. Choose a natural \(n_0\) strictly greater than all of
\[
 N_*,\quad \omega^{-1/\delta},\quad 2k,\quad
 3+(K-1)\Delta/c,\quad 2\binom m2(1+\Delta).
\]
For every \(n\ge n_0\) the strict lower bound \(n^{-\delta}<\omega\) holds. All choices precede \(J\), including the threshold. The size of this threshold is immaterial to the existential statement.

## Host and full molecules

Use \(\Sigma=S_k\) and the complete complex \(\Phi_B=\operatorname{Inj}(B,[n])\) for every \(B\subseteq[k]\). Restrictions and precompositions remain injective, so this is an adapted complex with \(n\) vertices (Definitions 2.1, 2.13–15). Identify \([n]\) with `Fin n` by a fixed bijection. The two-face orbits are precisely the unordered image pairs.

Use one separate copy \(A_b\) of \(\Sigma^{\le}\) per \(b:[k]\to P\) normalized by \(b(1)=1_P\). Give the copies disjoint vertex names \((b,u)\) so even their face maps can be distinguished. Identify each copy's vertex positions with \([k]\). All injections on subsets of positions extend to permutations. A full embedding is a pair \((b,f)\) with \(f:[k]\hookrightarrow[n]\) (Definitions 2.19–21). For \(B=\{s<t\}\), set
\[
 \gamma_\theta=e_{b(u)^{-1}b(v)}
 \quad\text{if }\theta(s)=(b,u),\quad\theta(t)=(b,v).
\]
Here \(e_d\) is the standard unit vector in \(\mathbb Z^P\). For a host map \(\psi:B\to[n]\), set \(G_{\psi,d}=1_J(\psi(s),\psi(t),d)\). Multiple labels can occur on the same pair.

Thus the molecule on \(f([k])\) is the image of the Lean clique indicator with labels \(a_{f(u)}=b(u)\), extended arbitrarily elsewhere. Conversely order any Lean support by \(f\), then normalize the labels by multiplying all on the **left** by \(a_{f(1)}^{-1}\). This preserves every \(a_i^{-1}a_j\) in any group. The inverse tag on reversal is \(a_j^{-1}a_i\). Substituting \(g_i=a_i^{-1}\) also gives the convention \(g_i g_j^{-1}\) without commuting any factors.

## Integer lattice and the two readings

Define an integral linear map \(T\) by \((Tx)_{\psi,d}=x_{\psi(s),\psi(t),d}\) for every slot pair \(s<t\). Hence \(G=T(\mathrm{ind}\ J)\). A linear readback takes the coordinate on the single domain \(\{1,2\}\) with images \(i,j\) in that order when \(i\ne j\), and returns zero when \(i=j\). Its composite with \(T\) is identity on all zero-diagonal arrays, including every generator and every `IsTagSet` indicator.

By the full-embedding correspondence, \(T\) sends the Lean generators onto the full molecules in the boundary operator of Definition 2.21. The coefficient index in that operator is \(\mathcal A(\Phi)\). Partial embeddings used for local atoms do not enter this span. Repeated full molecules leave the integer span unchanged. Applying \(T\) in one direction and readback in the other proves
\[
 \mathrm{InLattice}\ k\ J \quad\Longleftrightarrow\quad
 G\in\langle\gamma(\Phi)\rangle .
\]
There is no division by two, averaging over slots or parity assumption. Both lattices use all cliques in the complete host, including those meeting missing tags.

## Atoms and types

Fix an orbit \(\{i,j\}\) and one reference direction \(i\to j\). A distinct atom is determined by \(d\in P\). On any slot pair its value in this direction is \(e_d\) and in the other direction \(e_{d^{-1}}\). Every \(d\) occurs since we can take the first two positions to \(i,j\), set their labels to \(1_P,d\), and extend. Within this orbit a single reference reading separates the basis vectors. Different orbits have disjoint support. This proves elementarity (Definition 2.22).

For each fixed domain \(B\), the identity component in Definition 2.26 distinguishes the \(p\) types and all relabellings are determined by that component via preservation or reversal of the ordering. No zero type occurs. By `IsTagSet`, reversal is an equivalence since inversion is involutive. The atom coefficient \(G_\psi^d\) of Definition 2.36 is exactly the corresponding 0 or 1. In particular \(\gamma(\phi)\le_\gamma G\) means all tags of that clique are present. For a partial two-face in copy \(A_b\), membership in \(\gamma[G]_{A_b}\) means its prescribed tag is present (Definitions 2.23–25).

## Regularity for all allowed embeddings

Fix \(B,\psi,d\) as in Definition 2.37, and put \(i=\psi(s),j=\psi(t)\). In the undamaged host the number of full **indexed embeddings** producing this atom is
\[
 M=k!\binom{n-2}{k-2}p^{k-2}
   =a(n-2)_{k-2},
\]
where the last factor is a falling factorial. Indeed choose the positions going to \(i,j\) in \(k(k-1)\) ways, inject the remaining positions, and assign normalized labels with the specified ratio. To count the latter, first normalize at the position over \(i\), assign \(d\) over \(j\) and choose all other labels freely. Renormalizing at position 1 is bijective. This count includes all \(k!\) enumerations of a given labelled support.

Use \(y_\phi=1/M\) on every allowed embedding. Since \(n\ge 2k\),
\[
 a\,2^{2-k}n^{k-2}\le M\le a n^{k-2}.
\]
The chosen \(\omega\) puts \(y_\phi\) in the required interval \([\omega n^{2-k},\omega^{-1} n^{2-k}]\).

If the specified tag is absent the sum is exactly zero. Otherwise its own pair needs no test, even if other labels on that pair are absent. Call a pair damaged when any label is missing. This relation on distinct vertices is symmetric by `IsTagSet` and has maximum degree at most \(\Delta\) by `DamageAtMost`. Among the \(M\) embeddings above, condition on the root positions and the labels. The other images are uniform without replacement. For any other pair, one new endpoint is uniform among \(n-2\) possibilities if its partner is rooted, or among \(n-3\) after exposing its free partner. Its probability of damage is at most \(\Delta/(n-3)\). The fraction excluded is therefore at most \((K-1)\Delta/(n-3)<c\). The required sum lies in \([1-c,1]\) for a present tag. This holds simultaneously for every reading and type.

## Extendability for each pattern

Take any rank \(h\) extension from Definitions 2.8–10. It has at most \(m=kh\) vertices since \(H\subseteq[k](S)\) with \(|S|=h\). The prescribed embedding of the roots is injective. The extra restrictions are only on \(H\setminus H[F]\). Thus even a damaged pair of roots imposes no additional test. The system \(\gamma[G]_{A_b}\) is defined on two-faces, so it suffices to avoid every damaged pair with a free endpoint.

With \(t>0\) free vertices start from all \(n^t\) assignments. Each vertex pair involving a free endpoint rules out at most \(n^{t-1}\) assignments by collision and at most \(\Delta n^{t-1}\) by damage, by fixing every image except that endpoint. At least
\[
 n^t-\binom m2(1+\Delta)n^{t-1}\ge n^t/2\ge\omega n^t
\]
remain. These are embeddings because the host is complete and they meet all defined restrictions for the specified pattern. If \(t=0\), the prescribed map alone suffices and \(1\ge\omega\). This proves the required extension count for every copy.

## Output and attempts to break the implication

Theorem 3.1 now supplies a 0–1 selection of full embeddings. Read the sum back at every directed tag. Each selected support is contained in \(J\), and each present tag belongs to exactly one selected support, by nonnegativity and the unit target. Each support is nonempty because \(k\ge3\). In particular distinct selected embeddings cannot have the same tag set. Taking the set of their tag sets gives all three clauses of `Partitions`.

* \(P=1\) gives one type and one normalized pattern. At \(k=3\) a fixed pair occurs in \(6(n-2)\) full embeddings. With \(\Delta=0\) there is no loss.
* In \(C_2\) a self-inverse label still contributes one atom, seen in both directions. In \(C_3\) the two nonidentity labels give different atoms on a fixed direction. Reversing the map interchanges their readings. Noncommutativity makes no difference to the left normalization or inverse rule.
* A tag deleted on only one orientation violates `IsTagSet`. Losing only part of the labels on a pair is allowed and was accounted for above. No perfection or divisibility-to-lattice implication was used.
* A failure at an isolated small \(n\) cannot refute the input. The order threshold may depend on \(k,P,\Delta\). A sequence with growing \(\Delta\) or a changing group would also miss those quantifiers. The Lean main theorem requires the input only at block sizes at least three.

## Lean effort, without implementation

Assuming an already available faithful Lean statement of Theorem 3.1 with its definitions, I would budget roughly **2,000–4,000 additional lines** for this specialization. Allow about 700–1,400 for the complex, atoms, types, lattice transport and partition extraction, 700–1,400 for indexed embedding counts and regularity, and 600–1,200 for extensions and parameter inequalities. For scale the current `Steiner/*.lean` files total 3,894 lines. The main uncertainty is the API for partial injections, orbit indexing and restriction of labelled faces.

If those definitions and the general theorem statement must first be encoded, allow another roughly **1,200–3,000 lines**. These are planning estimates. Neither range includes proving Theorem 3.1 itself. A conditional derivation would move the explicit assumption to the general theorem and would still leave it as a premise. No new Lean development was started.
