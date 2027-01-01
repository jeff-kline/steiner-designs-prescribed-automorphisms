# Internal challenge record · 1 January 2027

[Candidate paper](main.pdf) · [Source](main.tex) · [Scope](CHARTER.md)

Codex wrote this record after drafting the argument. Claude contributed ideas and criticism. Neither contributor is independent. The checks here are deductions on paper. There was no search over examples and no formal verification.

## 1 · Could the vector theorem be inapplicable?

**Source examined.** P. Keevash, [The existence of designs II, v1](https://arxiv.org/abs/1802.05900v1), [cached PDF](../../release-bhaskar-rao-2026-12-29/review-work/keevash.pdf), pp. 10–18, especially the statement on p. 18. PDF SHA-256 is `744d8140676ef2b6c6ffc8c729feec618502b3c42fd93da32e0d3aebd5cea3db`. I used the definitions and theorem as stated. I did not audit the proof of Keevash's theorem, compare versions or verify its publication history.

| Possible failure | Check against the input |
|---|---|
| Wrong kind of host | Definitions 2.1, 2.14, 2.19 and 2.21. Keep the full injection complex, including deleted pairs. Give the normalized patterns distinct copies of the vertex set. Each is a copy of the restriction complex of the symmetric group. The target records deletions. |
| Inversion identifies two distinct labels | Definitions 2.15 and 2.22–2.26. Fix the image pair in one direction. In a forward slot the coordinate is the directed label. In a reverse slot the coordinate is its inverse. If two tags agree in even one slot, they agree in every slot. Involutions give the same coordinate in two different slots and never contribute twice in one slot. |
| Torsion missed by rational elimination | The four-clique relation lives in the full integral quotient. With labels $x,y$ the surviving term is $[x^{-1}y]-[x^{-1}]-[y]+[1]$. Any map from the perfect group to this abelian quotient is zero. The remaining edge relations use subtraction, with no division by $k-1$ or $\binom{k}{2}$. Theorem 3.1 asks for lattice membership in the full complex. |
| A missing label at the root pair spoils regularity | Definitions 2.36–2.37. A rooted embedding through a particular retained tag uses exactly that tag at its root. Other deletions there do not matter. On ordered supports there are $p^{k-1}$ normalized patterns and exactly $p^{k-2}$ give the specified quotient, whether or not a root endpoint carries the normalized label. The count includes all $k!$ orderings. The weights are assigned to embeddings, even if two embeddings give the same molecule. |
| An extension asks for a missing pair between fixed roots | Definitions 2.9, 2.10 and 2.25 restrict additional tests to faces outside the root complex. Each extra tested pair has a free endpoint. Avoid all damaged pairs there. When both endpoints are free the number of bad ordered pairs is at most $n\Delta$. When just one is free the bound is $\Delta$. The rank is enormous but fixed before the number of indices grows. |
| The thresholds depend on parameters that grow during the application | Use the trivial group for $F$, then fixed $\Gamma$ for the seed, then fixed $H$ for the path filling, then the trivial group with fixed block size $L$ for the outer design. Each host grows only after its own group, block size and deletion bound are fixed. |

The proof uses no conclusion about decomposing an arbitrary sparse coloured host. In particular, replacing the integral test by a test on the permitted embeddings would require a new argument.

## 2 · Could the special blocks double-cover a pair?

For a fibre point with coordinate $y$, its partner at difference $s$ is $ys$. Left development preserves that difference even when $s$ is noncentral. The element of the left action swapping the pair is $ysy^{-1}$. It can vary with $y$. The orbit of the base block for $s$ is indexed by the sets $\{y,ys\}$, so it covers every pair of that difference once, including when $s$ has conjugates. Each reserved point is used for exactly one difference.

For a non-involution $x$, equality of $\{y,yx\}$ and $\{w,wx\}$ with $w\ne y$ forces $x^2=1$. The two cross matchings to a helper have tags $1,x^{-1}$ when directed from the doubled fibre, since $(yx)^{-1}y=x^{-1}$. Pairs between helpers use tag $1$. No index pair recurs in different requests. Over any one index the helper degree stays bounded independently of the factorial choice of $b$.

A second degree check is useful. Let $a_i$ count uses of index $i$ as a helper in the last family of seed blocks. Exactly
\[
 2z(d-1)+u(k-2)+2t(k-2)+a_i(k-1)
\]
tags incident with $i$ are removed. The anchor loses two per helper. A helper loses two to the anchor and one to each of $k-3$ other helpers. Summing over $i$ and using $\sum_i a_i=bt(k-2)$ recovers twice the removal count in the paper.

### Boundary cases

- **Triples.** Here $d=1$. The involution blocks have the reserved point and one internal pair, so they spend no cross tags. The non-involution block has just one helper. The total spent is $ub/2+2tb$, divisible by three for $6\mid b$. At an index the parity of the remainder is $g(b-1)-u-2t\equiv0\pmod 2$ since $u=f-z$ and $g=1+z+2t$.
- **Four-point blocks.** Here $d=2$ and all $f$ points are unreserved. An involution block consists of two doubled fibres. A non-involution block uses five cross tags. The total spent is $b(z+f+5t)$, divisible by six for $12\mid b$. Modulo three the degree is $-g-2z-2f-4t\equiv0$ since $f\equiv1$ and $g=1+z+2t$.
- **First size outside the prime-power cases.** For $k=15$, embed $S_3$ in $A_5$ by letting each odd permutation of the first three letters also swap the last two. This smaller embedding works in place of the general doubled regular embedding. There are $5\cdot3=15$ double transpositions in $A_5$, so $g=60$, $z=15$, $t=22$, $d=7$, $u=f-15$. Take $f\equiv1\bmod 210$ large and $b$ divisible by both $210$ and $7^{15}14^u$. The number of tags remaining is
\[
 60\binom b2 -2378b-13ub/2.
\]
  It is a multiple of $105$. At each index the remaining degree is $60(b-1)-752-13u-14a_i$. Its residue modulo $14$ is $-812+u\equiv0$. These choices test the nonabelian and odd-block interfaces. They do not give an effective first order.
- **Trivial desired group.** Keep the auxiliary alternating groups. The centralizer is the entire symmetric group on $H$, with trivial centre since $h\ge3$. All the same tests apply.

## 3 · Can a concealed symmetry defeat the probability estimate?

**Repeated supports.** The proof needs unique supports only above path edges. Every planted clique contains a nonpath pair, even for $k=3$. This pair cannot recur in another planted clique. Every path tag is used before completion, so a later clique on the same support is impossible. Projection to the path edge recovers one matching on that support. The rest of the filling may repeat supports.

**An automorphism permuting entire clusters.** Even a cluster permutation can preserve most unions only if it fixes most clusters. For any displaced index two preserved unions through it would have preserved intersection equal to that cluster. This argument applies equally to permutations breaking a cluster across many others. It requires no definability of the clusters or $F$ from the unlabelled design.

**Cycles of dependencies.** Fix the proposed permutation first. Choose witnesses and the target filling indices from the deterministic point partition. The target can be a seed block if a point enters $F$ or the images lie in a common cluster. Otherwise it belongs to one other outer block. Each witness has at most one outgoing dependency, however many incoming ones occur. A three-cycle shows why discarding only one bipartition class without justification would be unsafe. The independent colour class has no internal dependencies. Conditioning on all outside coordinates fixes every target, even for arbitrarily many sources sharing it.

**Selection bias.** A witness is fixed before revealing any coordinates. Its preimage block depends on just two coordinates. The third cluster can be selected using just those two. Conditional on any values of the two, the coordinate at this selected, different cluster is uniform and independent. Of its $h$ possible point images at most $k$ are acceptable, even when the target has several points in one cluster. The product estimate holds conditional on the outside coordinates, uniformly in their values. No conditioning on the permutation actually being an automorphism is used in computing this bound.

**Few displaced clusters.** One conjugacy test per entirely preserved outer block suffices. A single other cluster determines the putative common translation. At an exceptional cluster its conjugacy orbit has at least two elements, by the double centralizer calculation. Sharing an index between outer blocks does not share a random coordinate, since the draws are per incidence.

**Small support and fixed points.** An earlier suggestion that the fixed points must be a subdesign is unsafe. On a single four-point block a transposition fixes two points while moving the other two. The bound in the paper instead follows from the pencil through one moved point. At $k=3$ the resulting upper bound is $(v-1)/2$, still strictly below the number of ordinary points for sufficiently large $m$.

**Uniformity of the union bound.** For large $m$, both $r-1$ and $r-\varepsilon m$ exceed $m/(2L)$. A common exponent in the two probabilistic cases is
\[
 \eta=\frac{\varepsilon}{6L^2}\min\{\log(h/k),\log 2\}>0 .
\]
The cost of considering every permutation is at most $\exp(v\log v)$ with fixed $h$ and $f$. No randomness of the outer Steiner design is used.

**Counting.** The stabilizer among the allowed relabellings may be smaller than the full diagonal $H$, since left translations need not commute with $G$. Intersect with $C^L$ before using orbit-stabilizer. Distinct labelled choices of filling are recoverable from a labelled design with its fixed partition. Dividing by $v!$ is valid even if some isomorphisms mix clusters. The probability statement is about this product distribution only.

## Remaining limits

No unresolved internal objection was identified. The most consequential outside checks are an independent reading of the vector encoding against the precise theorem used, followed by a separate reconstruction of the conditional probability bound. The [priority note](../claude/PRIORITY-BABAI-2.8.md) records search limits. Babai's wording is taken through Kantor. There is no priority certification, independent audit or public release here.

