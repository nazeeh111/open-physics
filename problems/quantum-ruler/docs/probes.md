# Learning a finite spatial probe

A sharp momentum peak interrogates a whole crystal. Can we instead force a particular **local pattern of membership** in the global entangled groups? This chapter uses translation-averaged measurements to test an arbitrary stencil on one chain, with signed real weights chosen from the data. The positions need not be consecutive.

The test handles pure product decompositions with completely variable partitions. A factor can have arbitrarily many extra sites outside the stencil, including sites on other chains. The output lower-bounds the fraction of translated stencils where **one** factor satisfies all requested conditions simultaneously, averaged over translations and ensemble components, and over all sampled chains with their measurement weights. Spatial localization concerns the factor in the global decomposition. The reduced state of the stencil can be different.

## From a measured spectrum to a matrix

Fix a spin-half chain of period $N$ with positions $x_i$ in lattice units, or take the bulk limit. On the finite system require $2(\max x_i-\min x_i)<N$. Average uniformly over the translation $s$ and three orthogonal components $u$. Let $A=\sum_i a_i^2>0$. For a real probe $a$ define

$$
 L(a)=\frac{1}{3NA}\sum_{s,u}F_Q\left(\sum_i a_i S_{s+x_i}^u\right)
 = \frac{a^T M a}{A},\qquad M_{ij}=m_{|x_i-x_j|}.
$$

Fisher information is a quadratic form in its generator. Averaging the form over translations makes it circulant. Its Fourier values are exactly the normalized sine-plus-cosine densities of the [directional test](directions.md). Thus $m_d$ is the normalized reciprocal-period average of the component-mean density times $\cos(qd)$. A uniform transverse average with no aliases isolates the mean of the chain diagonal blocks of the Fisher matrix. In an array, average the same expression over chains with their normalized measurement weights. A claim about a named chain requires equivalence or separate resolution. Use one isolated chain, a correct transverse average, or supply an independent proof of the same matrix. A single transverse slice of a three-dimensional measurement usually cannot serve this purpose.

One input option is an interval for each $m_d$. A positive semidefinite nominal point with $0\le m_0\le1$ inside these bounds is a necessary sanity check, insufficient to establish physical realizability. The nominal point defaults to the interval midpoints. The code uses exact Schur complements with a zero-pivot test. For $c_d=\sum_{|x_i-x_j|=d} a_i a_j$, minimize $\sum_d c_d m_d/A$ by selecting the appropriate endpoint **once per distinct lag**. Summation is over ordered pairs.

Alternatively embed a [thermal spectrum](spectroscopy.md). The measure is the symmetrized component mean of total mass $1/4$. Multiply by $4\tanh^2(E/2k_BT)$ for the normalized Fisher density. The program uses two exact linear programs per lag for an outer interval. After choosing weights it solves one more program directly for $L(a)$. In each true cell the squared Fourier amplitude is $\sum_d c_d\cos(qd)$ and is nonnegative. Bound the sum below using all cosine intervals, clip to zero, then apply the positive thermal floor. A common response model constrains all the contributions. Either the box or the joint objective can provide the stronger certificate.

## A cap that depends on the weights

Write the intersection of one pure factor with the probe as $B$. Within $B$ sort the positive coefficients as $p_1\ge p_2\ge\ldots$ and the magnitudes of negative coefficients as $n_1\ge n_2\ge\ldots$ with zeros appended. Define

$$
 U(B)=2\sum_{i\in B} a_i^2+\left(\sum_{i\in B}|a_i|\right)^2+4\sum_j p_j n_j .
$$

Then the trace of the Fisher contribution from this intersection is at most $U(B)$. To see this, upper-bound the fourfold variance by the fourfold second moment. Its diagonal is $3\sum a_i^2$. For an unordered pair the cross term is $2a_i a_j(1-4f_{ij})$ where $f_{ij}$ is the singlet probability. For equal signs, drop the negative term. For opposite signs, upper-bound the cross term by

$$2|a_i a_j|+4|a_i a_j|\max(0,2f_{ij}-1).$$

The [spin-star inequality](directions.md) bounds the sum of the positive excesses incident on each site by one. On the bipartite graph of opposite signs these excesses form a substochastic matrix. Its weighted sum is bounded by $\sum_j p_j n_j$. For an elementary proof write each sorted magnitude as a sum of adjacent drops. The entries in a rectangle of the first $k$ rows and first $l$ columns have total at most $\min(k,l)$, achieved by the identity matching with zeros padded. Expanding the product of the two drop sums proves the bound. The same proof works for mixed intersections.

Convexity of the Fisher information and additivity of pure product variances let us sum these charges over the intersections at each translation. Merging two blocks can only increase the cap because the old matchings remain available. The unrestricted ceiling is $U(B_{\rm all})/(3A)$.

## A partition proof, including holes and anchors

A good block meets the minimum cardinality, minimum distance between extreme offsets, minimum run of consecutive lattice positions and inclusion of every named anchor. A null partition has no good block. For a nonempty mask $S$ define

$$
 V(S)=\max_{\substack{B\subseteq S,\ \min S\in B\\B\ \mathrm{not\ good}}}
       (U(B)+V(S\setminus B)),\qquad V(\varnothing)=0.
$$

Choosing the block containing the least remaining index visits every partition. The certificate contains a table and an attaining partition. The verifier checks all the inequalities $V(S)\ge U(B)+V(S\setminus B)$ and the sum at that partition, with integer arithmetic. The table is indexed by mask, with bit zero corresponding to the first listed location. The partition attains the combinatorial bound. A quantum state need not attain it.

Put $b=V(B_{\rm all})/(3A)$ and $a_*=U(B_{\rm all})/(3A)$. If the measured score has lower bound $l>b$ and $a_*>b$, every decomposition has translated good-window fraction at least $(l-b)/(a_*-b)$. Indeed every bad window contributes at most $b$ and the others contribute at most $a_*$ in the pure-ensemble upper bound. A measured lower bound above $a_*$ must trigger a calibration audit.

## Search with a provable error on its score

The [search](../quantum_ruler/window_probe.py) proposes integer vectors by power iteration from several seeds on midpoint and least-magnitude matrices, followed by refinement against an adverse corner. Any nonzero integer vector is a possible proposal. The final decision is checked without relying on the quality of the search.

For a second check define the best guaranteed box score $H=\sup_{a\ne0}\min_{M\text{ in the box}} a^TMa/A$. Any single matrix $T$ in the box, including a nonphysical corner, gives $H\le\lambda_{\max}(T)$. The checker tries an exact positive-semidefinite test on $t I-T$ for the adverse corner of the proposed vector. A fallback uses the matrix of smallest absolute entries in the intervals, its entrywise absolute values, and a positive vector $s$. Its maximum scaled row sum $\max_i\sum_j |T_{ij}|s_j/s_i$ bounds its spectral radius. These arguments certify the gap for the **box score**. They give no optimality guarantee on the excluded shape or on the fraction, which also depend on the weights.

The simultaneous intervals must cover the whole matrix used during the search. Such a guarantee remains valid after choosing the weights from those same data. A search over a family of separately estimated matrices needs joint coverage or independent confirmation. The test allows a learned model to propose patterns or vector weights while the verification uses only the proposed integers and measured bounds.

## Controls

### All marginal pairs separable

[Ten selected positions](../examples/window.json) span 18 lattice steps at stride two. Partition both parity subchains into groups of eight sites. Within a group, couple the four even and four odd internal positions into two maximal spins of length two, then couple those two spins to a singlet $G$. Let
$\rho=\lambda |G\rangle\langle G|+(1-\lambda)I/256$
with $\lambda=16/25$. This is a Gibbs state of a rank-one Hamiltonian proportional to $-|G\rangle\langle G|$. The full chain is a product over groups.

In the singlet the dot products are $1/4$ within one spin-two multiplet and $-6/16$ between multiplets. Dilution makes the minimum $-0.24$. All reduced pairs are rotation invariant and separable, including across groups. By the two eigenvalues of the mixture, its Fisher matrix equals that of the singlet multiplied by $\lambda^2/(\lambda+2(1-\lambda)/256)$. Thus before dilution the normalized same-site, opposite-sublattice and different same-sublattice coefficients are $1,-1/2,1/3$. At stride-two lag $j$ the two sites share a group for a fraction $\max(0,8-j)/8$ of translations.

Allow a radius $1/3000$ around every coefficient. For a factor intersecting the probe at most twice the cap is at most two. The equal-magnitude alternating vector guarantees 1.98260, below its ceiling. The chosen weights guarantee more than **2.02140912**, within $10^{-9}$ of the supremum of the guaranteed score. At least 0.8302% of translated probes meet a single factor at three or more selected sites, with span at least four steps. See [the full proof table](../reports/window.json).

### Incomplete ring data

[The second control](../examples/ring.json) is a ring of eight sites, with independent singlet dimers at 0.3 K and gap 1 meV. Writing $z=e^{-1/(k_BT)}$ in meV units, the true inelastic symmetrized mass at momentum $q$ including the discrete quadrature weight is $(1-\cos q)(1+z)/(32(1+3z))$. This follows from the singlet and three excited triplet populations. The elastic remainder is unseen. Seven detector rows allow gain error and spill. The joint score [bounds the shared adjacent fraction](../reports/ring.json) above 46.99%. The actual dimer decomposition has 50%.

Both examples are simulated. [Reference generator](../tools/cluster.py) · [Full-space and exhaustive partition tests](../tests/test_window_probe.py)

## Data entry

Use `qr-window/1` with `geometry` equal to `dephased-chain` and `state` equal to `spin-half-trace`. List two to twelve distinct increasing integer positions starting at zero, and a period greater than twice the largest offset or `bulk`. Select `count` of at least two, `span` and `run` of at least one, and a sorted list of `anchors` from the positions. A requested pattern has to be attainable in the listed stencil. Supply `moments` keyed by every distinct lag as decimal or fraction strings with optional `nominal` values, or a `spectrum` object with the same evidence class. The current implementation rejects inconsistent embedded spectra and directs the reader to analyze their measurement constraints separately.

```sh
python3 -S -m quantum_ruler analyze examples/window.json
python3 -S -m quantum_ruler verify examples/window.json reports/window.json
python3 -S -m quantum_ruler verify examples/ring.json reports/ring.json
```
