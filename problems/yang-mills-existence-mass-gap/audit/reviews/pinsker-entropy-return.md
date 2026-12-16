# Independent audit of the entropy and compactness argument

Stack+ packet **540c8b4e834ccec927c318ab3446f17a2973d349ff56cfaaae2254e499de7332** verified in work/infrared-resume at SHA-256 **5a05f4e4b3382da8f79d517a5115f9472e4c5633ab521fbbfc150e9101f05529** of pinsker-bridge.md.

**Decision.** The entropy and compactness steps pass under the stated hypotheses. The transverse entropy condition is material. The argument does not make it redundant or establish a mass gap from the trajectory assumptions alone.

## Entropy steps

1. Standard Borel regular conditional probabilities give a countable relatively independent joining over any invariant factor, realized by a countably generated representative modulo null sets. One may use equivariant conditional measures simultaneously for the countable action. Finite quantizations of the copies of a bounded zero-entropy variable have zero entropy by pulling back along the coordinate factors. Finite joins cost at most the sum. Approximation of a finite partition in the generated sigma field by finite joins, with conditional entropy error per translate arbitrarily small, gives zero entropy for the countable join. The conditional iid law gives almost sure convergence of averages and hence the desired measurable variable in that join. Its law together with all translates agrees with the original conditional expectation process. This proves invariance of the Pinsker subspace under each factor projection. Since the projections are self-adjoint they commute. A factor's zero-entropy partitions are precisely the ambient zero-entropy partitions in that factor. In a joining, projection of an individual factor variable therefore agrees with projection in that factor.
2. In the finite-alphabet tail argument one may enlarge B to include the origin, so each chosen translate of the test partition is indexed inside the large cube. After first revealing the complement of all the translated interiors, the chain contribution of each interior is bounded below by exactly the difference in the proof. The first conditional entropy has no more conditioning than the entire exterior and the second has at least the local collar and its translated test partition. Monotone conditioning gives the strict positive margin if the conditional mutual information with the entire exterior fixed is positive. The contradiction shows $H(\beta\mid X_{D^c})=0$ because the partition is measurable in the whole field. For continuous alphabets use increasing finite cell quantizations simultaneously at all translates, not finite one-site quantizations with a boundary geometry that varies with the translation. The projection argument makes each conditional expectation a zero-entropy variable in the quantized process, hence exterior measurable there. The original exterior is closed in $L^2$. For the converse use $H(\beta_\Lambda)\le I(\mathcal T;X_{\Lambda+B})+|\Lambda|\epsilon$ where $H(\beta\mid X_B)<\epsilon$. This recovers equality of the two-sided tail and the full Pinsker factor from the stationary area bound.
3. Slicing into temporal layers shows zero transverse entropy implies zero entropy for the full action. With the separate reverse inclusion, the common projection preserves the unrestricted spatial slabs because each slab is invariant for the transverse subgroup. Time reflection normalizes the physical unit action and maps such a projected variable to the projection of its reflection. This use of commutation is on a single level. Time translations of the whole trajectory through finer mesh offsets are never needed.

## Posterior control and compactness

For a one-level $g$ the projected term lies in the same level's Pinsker factor. Thus $P g$ is measurable on $X_C$ and $P E[g\mid R]$ on the full Y level even for $R=Y_J$. This justifies testing against D although R need not itself be translation invariant. The total variation bound in the text has the correct exponent, since Hölder against the absolute difference of conditional laws gives power $3/4$ of the mean variation, and interpolation between $L^1$ and $L^4$ contributes another factor $1/3$ to the exponent. The assumptions on the posterior information at all sizes suffice. With support cardinality $C a_i^{-4}$, the factor $a_i^{-1/2}$ is at most exponential in $b_i$. The summable Gaussian in $b_i$ absorbs this and the fixed $L^4$ loss from level r.

At fixed r, a finite window has a bounded density given the exterior relative to its own marginal. Averaging over that exterior at fixed Pinsker variable preserves the bound. Alternatively use the bounded Radon–Nikodym density of the joint window and Pinsker law relative to the product of its marginals to avoid a choice of conditional version. Its squared integral is at most the density upper bound, so the resulting conditional expectation is Hilbert–Schmidt. The compact subset is taken at fixed r before any packing. The estimate for $P E[f_r\mid V_j]$ follows by applying $E[\cdot\mid V_j]$ to $Y_j-Y_r$ and using commutation. For fixed distinct times in the indicated nested time grids the reflection covariance is nonpositive once both translated slabs clear the buffer. This sign alone suffices for packing against the fixed norm lower bound. The stronger convergence to zero stated in the draft follows with $M=\lfloor n/k_j\rfloor$ using monotonicity and $k_j a_j\to0$. No uniform time continuity or interchange of the packing count and the level limit enters.

## A failure control for the transverse hypothesis

On $\mathbb Z^4$ let $B_x$ be independent uniform signs at spatial positions $x$. Set $X_{t,x}=B_x\eta_{t,x}$ with independent sign errors of probability $p\in(0,1/2)$. The law is reflection positive in time by conditioning on the B labels and using independence of the two halves. It also has uniformly bounded finite-window conditional densities for each fixed window. Each label is recovered by the time average on the exterior of any finite box. The two-sided tail is exactly the B factor, as the remaining noise has trivial conditional tail. The information in a cube about these labels is at most one bit per spatial column. They have zero entropy rate in four dimensions but one bit per spatial cell under transverse translations. Projection of $X_{0,0}$ onto the full Pinsker factor gives $(1-2p)B_0$, which is not measurable on the spatial slice at time zero. Thus the slab-preservation step would fail for this example without the transverse qualification. This example tests only that entropy implication. It is not a Wilson tower or a counterexample to the conditional theorem.

The script verifies the noncommutation on 11 noise levels and 99 Hilbert–Schmidt density calculations by exact arithmetic. The single-sample posterior entropy at $p=1/4$ is 0.8112781244591328 bits.

```python
"""Exact controls for projected information, closure and the transverse caveat."""
from fractions import Fraction as Q
from itertools import product
from math import comb,log

def h2(p):
    return -sum(float(q)*log(float(q),2) for q in (p,1-p) if q)

checks = 0
for k in range(1,12):
    p = Q(k,24)
    a = 1-2*p
    # B is a uniformly random sign, X_t=B times iid signs of mean a.
    # P is projection onto B and E is projection onto X_0.
    states = list(product((-1,1), repeat=2))
    prob = {(b,x): (1-p if b==x else p)/2 for b,x in states}
    X = {(b,x):x for b,x in states}
    B = {(b,x):b for b,x in states}
    def ip(y,z):
        return sum(prob[s]*y[s]*z[s] for s in states)
    def proj(y,f):
        return {s:ip(y,f)*f[s] for s in states}
    PX = proj(X,B)
    assert PX=={s:a*B[s] for s in states}
    EPX = proj(PX,X)
    PEX = proj(proj(X,X),B)
    assert EPX!=PEX
    assert ip(PX,PX)-ip(EPX,EPX)==a*a*(1-a*a)>0
    # The conditional density on n observed cells given B has square
    # integral against the *unconditional* window law at most two.
    for n in range(1,10):
        sq=Q()
        for j in range(n+1):
            plus = (1-p)**j * p**(n-j)
            minus = p**j * (1-p)**(n-j)
            sq += comb(n,j)*2*plus*plus/(plus+minus)
        assert 1 < sq < 2
        if n==1:
            assert sq==1+a*a
        checks+=1
# Replication only in time changes the entropy-per-four-volume to 1/n.
for n in (2,5,11,101,10001):
    hbits=n**3
    assert Q(hbits,n**4)==Q(1,n)
    assert Q(hbits,n**3)==1
# Quantizing a noisy identical label at many independent transverse sites
# leaves strictly positive conditional entropy per site after one sample.
assert 0<h2(Q(1,4))<1
print("finite noisy windows",checks,"noncommutation tests",11)
print("one-sample conditional entropy",h2(Q(1,4)),"bits")
print("time-replication controls",5)
```

## Linked article, December 14

The linked Stack+ packet **07a6beb1dec597f484738ce72f66090448e26636f6b74334400d87d9affc5116** verified at article SHA-256 **fb492549cb407cd4b7b8cc2ac1e790b583cac887a0c0e249ed48b194059aea45**. I checked the strengthened Theorem 1.1, Sections 2 through 4 including the Hellinger comparison and compactness under mere absolute continuity, and all controls in Section 5. They pass conditionally.

Against the sum of the two conditional measures, the absolute square of the test integral is bounded by twice the squared Hellinger distance times the second moment under that sum. The sum of conditional second moments has norm at most twice the squared test norm in the specified moment space. Taking conjugate exponents p/2 and p/(p−2) gives the coefficient 4 times 2 to the power 2/p in the squared estimate, strictly below 9. The one-step factor has exponent 1/2−1/p after square root, strictly positive. It absorbs both the exponentially large cardinality of the ball in fine links and the allowed norm losses. The local test is odd since membership requires both endpoints.

For the compactness claim, first truncating each input in the unit p-ball to magnitude at most M loses at most M raised to 1−p/2 in the output square norm's square root. For a nonnegative density k the tail in k has marginal integral at most one at almost every output, so its squared integral in the output variable after integrating over the input is controlled by its first power. Thus a bounded kernel and bounded inputs suffice for each fixed approximation tolerance. Total boundedness of the original image follows. At p=2 this argument has a real obstruction. A common countably valued label with probabilities 2 to the power −j for j ≥ 1 has mutual information 2 log 2 with itself, but conditioning on it is the identity on an infinite-dimensional square-integrable space.

The decimation test uses a fixed u before the entropy limit and only then optimizes u. The noisy-column example reproduces the discriminating control above. In the first spatial-copy tower the omitted fine time has a fair independent sign, hence costs at least log 2 even conditioning on the full coarse grid. In the second every fine subinterval lies in a single coarse time link and the corresponding rational rescaled offsets remain in the countable index set. Reading the nearest spatial copy costs a bounded number of fine steps. The graph of the observation in the tail has product mass zero, as claimed. The constant even mark also passes its stated hypotheses apart from oddness.

## Finite transverse entropy and rational normals

Stack+ packet **5169d4d10ebf23ee93aae94b312f05390c60e3e363035406892e5b85b2f782d3** verified against pinsker-tower.tex SHA-256 **8d30d3aefb097a5eae0cc73ce4fa9c683e76224a6e57261edd37b7f13d9d19d4**. Lemmas 2.3 and 2.4, Corollary 2.5, their use in the projection and reflection argument, and the revised Wilson scope pass. In particular the wording no longer requires the finite-slab preservation falsified by the noisy-column example.

The joining over the half-space has only transverse invariance. Conditioning on the shared half-space gives the common empirical mean limit. The number of copies and their common quantized partition are chosen first. The near-maximal partition for finite transverse entropy is chosen only afterwards. Its common shift into the shared half-space is approximated in the separate one-copy laws. The conditional entropy comparison for the resulting finite alphabets is uniform in the number of transverse translates by conditional subadditivity. Both variables that remain in the last entropy comparison live on the original copy. This permits summing the conditional entropies over time and removes any need for time invariance of the joining. A single future half-space suffices for the reflected sign after translating the local mark into it. The shifted projection is its projection there.

For a primitive integer normal v, the map z↦v·z from the lattice onto the integers admits an integral right inverse by Bézout. A basis of the kernel together with that right inverse is unimodular. Both indexing conventions have linear cube inclusions after translation, so the full Pinsker factor is unchanged. The transverse cylinder windows fit in a cube enlarged by a factor depending on the chosen basis. The finite area bound survives with that factor cubed. The proof only enters the half-space by a translation of positive normal component. It does not establish reflection positivity about an oblique plane. The distinction is necessary on periodic regulators.

The Wilson corollary now uses the area theorem for each fixed sufficiently fine level, then the two-level posterior bounds at arbitrary finite cardinality. It requires neither a lower bound on phase weight nor decay of a normalized thermal pressure. The local approximation sign is applied to the stated real odd representative. Matching that representative to a nonzero continuum component and estimating the remaining conditional covariances remain separate tasks.

Private attribution. The coherent Wilson specialist proposed the finite-entropy replacement of zero transverse entropy using a near-maximal partition translated deep into the shared half-space and the finite entropy inequalities above, as well as the noisy-column and countable-label controls. The block dynamics specialist checked the finite proof independently. The momentum dynamics specialist developed the tower projection proof and integrated this new argument, including the rational-normal extension. My assessment of the changed argument supplements independent checks by others.
