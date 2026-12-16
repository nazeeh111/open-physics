# Independent review of common information

Bounded Stack+ review of packet 9d631625d330dfa9c3a623f7ee4cd601466e1d4844316aaea213e9087ea9e1ab. Integrity and --current checks passed with an empty stale set. I checked all four SHA-256 digests. The artifact is common-information.tex, digest e056c813f7d0fe2e94d52b872ad640b8b02720688ece9216f934f7f855d193da.

## Verdict

The information bounds, conditional application and finite-window separation pass this review. I found no necessary correction. The application assumes the specified inherited estimates, and the separating examples concern other laws. None of the local information bounds determines a physical spectral edge.

## Independent mathematical checks

1. **Lie-algebra estimate, lines 214–247.** A half-maximal determinant basis places the whole set in the coordinate box of radius two by Cramer's rule. A right singular vector has sum of absolute coefficients at most $\sqrt d$, so both changes of basis together cost at most $d$. The normalized negative Killing form gives $\sum_j\|[u_i,v_j]\|^2=1$ and the transposed identity even for several simple summands. Taking products with the resulting weights counts every singular value exactly once. The weighted reciprocal square roots cost at most $d^{d/2}$ by row entropy. The exponent $d$ is sharp by taking two balls of radius $c\sqrt r$. A central abelian summand would invalidate the row sums, which explains the restriction and the separate abelian case.
2. **Product probabilities, lines 258–347.** The trace threshold has fixed feature dimension for a fixed representation. A small positive slack on the threshold includes boundary points in a finite sample. The polynomial packing bound follows from shattering-pattern counting and the union bound without absolute continuity of the product law. Conditional on the two small-diameter pieces the product structure survives. The selected reference pair defines a fixed gauge change throughout its class. In particular the restrictions $|ac|_*\le2t$ and $|vz|_*\le t$, together with success, imply the commutator bound $4t$. The bounded basis coefficients extend the bracket bound from the chosen rows to the full retained rectangle. Taking closures is legitimate by continuity in the small chart. One gets $t^d$ from the two logarithm sets and another $t^d$ from $c$ given $a$. Each class loses at most $4\zeta/\eta+(d+1)\zeta<\eta$ or the small-success bound. The losses average over the classes and only their Haar volumes add.
3. **Lower bounds, lines 349–433.** Vertex disjointness makes the triples jointly a forest with product Haar law. Projection of relative entropy against that law bounds the sum of all triple marginal entropies. For each $z$ one applies the binary estimate before integration, leaving a measurable bound expressed only through the probabilities of the fixed success events. No measurable selection of the auxiliary rectangles is necessary. For a finite mixture test the event of many successes outside the union of the component-specific high-coverage sets. Its probability under the mixture is at most $\eta/\theta$ and under the actual law at least $1-C(\log b)^{-3}-M2^K p_b^{(1-2\theta)K}$. This uses first moments under the mixture and independence only for the actual forest law. It works even when $\theta K<1$.
4. **Upper bounds, lines 443–655.** The product of the nonnegative increments becomes constant in all coded coordinates on their individual refinement cells, given the external variable. Integration therefore leaves normalized Haar on each specified cell independently of the external variable and of the other cells. The factorwise tails give an expected sum of depths of order $m$, which controls entropy by comparison to independent geometric laws. Counting weak compositions after Markov truncation avoids a $\log K$ loss and a factor $1/\varepsilon$ on the leading term. With the concentration indicators, the expected contribution from the bad-cell counts is at most $Cm(\log b)^{-3}$. The indicators are used only to bound entropy. The abelian compression keeps the joint law of $(A_i C_i)_i,Y$ before regenerating the independent Haar coordinates, justified by separate gauge rotations fixing the other links of each square.
5. **Blocked law, lines 665–781.** The incoming final-noise coupling is comparable to $b_j$ since $b_{j+1}-b_j=s_0\log L_j$. I compared conditional-locality.tex lines 1880–2010, mesoscopic-plaquettes.tex lines 537–574 and the locally available definitions of History, PathActions, Activities, Masks and Offstage. The linear clip bound and row, cubic and quartic budgets have the indicated logarithmic scale. The loop budget is bounded by $2H$ since the exponent is at most $1/J_j$. Also $b\log b\,(T^3+T^4)+2HT^2=o(1)$ because $H=b^{o(1)}$. On the small-link region the extra factor $1/\log b$ in the radius offsets the transported row norm bound. Taking the logarithm of the stated exponential-moment bound yields the clipped second moment $O((\log b)^2/b)$ per plaquette, enough for the tail at $t$. This checks the implication from the listed inputs. I did not rebuild the external Lean development.
6. **Influence and finite windows, lines 783–977.** A neighborhood configuration witnessing the concentration exists by averaging. Its gauge transform at either endpoint changes only the corresponding incident list of other links. The lists are disjoint on the indicated tori, giving the row-sum and spectral-radius lower bounds. For the moment example, the coordinate-reflected covariance at fixed $r$ is the product of a normal rank-one Gram matrix and a tangential covariance. Its mixture and the entrywise exponential kernel on Gaussian test exponentials are positive semidefinite. To pass this to the link law, keep the auxiliary variables in the reflection plane common to both tests. Open-side independent auxiliaries then integrate to the reflected conjugate pair of functions of the closed-half-space Gaussian data. For a reversed off-plane link the two active noises are inverted in reverse order, which preserves the conditional law by independence, identical distribution and inversion symmetry. The quadrature moments through $4R$ include every vertex covariance required by a permitted link window. The linear term of the far-separated conditional means is $u^\mathsf T B_l u$, and every $u_i$ is positive by the strictly positive Gaussian density and the jump on an open region of the other signs. Taylor expansion through the cubic term with remainder $O(l^{-4})$ justifies differencing. The coefficient of $c/l$ under the second difference at $2n,2n+2,2n+4$ is $c/[n(n+1)(n+2)]$, as required.

## Independent exact controls

The following Python 3 checks use the negative Killing form on two copies of $\mathfrak{su}(2)$ with unrelated rational orthogonal bases and test the determinant inequality on 45 examples. They also compare the reflected Gaussian kernels on 15 points using the three-node rule for $R=1$ and the continuous uniform measure. The positive semidefinite ranks are 9 and 15 respectively. The first six moments starting with degree zero agree, and the degree-six difference is $1/2800$.


```python
from fractions import Fraction as F
from math import prod, comb
from random import Random
rng=Random(2)
def frame():
    a=[rng.randrange(1,8) for _ in range(6)]
    return [[(i==j)-F(2*a[i]*a[j],sum(x*x for x in a)) for j in range(6)] for i in range(6)]
def bracket2(u,v):
    return sum((u[i]*v[j]-u[j]*v[i])**2 for k in (0,3)
               for i in range(k,k+3) for j in range(k,i))/2
for it in range(45):
    U,V=frame(),frame()
    B=[[bracket2(u,v) for v in V] for u in U]
    assert all(sum(row)==1 for row in B+list(zip(*B)))
    a,c=[[rng.randrange(1,22) for _ in range(6)] for _ in range(2)]
    peak=max(a[i]**2*c[j]**2*B[i][j] for i in range(6) for j in range(6))
    assert (prod(a)*prod(c))**2 <= (6*peak)**6
def moment(k):
    return (F(4,9)+F(5,9)*sum(comb(k,j)*F(3,5)**(j//2)
                                for j in range(0,k+1,2)))/2**k
assert all(moment(k)==F(1,k+1) for k in range(6))
assert moment(6)!=F(1,7)
def positive_rank(mom):
    points=[(t,z) for t in range(5) for z in range(3)]
    M=[[mom(t+s+abs(z-w)) for s,w in points] for t,z in points]
    rank=0
    while M:
        p=M[0][0]
        if not p:
            assert not any(M[0])
            M=[row[1:] for row in M[1:]]
            continue
        assert p>0
        rank+=1
        M=[[row[j]-row[0]*M[0][j]/p for j in range(1,len(M))]
           for row in M[1:]]
    return rank
print(positive_rank(moment),positive_rank(lambda k:F(1,k+1)), F(1,7)-moment(6))
```
