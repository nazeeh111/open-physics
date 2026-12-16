# Independent review of the four closing holonomies

I verified Stack+ packet 1ec08b1dcb419409b01d7e1d074805d8d52fb4b6d171167f07973c8b42726bbb with --current and compared all three SHA-256 digests. The reviewed module is quartet.tex at 854657c9a2540f81d1b13ac333bf9e3a0faadabc3c4bc83eb9670510e07f2330. The counts evidence has digest 34d904ae592cc27e683c31a896baa3802e72fcc29f6e6753f939298daac9b336. I checked the new argument against the referenced kinetic, spatial and bridge estimates. My role in two earlier trial-state lemmas in the counts paper is separate from this review.

## Verdict

The sharp logarithmic estimate passes this bounded review. I found no necessary correction. The estimate holds with an additive error of order $N^3$ in the stated hot range $r\sqrt{1+b\beta}/\beta\le1$. It gives no extrapolation to times of order $\log L_{\rm physical}$ in physical units on the calibrated isotropic refinement.

## Lie-algebra integral, lines 41–143

For a compact reductive algebra the simple summands and center are orthogonal for an invariant inner product. The commutators are componentwise. Thus upper product boxes are legitimate, while the lower boxes can be shrunk by constants depending on the fixed number of ideals to ensure both the sum-of-squares restriction and the original ball restrictions.

In a dyadic shell of the largest variable $X$, the integration over the other variables before placing $X$ in the chamber is invariant. The Weyl density is the product of the squared positive roots because the orbit directions are real two-planes. In the positive chamber at least one simple root is at least $cR$. Cover by the finitely many choices for this root. Every positive root involving that node is at least as large. The resulting Levi algebra $\mathfrak k$ has one central direction. Write $q=\dim\mathfrak m$ for the removed real root directions. In rank one $q=2$, while a neighboring simple reflection in higher rank gives another removed positive root and $q\ge4$.

Invariance of the metric implies $[\mathfrak k,\mathfrak m]\subset\mathfrak m$. Hence $\pi_{\mathfrak k}[Y_i,Y_j]-[U_i,U_j]=\pi_{\mathfrak k}[V_i,V_j]$. Its squared norm costs at most $CR^2(\|V_i\|^2+\|V_j\|^2)$ on the shell. These errors are absorbed into the brackets with $X$. It is important to make this estimate **before** extending the $V_i$ to all of $\mathfrak m$. The density from the removed planes and the three Gaussian integrations then give $R^qR^{-3q}$. The integral in the remaining Cartan variables can be extended to the whole Cartan ball and the Weyl formula reversed for $\mathfrak k$ after integrating the $U_i$. Its four real central variables contribute at most $CR^4$. The residual logarithms from rank-one ideals in $\mathfrak k$ are harmless when $q\ge4$. In rank one the shell contribution is bounded and there are logarithmically many shells.

For $Q\gg P$, the shells beyond $2P$ in rank one have largest variable the fourth. The other three axial lengths are now at most $P$ instead of $O(R)$, gaining $(P/R)^3$. This prevents a spurious $\log Q$. Conversely disjoint dyadic shells of the first variable in rank one, with each other axial coordinate bounded by $cR$ and each transverse coordinate by $c/R$, have a uniform positive volume lower bound and uniformly small brackets. The fourth-variable restriction permits these shells for $Q\gtrsim P$. This accounts for exactly one logarithm per rank-one ideal.

## Group localization and the kernel, lines 145–253

For fixed $h$, the function $\chi([g,h])$ is the coefficient of the orthogonal conjugation representation on the vector $\rho(h)$ with the normalized Frobenius metric. Inversion symmetry treats the other argument. Each product of exponentials is positive definite separately. The autocorrelation of a nonnegative bump has both required properties, nonnegative values and positive definiteness. Averaging a coefficient projects onto invariant vectors. Thus subtracting its mean preserves positive definiteness, and multiplication by the autocorrelation preserves it too. This proves $\int f\eta\ge\int f\int\eta$. Applying this step to one variable at a time, with all other variables fixed, justifies localization uniformly even for nonsimply connected groups. Joint positive definiteness on the full product is unnecessary.

Inside the chart the inverse of the differential of the exponential is uniformly bounded. Factoring $\exp(\operatorname{ad}X)-1$ removes the potential loss at nearly commuting pairs. Scaling the three noncentral spatial logarithms by $M^{-1/2}$ and the fourth by $\sqrt M/L$ gives the Jacobian $(LM)^{-(D-z)}$ and a fixed commutator cost. The additional $\epsilon^{1/4}$ rescaling costs at most $\epsilon^{-(D-z)}\le\epsilon^{-D}$ and only decreases the first three cutoffs. For the lower set, keeping the fourth scaled coordinate of size at most $c\sqrt M$ yields $\|\operatorname{Ad}g-I\|\le CM/L$ because the center is unchanged under the adjoint action. This is the needed uniform bound even when the unscaled central part has fixed size.

For the walk concentration, bounded exponential moments of $\beta\|\rho(X)-I\|^2$ imply the centered one-dimensional subgaussian moment bound by the indicated Taylor estimate and Young inequality. Given the previous increments the next difference is a scalar functional of $\rho(X_i)-\mathbb E\rho(X)$ with norm bounded by the norms of the orthogonal prefix and contraction suffix. Iterating conditional expectations therefore gives variance proxy $Cj/\beta$. For $M_0=\mathbb E\rho(X)$, inversion symmetry gives a symmetric contraction and $\|I-M_0\|\le\operatorname{tr}(I-M_0)=O(1/\beta)$. Thus $\|I-M_0^j\|=O(j/\beta)$, absorbed by the fluctuation width for $j\le\beta$. Faithfulness compares matrix and group distances. Splitting the convolution at the nearest half-period, the triangle inequality forces one large displacement and the other half-density is bounded by $CL^D$. This also works for $r=2$. The one-step estimate follows directly.

## Spatial tree and uniformity, lines 255–319

With $y=r\delta\le1$ one has $r\le\beta$, $b r^2/\beta\le1$, $M\le\sqrt2 L$. The product-integral upper bound uses Hölder before the half-action reservation, and uses $M^2=1+rb$ at a cost at most $e^{Cn}$ by boundedness of $V$. Under the tree transformation every axis holonomy is its unassigned seam variable up to a common root conjugation. On the cover a loop of side $N$ in two coordinate directions bounds $N^2$ faces. Multiplying their transported holonomies cancels internal links, and the distance triangle inequality survives conjugation. The corresponding discrepancy along an axis is a product of $N$ conjugated one-edge discrepancies. Squaring and summing over the six pairs costs at most $CN^2$ times the original action. Thus one can take $\epsilon=c'N^{-2}\le1$. Its polynomial loss is absorbed into $C^n$.

The remaining half-action integrates the $n-1$ nonroot gauges with tree discrepancies and $2n-2$ spatial variables with the triangular plaquettes. This leaves three spatial holonomies and one closing holonomy. In the reverse inequality an initially perturbed link at distance $c/M$ has extra commutator with the common closing gauge bounded by $C(M/L)/M=C/L$, including when $L/M$ is unbounded. Endpoint perturbations of the other gauges contribute only $O(1/L)$. This is the hypothesis for the uniform kinetic bridge lower bound and Jensen estimate. The cost of the intervening spatial factors is $O(n)$ in the logarithm since $rb/M^2\le1$ and $br^2/\beta\le1$. Combining all factors gives
$$
 L^{(2n+1)D}M^{-(2n-2)D}(LM)^{-(D-z)}
    = L^{2nD+z}M^{-(2n-1)D+z}.
$$
The top-eigenvalue normalization changes the logarithm by at most $Cnr\delta\le Cn$.

Two independent limiting checks agree. For a torus group at $b=0$ the residual Fourier-flow dimension is $3n-(n-1)=2n+1$ per abelian direction, agreeing with the $L$ exponent at $M=1$. For $SU(2)$ at fixed $r\ge3$ and fixed positive $b/\beta<1/r^2$, the prior fixed-rectangle Maxwell asymptotic gives $\beta^{-(9rn-3)/2}\log\beta$ before normalizing the $3rn$ temporal kernels. Restoring the normalization adds $\beta^{9rn/2}$ up to constants. This leaves $\beta^{3/2}\log\beta$, as in the theorem.

## Finite controls

The following Python 3 checks, run independently, introduce 16,470 triangular plaquettes for sides 4 through 13, always with exactly one new variable. As an independent test of localization they enumerate a noncommuting finite group with a positive subgroup autocorrelation. For $S_3$ in the permutation representation each nonidentity commutator is a three-cycle, with normalized trace zero. Weight $1/2$ for a nontrivial spatial commutator and $1/3$ for a nontrivial mixed one gives the consecutive normalized integrals $4501/23328$, $5857/23328$, $1355/3888$, $43/81$, $1$. This tests the direction and iterative use of the positive-definite inequality, independently of Lie asymptotics.


```python
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import prod

def tree_test(N):
    sites=list(product(range(N),repeat=3))
    def shift(u,i):
        return tuple((v+(j==i))%N for j,v in enumerate(u))
    tree={(u,i) for u in sites for i in range(3)
          if all(t==0 for t in u[:i]) and u[i]!=N-1}
    axes={(tuple((N-1)*(j==i) for j in range(3)),i) for i in range(3)}
    n=N**3
    assert len(tree)==n-1 and tree.isdisjoint(axes)
    known=tree|axes
    count=0
    def add(u,i,j):
        nonlocal count
        links={(u,i),(u,j),(shift(u,i),j),(shift(u,j),i)}
        assert len(links-known)==1
        known.update(links)
        count+=1
    for y,z in product(range(N-1),range(N)): add((0,y,z),1,2)
    for z in range(N-1): add((0,N-1,z),1,2)
    for x,y,z in product(range(N-1),range(N),range(N)):
        for i in (1,2): add((x,y,z),0,i)
    for y in range(N-1): add((N-1,y,0),0,1)
    for y,z in product(range(N),range(N-1)):add((N-1,y,z),0,2)
    assert len(known)==3*n and count==2*n-2
    return count

print("triangular plaquettes",sum(tree_test(N) for N in range(4,14)))
G=tuple(permutations(range(3)))
def mul(g,h):return tuple(g[i] for i in h)
H={g for g in G if g[2]==2}
weights=[F(0) for _ in range(5)]
for U in product(G,repeat=4):
    w=prod(F(1) if mul(U[i],U[j])==mul(U[j],U[i])
           else F(1,2 if j<3 else 3)
           for i,j in combinations(range(4),2))
    for j in range(5):
        if set(U[:j])<=H: weights[j]+=w
av=[s/len(H)**j/len(G)**(4-j) for j,s in enumerate(weights)]
assert all(a<=b for a,b in zip(av,av[1:]))
print("successive normalized autocorrelation integrals",av)
```
