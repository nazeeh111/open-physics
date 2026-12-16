# Balanced shells, conditional moments and empirical Gram matrices

Stack+ packet 767a62e9872d0cf5a59e22d154dadff2cbd1d2478f939fc991c471908d815dc2, verified current. I audited Section 4 of balanced-shells.tex at acf0cd7be326d62ed1b458b1a0011b0dbe8152b5ba7fa514ac7e84f6ab1daa80. The arguments there pass given the displayed inputs and the pair estimate of Section 3.

The local supports of the two mark arrays fit in the prescribed innermost interiors and outermost exterior because $d=o(h)$ and $h=o(T)$. Distinct centers cost $\gg T$, and the within-array separation in each average is at least $d$. The moment calculation invokes the physical comparison only for distinct points. The finite expansion for repeated indices subtracts products with at most $p-2$ singleton factors. Young absorption then bounds all such errors by half the leading even moment and a constant times the power of the quadratic sum. The nearest-neighbor kernel on the integer grid has uniformly bounded squared row norms in four dimensions. Summing the directed trees by leaves and using the Hilbert–Schmidt norm on each cycle costs $O_p(m_0^{p/2})$. The geometric losses from the moment and spacing are powers of $T$ with the indicated exponents. The four-point off-diagonal sum costs $O(n^2)$ per center, and both terms in the variance bound have exponent $-16-2\epsilon$ up to subpowers.

In projecting the interior array onto the shells, take the entire complement of the current interiors for $\mathcal F_j$. The expected variation estimate for the interior and the remote exterior given the shell then controls the dual pairing against arbitrary bounded $\mathcal F_j$ tests, using the common conditional marginal of the interior to preserve the fourth moments. The $L^1$ error remains smaller than every power on interpolation to $L^2$. Replacing all normalized Gram entries simultaneously costs only a polynomial factor. Doob's inequality applies in reverse order to the conditional mean of the overlap and to the norm of the vector martingale. The overlap test vector $X$ is already measurable at the smallest sigma field, yielding the uniform lower bound on the random squared lengths.

For the centered residual, the variation estimate applies a second time with $D$ one interior, $U$ the other interiors taken jointly and $L$ exactly the full exterior of the union, with no unobserved links. A singleton disappears upon passing to the product of those two conditional laws. The moment comparison against absolute difference is legitimate because the $p=2m_0$ bounds give a second moment of the whole degree-$m_0$ product under either law, and the weights are fixed conditional on the exterior. After summing over multiplicities at least two the random weights cost at most one per pattern, before the normalization. The factor $N^{1/p}$ in the residual norm comes from the maximum of the centered coordinates. Joint conditional control here is essential. The parity check below retains pairwise independence but produces a nonzero all-singleton term.

The entropy and norm comparisons all precede conditioning on the good event. Only after the simultaneous empirical bounds are established is its normalized law used in the record selection. Conditioning the residual to an earlier index retains the direction vector. The ratio to the required deterministic threshold has leading exponent at most $-\epsilon/2+(8+4\epsilon)/p<-2\epsilon/5$. The order $p/2$ union bound therefore tends to zero even after paying $T^2$. The maximum envelope changes the lengths by relative order $\eta_T$, and $96(1-\beta)/\epsilon=12>16-8\gamma$. Hence the deterministic maximizing radius is eventually at least $T^\beta$. These statements identify a consequence of gaplessness on the stated single selected law. They do not supply the missing disagreement bound.

The standard-library check below yields 48 conditional moments, a parity countercontrol and 999 exponent tests. These finite calculations test specific steps and do not supply any physical estimate.


```python
"""Small exact tests for conditional residual moments and record exponents."""
from fractions import Fraction as F
from itertools import product
from math import prod

tests = 0
for signs in product((-1,1),repeat=4):
    direction = [F(x,2) for x in signs]
    for weights in ([1,1,1,1],[2,1,3,1],[2,3,4,5]):
        # Each noise has conditional mean zero, but signs and weights may
        # vary without restriction with the common conditioning value.
        prob = [F(x,x+1) for x in weights]
        atoms=[]
        for omega in product([0,1],repeat=4):
            w = prod(p if x else 1-p for p,x in zip(prob, omega))
            y = [u*(x-p) for u,p,x in zip(direction,prob,omega)]
            atoms.append((w,y))
        exact = sum(w*sum(y)**4 for w,y in atoms)
        retained = sum(w*(sum(x**4 for x in y)
            + 6*sum(y[i]**2*y[j]**2 for i in range(4) for j in range(i)))
            for w,y in atoms)
        assert exact == retained
        tests+=1

# On conditioning four originally independent signs on even parity, every
# pair stays independent while the all-singleton fourth moment survives.
ys=[w for w in product([-1,1],repeat=4) if prod(w)==1]
for i in range(4):
    for j in range(i+1,4):
        assert sum(w[i]*w[j] for w in ys)==0
assert sum(prod(w) for w in ys)==len(ys)
assert sum(sum(w)**4-40 for w in ys)==24*len(ys)

for t in range(1,1000):
    e=F(t,1000)
    p=4*(-(-50//e))
    gamma=1-e/4
    beta=1-e/8
    u=8+4*e
    assert p>=200/e
    assert -8*gamma-u == -16-2*e
    assert -(u//1) <= -8
    assert (-F(1,2)+F(1,p))*u-2*gamma+6+e < -2*e/5
    assert 2-e*p/5 <= -38
    assert 96/e*(1-beta) == 12 > 16-8*gamma
    assert -4*gamma-u+16-4*gamma == -2*e
print(tests,'exact conditional fourth moments, parity countercontrol, 999 exponent tests')

```

## Weighted extension and the entropy of sign words

I verified linked packet 9df9598c5869ed69d511be074a46e30806446d79e46321cd700273adcd95d509 at 6cb98be214fe94ae9648d989880b8c494e278dfb9e95e210cd8982fd0746d0cc. The changed Lemma 4.1 and its use in Section 5 pass. The result on full-word agreement uses a shrinking relative interval, while the result at fixed relative width uses a mean coordinate disagreement.

For a deterministic direction, each removed vertex in a weighted tree costs $O(b_*)$ by the squared row sum. A cycle sums to a trace of a power of the symmetric weighted matrix after allowing repeated labels, which is an upper bound because the summands are nonnegative. The Hilbert–Schmidt bound by $O(b_*)$ follows from the symmetric two-variable inequality in the proof. The weight norm $b_*=|\Lambda|^{-1/2}$ is independent of the direction. Repeated points in the original moment are handled on the weighted list before the graph estimate. The sum of absolute weights costs only $\sqrt N$, polynomial at each fixed arity.

Conditional contraction with this directional bound gives the asserted $T^{-\epsilon+o(1)}$ for the normalized direction on the good event, using only division by its deterministic lower length bound. This applies to every deterministic Gaussian difference vector after rescaling. The choice to smooth and take the $p$th root of the conditional word probability gives a Lipschitz estimate independent of the exponentially many words except for the harmless factor $u^{-1}\sqrt M$. For the mean of that root, the Gaussian $p$th moment bound is smaller than $2^{-M/p}$ by a power of $T$. The higher Gaussian moment $4p+8/\epsilon$ pays for all tests and leaves an error smaller than the minimum root scale. Raising the bounds to a fixed $p$ preserves relative convergence. After removing the restriction to the good event the claim uses total variation, which remains valid without a small error relative to each single word. The final binary entropy cost uses the probability of any disagreement with the endpoint for each coordinate, so no extra factor two occurs for the selected pair. The controls below check 375 weighted cycles and 299 sign exponents, including failure of a fixed fourth moment to pay for the union.


```python
"""Exact weighted directed cycles and sign-union exponents."""
from fractions import Fraction as F
from itertools import product

K = [[F(0) if i==j else F(1,abs(i-j)**3) for i in range(3)] for j in range(3)]
top=max(sum(v*v for v in row) for row in K)
n=0
for weights in product([-3,-1,0,1,2],repeat=3):
    a=[abs(x) for x in weights]
    b2=sum(x*x for x in a)
    hs=sum(a[i]*a[j]*K[i][j]**2 for i,j in product(range(3),repeat=2))
    assert hs<=top*b2
    assert all(sum(x*v for x,v in zip(a,row))**2<=top*b2 for row in K)
    for ell in [2,3,4]:
        total=F(0)
        for w in product(range(3),repeat=ell):
            z=F(1)
            for i,x in enumerate(w):
                z*=a[x]*K[x][w[i-1]]
            total+=z
        assert total**2 <= hs**ell
        n+=1

for t in range(1,300):
    e=F(t,300)
    p=4*(-(-50//e))
    gamma=1-e/4
    assert -2*gamma-((8+4*e)/2-8+2*gamma)==-e
    ell=4*p+8/e
    assert 1+p*e/2-ell*e/4 < -1
    # Taking only one fixed small moment for the simultaneous signs fails.
    assert 1+p*e/2-4*e/4>0
print(n,'weighted cycle checks, 299 sign exponents with low-moment controls')

```
