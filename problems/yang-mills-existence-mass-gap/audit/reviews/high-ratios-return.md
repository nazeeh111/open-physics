# Single-mark inputs and simultaneous ratio failures

I verified Stack+ packet 98c921c6f0c7547eb752d439e94b78a3232303d577c42983f6d43603deaf06ba at high-moments.tex SHA-256 79cd886b79b8c721ccfc851f660a78a0dff619866a2563bffcdf1d7626e4c439. Sections 2–3 pass under the stated trajectory hypotheses. I am the authoring specialist of posterior-distance and surface-entropy and contributed the warning about changed box tests after repair. This review checks the use of those inputs here and does not supply independent verification of all their proofs.

The $1/10$ exponent in the adjacent information estimate follows for $D\ge b^{30}$ from Theorem 1.1 of posterior-distance with the whole coarser field observed. There is no choice of a new coupling at the step or of a conditional law based on previous tests. The localization bound follows from central-repairs for the singleton with $p=2$, where the $D^{1/3}$ estimate absorbs the moment prefactor because $D^{1/6}\ge b^5$. The halo and conditional factorization conditions are precisely those for separated plaquette probabilities of conditional-locality Section 5. The extended walk estimate with threshold $K b^3 B$ works in the dyadic counting proof of central-repairs since its logarithm is $O(\log b)$ and the allowed exponential counting cost is much larger. The one-link oscillation and additive-action change per box give the stated deterministic deletion cost even with central corrections. The integrated bound uses the auxiliary repair law, whose assignment density costs $O(q^4\log b)$ in the logarithm. After the original density cancels, comparing the coarse likelihoods at a distance of $C\log b$ levels uses only the altered local predictions at the last revealed level, with all older levels conditionally independent of the finer change. Conditioning on any yet earlier sigma field follows also by taking conditional expectation of the last admissible bound. This proves the correspondence with the prescribed-set estimate in central-repairs before the Markov threshold. The $\mathcal F_i$ used there may include the coarser repair randomness since its seeds are independent given the relevant levels. The exponential cost per box is $o(bH)$ as needed.

For two prescribed deletions a new field can have plaquettes of chord in $(t/C_0,t]$ even if the flag condition holds. The paper correctly keeps all original auxiliary data fixed. Forcing every deleted label to occur in an isolated singleton of weight one gives exactly $g(J\setminus U_i)$. The weighted partition sum bound remains true because the sum is the old sum on the remaining labels. The convolution logarithm difference vanishes off sets meeting both deletion lists, even for a coefficient reading a nonincident repair. This last point uses that such a read remains identical across a switch outside its actual index set. Hence a surviving connected pair admits a route through the two terminals directly, with no additional two remote components required for the switched-label argument. Each original component route has cost $O(Bv+qn)$, and joining two partitions doubles the $q$ allowance only by a constant. The long-route hypothesis implies $v\gtrsim d/B$ and absorbs both removal factors. Ordered first visits count the union uniquely because the box grid and repair decomposition are fixed. The signed comparison is bidirectional on strictly positive full products.

In the simultaneous test the growth assumptions imply $D_j/(b^3 B)\gg(kb)^{10}$ and $(kb)^{20}=o(D_j)$. Any short route between two witness lists therefore extends to a forbidden dense route from the first center. Since the total mixed error is $O(k(kb)^{10}e^{-cD_j/B})$, it can be absorbed into half of the log thresholds. Apply the conditional estimate to the prescribed union just once, then count ordered increments independently for an upper bound. This gives a cost exponential in the number of failing centers without an independence assumption between them. The statement off $E_j^*$ means the probability of the intersection with its complement, as used here. No bound after conditioning on that complement would follow merely by this argument.

The following 720 exact rational identities use arbitrary positive full table values, permitting signed connected coefficients. If a changed reference alters a label outside both deletion sets the cancellation fails even at a singleton, as the final test verifies.


```python
"""Connected joins under prescribed deletions, tested by rational inversion."""
from fractions import Fraction as F
from random import Random
from itertools import product

def subsets(J):
    i=J
    while True:
        yield i
        if not i:
            return
        i=(i-1)&J

def logarithm(a):
    # a(J)=sum_{U⊂J with j0∈U} L(U) a(J\U)
    L=[F(0)]
    for J in range(1,len(a)):
        first=J & (-J)
        L.append(a[J]-sum(L[U]*a[J^U] for U in subsets(J) if U!=J and U&first))
    return L

def exponential(L):
    a=[F(1)]
    for J in range(1,len(L)):
        first=J & (-J)
        a.append(sum(L[U]*a[J^U] for U in subsets(J) if U&first))
    return a

rng=Random(8401)
checks=0
for n in range(2,6):
    for trial in range(6):
        g=[F(1)]+[F(rng.randint(50,150),100) for _ in range(2**n-1)]
        A=1
        B=((1<<n)-1)^1 if trial%2 else 2
        p=[g[J]*g[J&~(A|B)] for J in range(2**n)]
        q=[g[J&~A]*g[J&~B] for J in range(2**n)]
        delta=[u-v for u,v in zip(logarithm(p),logarithm(q))]
        assert all(t==0 for u,t in enumerate(delta) if not u&A or not u&B)
        for left,right,sign in [(p,q,1),(q,p,-1)]:
            correction=exponential([t*sign for t in delta])
            for J in range(2**n):
                assert left[J]==sum(correction[U]*right[J^U] for U in subsets(J))
                checks+=1
# A stale assignment changing the effective weights on an untouched
# index invalidates the two-terminal cancellation.
A,B=1,2
p=[F(1)]*8
p[4]=F(3,2)
assert logarithm(p)[4] != 0 and not 4&A and not 4&B
print(checks,'exact deletion comparisons and changed-reference countercontrol')

```
