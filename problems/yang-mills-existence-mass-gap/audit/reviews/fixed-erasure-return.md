# Line-model probability threshold

I verified the current Stack+ packet bc82062b59f71fb23ebbd1a72f596e72d6ebc97506eca07db42130a0bb2adf89, fixed-shells.tex SHA-256 d0b44bb3b667f54fcecc1cd7053ebdf1d8ee61c5e68b179e11269efe612cdf10. Section 6 passes. The test distinguishes the two ranges of probability exponents in that model, with a positive lower bound at the critical exponent. This section supplies no identification of the line model with Wilson fields.

The rank-one contribution to the transition quadratic form is $|\sum\pi_n r_n f_n|^2/\bar r$. The site and bond reflection pairings are respectively conditional squares and products of nonnegative operators on perpendicular lines, with all parallel lines integrable by independence or included in the reflecting plane. The segment conditional independence follows since each intersecting line passes through the inner cube in an interval. The second coupled chain is independent of the first starting state since its next state uses only its own current label and the independent fresh random variables. The cutoff $N$ for its discrepancy makes the common refresh probability at least a constant times $p_t^{1/7}$ on all but probability $p_t/2$ of the mismatches. Thus the displayed recurrence yields the seventh-power mixing. Uniform summability of the conditional covariances on each line follows from this bound even when the centered one-site tests vary along the line. In the moment argument a partition with multiplicities $r_l\ge2$ gives total exponent $\sum_l(1+(r_l-2)/2)=p/2$. The conditional independence needed there holds after revealing earlier directions.

For the small common event in the longer intervals, stationarity bounds the probability of an indicator change by twice the probability of a departure from the upper set, which requires a refresh. The tail $\delta$ and the number $n$ of parallel lines give $n\delta$ of order $k^{-4}(\log k)^{-7}$, so it exceeds $k^{-K}$ eventually for $K>4$. The common line family is valid on every included shell, and summing the costs over disjoint sets of steps gives at most a constant over $\log^2 k$. No independence of adjacent shell events enters.

For the opposite bound the segments cover all inner data. All lines hitting the revealed cube meet the final shell on coordinates of absolute value at least $k$ along the line. Replacing the two outside endpoint kernels separately by the stationary law costs at most $O_\lambda(k^{-4})$ in joint total variation by the one-line bound and the number of lines. Replacing the resulting exterior marginal by its true one costs at most the same amount. The error relative to the admissible probability vanishes for $0<K<4$.

At $K=4$, conditioning on all endpoint restrictions preserves independence across segments, without assuming independence of the two endpoints of any one segment. On the retained set, the first refresh may propose one, after which the return probability at each remaining time is at least $\pi_1$ by positivity on the mean-zero subspace. This gives a fixed minorization jointly for the two conditionally independent outgoing labels. Simulated observations from the granted erasure pattern and the unerased segments can use independent randomness, including when a refresh returns to the original label. A nonconstant component in the product orthogonal decomposition loses all its squared norm whenever any one active variable is erased. The expected loss is thus at least $\delta_0$ times its squared norm. The conditional bounds $3u/4\le\mathbb P(A\mid G)\le3/5$ follow from the disagreement and discarded mass hypotheses, the upper endpoint using $u=1/2$. The squared error of any simulated exterior indicator gives precisely the conditional disagreement probability, with the asserted positive multiple uniform in $k$.

I tested the minorization exactly in finite models and computed the mean conditional variance directly by conditional probability tables for all 254 nonconstant binary events on three independent nonuniform coordinates. The lower bound is sharp for the six signed one-coordinate indicator tests. The code is also in work/trace-resume/fixed_erasure_audit.py.


```python
"""Checks of the line-model erasure and common-event arguments."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def matmul(P, R):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*R)] for row in P]


def minorization():
    checks = 0
    for d in (2, 3, 5):
        p = [Q(1,2**(7*n)) for n in range(d)]
        p = [q / sum(p) for q in p]
        r = [Q(1, 2**(n+1)) for n in range(d)]
        xi = [q*v / sum(w*u for w,u in zip(p,r)) for q,v in zip(p,r)]
        P = [[(1-r[i])*(i==j) + r[i]*xi[j] for j in range(d)]
             for i in range(d)]
        assert all(sum(row)==1 for row in P)
        assert all(p[i]*P[i][j] == p[j]*P[j][i]
                   for i,j in product(range(d), repeat=2))
        M = [[int(i==j) for i in range(d)] for j in range(d)]
        for t in range(1,14):
            M = matmul(P,M)
            for i in range(d):
                assert M[i][0] >= xi[0]*p[0]*(1-(1-r[i])**t)
                checks += 1
        for k in range(1,d):
            q = sum(p[k:])
            dep = sum(p[i]*P[i][j] for i in range(k,d) for j in range(k))
            assert 2*dep <= 2*q*r[k]
    return checks


def erasure():
    # Nonuniform segment bits and independent fixed-rate erasures.
    X = list(product((0,1), repeat=3))
    p = (Q(1,7),Q(3,5),Q(2,3))
    delta = Q(2,9)
    measure = {x: prod(v if b else 1-v for b,v in zip(x,p)) for x in X}
    groups = {}
    for mask in X:
        key = lambda x: tuple(u for u,v in zip(x,mask) if not v)
        cells = [[x for x in X if key(x) == y] for y in set(map(key,X))]
        groups[mask] = (delta**sum(mask)*(1-delta)**(3-sum(mask)),
                        [(c, sum(measure[x] for x in c)) for c in cells])
    sharp = 0
    for event in range(1,255):
        f = {x: (event >> j) & 1 for j,x in enumerate(X)}
        mu = sum(measure[x]*f[x] for x in X)
        err = mu - sum(w*sum(sum(measure[x]*f[x] for x in c)**2 / mass
                             for c,mass in cells) for w,cells in groups.values())
        assert err >= delta*mu*(1-mu)
        sharp += err == delta*mu*(1-mu)
    assert sharp == 6
    return sharp


print(minorization(),"minorization checks, 254 erasure tests,",erasure(),"sharp")

```
