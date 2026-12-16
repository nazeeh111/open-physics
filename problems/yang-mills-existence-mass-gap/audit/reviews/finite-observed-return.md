# Independent review of the observed space and small spectral weights

The Stack+ packet **c03e84a0f5bc564e1e7f68ad4339def73c806e2616f1a0e6e1151dc30b3d9933** verified. The reviewed manuscript had SHA-256 **f3679f033d4b56ed4295260fbbb8426786ce01a71980d873eeb887b6e4edb2fa**.

**Decision.** The observed transfer, visibility and stretched-exponential claims pass. The statement concerns a nearest-neighbor lattice example and does not impose the physical stress identifications and charge actions of the continuum criterion. I found a sharper envelope comparison, described below, and sent it to the author for the next revision.

## Conditional law and reflection space

The holding and refreshing description implements a reversible kernel with strictly positive entries on every allowed state pair. The independent bit has positive conditional probabilities at each support node. The bond quotient $K(x,y)/\mu(y)$ is symmetric, and summing its product along a segment against the reference law gives the bridge kernel divided by the fixed endpoint mass. Thus normalization is finite even with arbitrarily small state probabilities. The product over lines leaves all non-neighbor interactions absent on the full spin space. Conditioning on a site reflection plane gives the squared norm of the conditional mean. For a bond reflection the two means pair with $K$, positive since the hold and rank-one label terms, the conditional inclusion and the sign transition are all nonnegative operators. The spatial lines on time slices have independent histories between slices.

The slice $L^2$ realization is an isometry on the reflection quotient because the positive and negative halves are conditionally independent given the full time-zero slice and related by reversibility. With strictly positive full supports the image may be smaller than the entire slice space. The image closure is the correct representation. Invariance under the one-step time shift and self-adjointness make the observed subspace reducing, so all spectral projections also preserve it. A finite product of centered factors has powers tending to zero by positivity and the fixed-space description. Cylinder approximation and contractivity give this on the entire centered product space, while in the reset model the uniform norm bound is $1/2$. A nonzero eigenvalue bound off the constants on that model is detected by the two-point function. Reflection negates $J_{01}$ and cancels the negative sign of the ordered difference pair. The reset-chain bit correlation tends to a strictly positive limit and the sign factor has $l$th root tending to $1/2$.

The discrete mixed tensor uses no more than four bits in each of six components per site, so the pinned $k>24M$ suffices. The moment comparison works also for unobserved time gaps because past labels affect the bits only through the independent amplitude assigned at the start of each constant-pair segment. Conditioned on refresh times and all labels, each segment with fewer than $k$ observations gives the same probability by the polynomial degree bound. Long sets of hidden labels and the two-sided stationary construction cause no residual dependence of these conditional probabilities on the signs.

## Exact visibility and rates

The spatial-line part of a row appears only at singleton times and integrates to zero. Along the two remaining time lines, odd numbers of sign differences have zero expectation, and in any even assignment the signs of the transverse differences multiply to one. Adjacent sign factors on each separated line contribute $-9\cdot 2^{-(d-2)}/16$, in particular $-9/64$ at spacing four. Thus every surviving term in the row has the same sign. Requiring one fixed line to have amplitude $1/2$ without a refresh pays one factor $\epsilon/2$ and $\eta^{4(2n-1)}$. Taking the root gives $3/256$. In the reset model all assigned bits cost at most $\delta^{2n}$, giving the stated upper bound. The two rows indeed use independent lines. Pairing the column counts $n-1$ and $n+1$ contributes $2n$ columns with the same spacing, so reflection Cauchy–Schwarz gives log-convexity and the root limit.

In the visible overlap, all surviving assignments apart from the all-positive-line term use fewer than $k$ bits on that line. The conditional moment result and independence of the future refresh pattern from the label at time zero then give zero overlap. Even for the all-positive assignment a refresh inside the span would split the degree. For the sole remaining event the conditional expectation of the label sign at zero given the pair at time two is $\lambda_j^2 f_j$ by stationarity and reversibility. Hence the coefficient is exactly the one in the paper. Although the label eigenvector need not be in the observed subspace, its nonzero pairing with $v$ forces a nonzero projection of $v$ at its eigenvalue. This projection lies in the observed space by reduction. Squaring the coefficient and dividing by $\pi_j$ gives the stated lower bound. The dyadic choice $2^j$ comparable to $(l+4)^{1/(1+\beta)}$ balances the two terms in the logarithm against $l^\alpha$.

The weak Poincaré estimate follows by comparing to the $r\pi$-weighted mean. For centered $g$, $\|Q_\eta g\|^2\le\|g\|^2-\langle g,(1-Q_\eta)g\rangle$ by nonnegativity, giving a recurrence with factor $1-u/2$ and additive term $2u\|g\|_\infty^2\pi(r<u)$. Summing gives the displayed coefficient four. The transverse sign and emission complements have centered norms at most $1/2$. For two fixed cylinder supports translated far apart, a common line must run along a direction attaining the largest displacement. Replacing each common line by the product of its two marginal segments changes the expectation by at most the one-line covariance bound after conditioning on the other lines. There are uniformly finitely many common lines. This proves the upper estimate with rate independent of the cylinders and allows constants depending on their supports. The finite truncation conclusion uses the smallest $r_N$ in the exact weighted variance, with equality on $f_N$.

## Strengthening by interlacing

Let $A(l)=\sum_j\pi_j\lambda_j^l$. In fact the upper bound for all fixed bounded cylinders is $C_{F,G} A(|z|_\infty)$, and the fixed word has a lower bound $c_v A(l)$. This comparison needs only decreasing $r_j\to0$ with $\lambda_j\ge3/4$ and tail probabilities $\sum_{k\ge j}\pi_k\le C\pi_j$. The lower bound is already implied by the displayed overlap since $\lambda_j^4\ge(3/4)^4$.

For the upper bound, split the label space into its odd and even parts under the sign flip. On the odd subspace each geometric indicator sign has eigenvalue $\lambda_j$ and cost at most $\pi_j\|f\|_\infty\|g\|_\infty$ in a bounded matrix element. On the even subspace the transition is diagonal $\lambda_j$ plus the positive rank-one operator $r\langle r,\cdot\rangle_\pi/(2\bar r)$. Its difference from identity is compact self-adjoint. A normalized nonconstant even eigenvector $u$ of eigenvalue $\mu$ satisfies $(\mu-\lambda_k)u_k=c r_k$ with $c\ne0$, since a single-coordinate eigenvector could not be orthogonal to $r$. There is at most one eigenvalue in each $(\lambda_j,\lambda_{j+1})$ by strict decrease of the secular sum $\sum_k\pi_k r_k^2/(\mu-\lambda_k)$. There are no other eigenvalues off constants by the diagonal lower bound, positivity and the exclusion of the endpoints. Each eigenspace is one-dimensional. Choose $u$ real. It has constant opposite signs on both sides of the cut, and has mean zero. Thus
\[
        \|u\|_{1,\pi}\le2\sqrt{\sum_{k\ge j+1}\pi_k}
                              \le C'\sqrt{\pi_{j+1}}.
\]
The product of the two matrix elements costs at most $C'^2\pi_{j+1}\|f\|_\infty\|g\|_\infty$. Sum against $\mu^l\le\lambda_{j+1}^l$. The orthogonal complement and the fixed offsets in the covariance estimate are absorbed using $\lambda_j\ge3/4$.

The author proposed using this refinement with dyadic quantiles of a prescribed probability measure on $[3/4,1)$ reaching one. The moment of that measure lies between $A(l)/2$ and $A(l)$ by monotonicity on the quantile intervals. After merging equal consecutive quantiles, the tail at each new index is at most twice its atom by the geometric choice before merging. For exact marker degree $k=M+1$, each site reads at most one bit on any given line since its transverse offset must be one of the distinct $\pm e_i$. If $k$ is odd one may square just the last component of the word. At full degree on the chosen line the mixed term of that square contains an independent centered singleton from another line. The remaining squared sign difference has conditional mean $3/2$ given the preceding sign and the last bit squares to itself. This gives the earlier sign formula through $k-1$ factors and a multiplier $3/2$ at the last.

The following controls passed 29 exact ordered-sign markers including odd orders, 66 finite radial interlacing and normalized tail checks, and 81 exact grouped-quantile moment comparisons. The interlacing roots in this script are numerical. The uniform estimates above follow from the analytic argument.

```python
"""Independent checks for exact marker order and the spectral envelope."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def signword(k):
    # State weights after the final sign in each time difference.
    # First marker at t=2. The next marker starts two sign steps
    # after the last sign of its predecessor.
    def step(a,b,n):
        return (1+F(a*b,2**n))/2
    mass = {-1:F(1,2),1:F(1,2)}
    for i in range(k):
        out = {-1:F(0),1:F(0)}
        for u,x,y in product((-1,1), repeat=3):
            power = 2 if (i==k-1 and k%2) else 1
            out[y] += mass[u]*step(u,x,2)*step(x,y,2)*(y-x)**power
        mass=out
    assert sum(mass.values()) == F(-9,64)**(k//2)*F(3,2)**(k%2)
    return sum(mass.values())


def interlace(n):
    # Deterministic geometric weights. Solve the secular equations
    # on the radial sector independent of the odd test states.
    pi=[2**(-j) for j in range(1,n+1)]
    pi=[p/sum(pi) for p in pi]
    rates=[2**(-j) for j in range(1,n+1)]
    lam=[1-x/2 for x in rates]
    rsum=sum(x*y for x,y in zip(pi,rates))
    def sec(x):
        return sum(t*r*r/(x-l) for t,r,l in zip(pi,rates,lam))/(2*rsum)-1
    for i in range(1,n):
        a,b=lam[i-1],lam[i]
        for _ in range(52):
            x=(a+b)/2
            if x in (a,b):
                break
            if sec(x)>0:
                a=x
            else:
                b=x
        x=(a+b)/2
        raw=[r/(x-l) for r,l in zip(rates,lam)]
        norm=sum(p*t*t for p,t in zip(pi,raw))**.5
        f=[t/norm for t in raw]
        assert abs(sum(p*t for p,t in zip(pi,f))) < 2e-9
        assert sum(p*abs(t) for p,t in zip(pi,f))**2 <= 4*sum(pi[i:])+1e-9
        rmean=sum(p*r*t for p,r,t in zip(pi,rates,f))/rsum
        image=[v-r*(v-rmean)/2 for r,v in zip(rates,f)]
        assert max(abs(u-x*t) for t,u in zip(f,image)) < 1e-8
    return n-1


def quantiles():
    # Use a finite discretization of a distribution with repeated
    # quantiles to distinguish the grouping rule at atoms.
    N=8
    vals=sorted(F(48+i//17,64) for i in range(2**N))
    grouped=Counter()
    for i in range(1,N+1):
        index=(2**N)-(2**(N-i))-1
        grouped[vals[index]]+=F(1,2**i)
    grouped[vals[-1]]+=F(1,2**N)
    assert len(grouped)<N+1
    for x in grouped:
        assert sum(p for u,p in grouped.items() if u>=x)<=2*grouped[x]
    for l in range(81):
        moment=sum(x**l for x in vals)/len(vals)
        a=sum(p*x**l for x,p in grouped.items())
        assert a/2<=moment<=a


if __name__=="__main__":
    for k in range(2,31):
        assert signword(k)
    print("29 sign markers including odd orders passed")
    print(sum(interlace(n) for n in range(2,13)),
          "interlacing roots and tail norms passed")
    quantiles()
    print("81 rational quantile-grouped moment bounds passed")

```

## Revised paper

I verified successor packet **5dbe5436917bb75218dd46723bcea2e51f5448d7e90466cb1ed92b49d9bee062**, manuscript SHA-256 **c5808bb7fcaffe395e0e8e36e622bc59566884d2a43175e308173c9e3183007c**. The envelope, exact $M+1$ indicator and grouped-quantile changes pass. At a site the four signed differences in $J_{01}$ have maximum magnitude two. Reaching eight requires all four bits to equal one and all signed differences to attain the same extremal value. The sign endpoints are disjoint at the stipulated spacing even when consecutive assignments use the same line. Strict positivity therefore gives a common $G_k>0$. The spatial bits lie on distinct lines, while the two independent temporal strings each contribute $p_i$. The no-refresh formula for $p_1-p_0$ is then exact for all $k$, and the visible overlap keeps the second line factor $p_1$ unchanged. This replaces the optional odd-order construction from my earlier note.

The radial eigenvector signs and $L^1$ estimate give the required coefficient bound for arbitrary rates as supplied. The quantile splitting uses the first half-interval for the upper bound only. Dropping it in the lower bound gives exactly one half of the dyadic sum. Merging equal quantiles keeps each tail at most twice its atom, and the absence of an endpoint atom implies infinitely many distinct quantile values tending to one. Restricting to $[3/4,1)$ before the split costs only the reciprocal of its fixed positive mass. These estimates are uniform in the separation.
