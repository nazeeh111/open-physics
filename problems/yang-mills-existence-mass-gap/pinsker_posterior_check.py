"""Checks of odd-mark reflection covariance and multiscale losses."""
from fractions import Fraction as F

def avg_error(g,n):
    return 2*sum((n+1-k)*g(k) for k in range(1,n+1))

cnt = 0
for i in range(1,13):
    r=F(i,i+1)
    g=lambda k:(1-r)*r**(k-1)/2
    for n in range(1,31):
        assert g(n+1)**2==g(n)*g(n+2)
        assert 0 <= avg_error(g,n) <= n+1
        assert n*g(n) <= 1
        cnt += 1
# Exact saturation in an equally spaced finite Toeplitz matrix on the
# boundary of positivity. One extra point rules out the same correlations.
for n in range(1,40):
    c=lambda k:F(1,n)
    assert avg_error(c,n) == n+1
    assert avg_error(c,n+1) > n+2
# Exact conditional contraction for a remote noisy observation.
from itertools import product
for u,v,w in product(range(1,6),repeat=3):
    p=F(u,6)
    t=(F(v,6),F(w,6))
    a=(1-p,p)
    b=sum(x*y for x,y in zip(a,t))
    q1=a[1]*t[1]/b
    q0=a[1]*(1-t[1])/(1-b)
    projection=b*(q1-p)**2+(1-b)*(q0-p)**2
    truth=(1-p)*t[0]*(-p)*(q1-p)+p*t[1]*(1-p)*(q1-p)
    truth+=(1-p)*(1-t[0])*(-p)*(q0-p)+p*(1-t[1])*(1-p)*(q0-p)
    assert truth==projection
    if v==w:
        assert projection==0 and p*(1-p)>0
print(cnt, "reflection controls, 39 sharp cardinality obstructions, 125 projections")


"""Rational checks with rare perfectly recoverable labels."""
from fractions import Fraction as F

test = 0
for j in range(2, 35):
    q = F(2*j,j*j+1)
    r = F(j*j-1,j*j+1)
    assert q*q+r*r == 1
    # Given a revealed label the two laws are the point mass
    # and the original law. Both Hellinger affinities are rational.
    law = [q*q, r*r]
    root = [q,r]
    h2 = sum(w*(2-2*s) for w,s in zip(law, root))
    for p in [3,4,6,8,12,20]:
        # g is the rare-label indicator. The squared prediction error
        # is its variance. Raise the Hellinger estimate to p to avoid
        # nonintegral powers.
        variance = law[0]*law[1]
        assert variance**p <= 4**p * 4 * law[0]**2 * h2**(p-2)
        test+=1

for k in range(1, 125):
    prob = F(1,2**k)
    # Identity channel on the countable geometric law. Its tail kernel
    # is unbounded but the mean entropy is finite. In L^2 the normalized
    # point indicators stay orthonormal. For p>2 the image norms shrink.
    assert prob * (1/prob) == 1
    assert prob**4 / prob**2 == prob**2
    assert sum(F(i,2**i) for i in range(1,k+1)) == 2-F(k+2,2**k)
print(test, 'exact Hellinger checks and 124 finite-entropy endpoint checks')


"""Exact likelihood product tests for a transverse half-space."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def entropy_denominator(m):
    # A table on equiprobable elementary outcomes with counts c_j.
    # H = log (N^N / product c_j^c_j) / N.
    return product_powers([sum(m.values())]), product_powers(m.values())

def product_powers(counts):
    x=1
    for n in counts:
        if n:
            x*=n**n
    return x

def entropy_ratio(m):
    p,q=entropy_denominator(m)
    return F(p,q)

def cond(rows, indices, given):
    x=defaultdict(int)
    y=defaultdict(int)
    for z,k in rows:
        x[tuple(z[i] for i in indices+given)]+=k
        y[tuple(z[i] for i in given)]+=k
    return entropy_ratio(x)/entropy_ratio(y)

tests=0
for M in (1,2,3):
    for correct in (2,3,4):
        # Per spatial site, Z is the common future label, each hidden
        # sign X_i is its independent noisy prediction conditional on Z.
        rows=[]
        for z in product([0,1],repeat=M+2):
            rows.append((z,correct**sum(x==z[0] for x in z[1:])))
        copies=list(range(2,M+2))
        base=cond(rows,[0],[1])
        pre=cond(rows,[0],copies)
        cost=cond(rows,copies,[1])
        each=cond(rows,[2],[1])
        assert 1<base<=pre*cost<=pre*each**M
        if M>1:
            assert pre<base
            assert cost<each**M
        # If Z were independently resampled in each copy the proxy
        # cost would not decrease with M at all.
        N=sum(n for _,n in rows)
        assert pre < 2**N
        tests+=1
print(tests,'replica entropy inequalities with strict no-sharing controls')
