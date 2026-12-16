# Overlapping strips, initial audit

Pass for Sections 1–3 of overlapping-strips.tex, verified packet 298a308ee70925be2f6edb1c0b72dfc616dcf08f6585e0c5083d561f3f3be14a at source 28b901c9dcf5904b8c14adf2eb4321651e008b9b5eacb3cc2a3f6f3d3617bb9b. I previously examined a related single-slice mechanism in the block dynamics work. The present positive-width strip construction and the controls below are separate.

1. Each slice-pair density integrates to one by gluing. The affinity estimate uses contraction of both normalized heat operators against √π of unit norm. Positivity gives the pointwise Cauchy inequality by approximating delta masses with normalized neighborhoods in the continuous kernel. With h defined as KL to Haar, I_v=S_v+S_{τ−v}−log W(τ)−2h, so the lower bound in (2.1) has the stated sign.
2. In the strip formula both gaps have the same length. Interchanging the consecutive strips exchanges just the two scalar gap kernels. No time reversal of the links inside a strip occurs. When concatenating the paired paths the density correction is m(x₀)m(x_q)/m_q(x₀,x_q), and g-bridges cancel from the relative entropy. This yields the negative mutual information and the remaining expectation 2q(S_g−S_{τ−ω}). The closing pair (x_{j+1}⁺,x_j⁻) is a separation-g pair in its short law. Each interval of length at most ω fits an arc of the cover. For q=1 the resulting law equals the original.
3. The largest ratio of consecutive subset products increases only if the two multiplicative ranges are disjoint. The new ratio is bounded by max(old,L_i a_i), uniformly bounded because L_i is at most logarithmic in b_i and a_i→0. The least divisor at least P/t places τ in the specified bounds and τ/a_N in 4ℕ. In the plateau diagonal the nested subsequence can attain the early-time lower limit while retaining the late-time eventual lower bound, by first fixing t and then choosing the two regulator indices. The intermediate three values are squeezed by monotonicity. With τ/P=1/q→0 the leading entropy term vanishes after normalization. The proof does not need a common minimizing subsequence for two different times.

The exact controls check 512 strip-pair masses for two nontrivial finite kernels, including a nonconstant Perron eigenvector. They verify normalization and the complete likelihood ratio and reject two wrong conventions, namely omitting the endpoint correction and reversing the internal orientation of the second strip. An additional 1,024 blocking lists check the subset-divisor bound.


```python
"""Exact finite strip endpoint law controls, including the correction term."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import defaultdict

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def power(a,n):
    y=a
    for _ in range(n-1):
        y=matmul(y,a)
    return y

def test(K,q,omega,g):
    u=omega+g
    tau=2*u
    A=power(K,omega)
    G=power(K,g)
    H=power(K,tau-omega)
    W=lambda t:sum(v[i] for i,v in enumerate(power(K,t)))
    Wlong=W(q*tau)
    S=list(product(range(2),repeat=2))
    m=[A[x][y]*H[y][x]/W(tau) for x,y in S]
    P=[[G[y][z]*A[z][a]*G[a][x]/H[y][x] for z,a in S] for x,y in S]
    assert sum(m)==1 and all(sum(row)==1 for row in P)
    assert all(m[i]*P[i][j]==m[j]*P[j][i] for i,j in product(range(4),repeat=2))
    B=power(P,q)
    marg=[defaultdict(int) for _ in range(2*q)]
    ns=pu=ms=0
    for v in product(range(4),repeat=2*q):
        pairs=list(zip(v,v[1:]+v[:1]))
        pm=prod(P[i][j] for i,j in pairs)
        p=m[v[q]]*pm/B[v[0]][v[q]]
        ns+=pm
        pu+=p
        base=prod(A[S[i][0]][S[i][1]]*G[S[i][1]][S[j][0]] for i,j in pairs)/Wlong
        ms+=base
        assert p/base==(Wlong*m[v[q]]/B[v[0]][v[q]]*
                         prod(G[S[j][1]][S[i][0]]/H[S[i][1]][S[i][0]] for i,j in pairs))
        if q==1:
            assert p==base
        for a,(i,j) in enumerate(pairs):
            marg[a][i,j]+=p
    assert pu==ms==1 and ns!=1
    assert all(tab[i,j]==m[i]*P[i][j] for tab in marg for i,j in product(range(4),repeat=2))
    assert any(m[i]*P[i][j]!=m[i]*P[i][S.index(S[j][::-1])]
               for i,j in product(range(4),repeat=2))
    return len(marg)*16

count=0
for K in ([[Q(3,4),Q(1,4)],[Q(1,4),Q(3,4)]],
          [[Q(9,10),Q(1,5)],[Q(1,5),Q(3,5)]]):
    for q,omega,g in ((1,2,2),(2,2,3),(2,4,2),(3,2,5)):
        count+=test(K,q,omega,g)
print("strip pair masses",count)
ct=0
for lengths in product((3,5,7,11),repeat=5):
    divisors={1}
    bound=Q(1)
    for u in lengths:
        bound=max(bound,Q(u,max(divisors)))
        divisors|={k*u for k in divisors}
    ordered=sorted(divisors)
    assert all(Q(y,x)<=bound for x,y in zip(ordered,ordered[1:]))
    ct+=1
print("blocking divisor tests",ct)

```
