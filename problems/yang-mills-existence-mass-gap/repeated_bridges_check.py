"""Cyclic bridge and short-period controls with finite transfer matrices.

Kernels and all probabilities are exact Fractions. Entropies and the
Wilson character parametrization are checked in floating point.
"""
from fractions import Fraction as F
from itertools import product
from math import isclose, log, prod, tanh


def weight(theta, length, a, b):
    return (1 + (1 if a==b else -1)*theta**length)/2


def entropy(ps):
    return -sum(float(p)*log(float(p)) for p in ps if p)


def divergence(ps,qs):
    return sum(float(p)*log(float(p/q)) for p,q in zip(ps,qs) if p)


def close(x,y):
    assert isclose(float(x),float(y),rel_tol=1e-10,abs_tol=1e-11),(x,y)


def trial(theta,s,k):
    # This binary convolution is, for example, the holonomy transfer
    # of a two-dimensional Z/2 Wilson lattice. Its nonconstant eigenvalue
    # at transverse size d is tanh(beta)^d. Here theta is that eigenvalue.
    h=s//2
    levels=(0,1)
    pairs=list(product(levels,repeat=2))
    rows=list(product(levels,repeat=2*k))
    labels=list(product(levels,repeat=k))
    def K(l,a,b):
        return weight(theta,l,a,b)
    def W(l):
        return 1+theta**l
    def joint(a,b):
        return K(h,a,b)**2/W(s)
    def conditional(i,g):
        a,b=g
        return K(h//2,a,i)*K(h//2,i,b)/K(h,a,b)
    law={g:joint(*g) for g in pairs}
    assert sum(law.values())==1
    p={g:[conditional(i,g) for i in levels] for g in pairs}
    for a,b in pairs:
        assert sum(law[g]*p[g][a]*p[g][b] for g in pairs)==joint(a,b)
    wrong=sum(law[g]*p[g][0] for g in pairs)**2
    assert wrong!=joint(0,0)
    q=[sum(law[g]*prod(p[g][i] for i in row) for g in pairs) for row in rows]
    mu=[prod(K(h,row[j-1],b) for j,b in enumerate(row))/W(k*s) for row in rows]
    assert sum(q)==sum(mu)==1
    for j in range(2*k):
        for a,b in pairs:
            assert sum(v for v,r in zip(q,rows) if (r[j-1],r[j])==(a,b))==joint(a,b)
    one=2*log(2)-entropy(law.values())
    zero=log(2)-sum(float(law[g])*entropy(p[g]) for g in pairs)
    delta=log(float(W(h//2)/W(s)))
    lam=log(float(W(s)))
    assert lam-1e-12<=one<=zero+1e-12<=lam+3*delta+1e-11
    tc=2*k*log(2)-entropy(q)
    cost=divergence(q,mu)
    close(cost,tc-k*(one+lam)+log(float(W(k*s))))
    common=2*k*zero-tc
    assert common<=zero+(2*k-1)*(zero-one)+1e-11
    assert cost<=3*(2*k-1)*delta+1e-11
    # Each observed label is the midpoint of a separately filled arc.
    # Given the common pair, the alternating labels are iid.
    predict={g:[sum(p[g][a]*p[g][b]*conditional(i,(a,b)) for a,b in pairs)
                for i in levels] for g in pairs}
    messages=[sum(law[g]*prod(predict[g][a] for a in ls) for g in pairs) for ls in labels]
    assert sum(messages)==1
    shared=log(2)-sum(float(law[g])*entropy(predict[g]) for g in pairs)
    assert k*shared <= k*log(2)-entropy(messages)+common+1e-11
    joint_mid=[K(h//2,a,b)*K(s-h//2,a,b)/W(s) for a,b in pairs]
    mi=2*log(2)-entropy(joint_mid)
    assert mi<=shared+3*delta+1e-11
    return len(q)


tests=endpoint=0
for t,s,k in product((F(1,4),F(2,3),F(9,10),F(99,100)),(4,8,12),(2,3,4)):
    endpoint+=trial(t,s,k)
    tests+=1
for ratio in (F(1,2),F(2,3),F(4,5)):
    beta=log(float((1+ratio)/(1-ratio)))/2
    assert isclose(tanh(beta),float(ratio))
for d in range(3,9):
    # In two-dimensional finite Z/2 Wilson theory, summing all edge
    # defects with prescribed product gives this convolution directly.
    for ratio in (F(1,2),F(2,3),F(4,5)):
        for value in (1,-1):
            total=sum(prod((1+ratio*x)/2 for x in v)
                      for v in product((1,-1),repeat=d) if prod(v)==value)
            assert total==(1+value*ratio**d)/2

steps=0
for den in range(2,41):
    for num in range(1,den):
        t=F(num,den)
        while t>F(1,2):
            v=2*t-1
            assert 0<v<t and 2*t-v==1
            t=v
            steps+=1
        assert 0<t<=F(1,2)
print(tests,"binary transfer systems,",endpoint,"closed endpoint configurations,",
      36,"finite Wilson character comparisons,",steps,"chained period steps")
