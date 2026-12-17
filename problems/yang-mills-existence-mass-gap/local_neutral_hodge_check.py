"""Small exact tests for two crossing kernels and the scalar character moment."""
from itertools import product
from fractions import Fraction as F
from random import Random


def mul(a,b):
    w,x,y,z=a
    t,p,q,r=b
    return (w*t-x*p-y*q-z*r,w*p+x*t+y*r-z*q,
            w*q+y*t+z*p-x*r,w*r+z*t+x*q-y*p)


def inv(a):
    return a[0],-a[1],-a[2],-a[3]


def ip(x,y):
    return sum(a*b for a,b in zip(x,y))


def action(x,z):
    return mul(mul(z,x),inv(z))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def cov(a,b,T):
    out=1
    for q,r,t in zip(a,b,T):
        out*=3+dot(q,action(r,t))
    return out


def positive_definite_test(K):
    M=[list(map(F,row)) for row in K]
    assert all(M[i][j]==M[j][i] for i,j in product(range(len(M)),repeat=2))
    for i,row in enumerate(M):
        assert row[i]>=0
        if not row[i]:
            assert all(not row[j] for j in range(i,len(M)))
            continue
        for j in range(i+1,len(M)):
            z=M[j][i]/row[i]
            M[j]=[x-z*y for x,y in zip(M[j],row)]


def main():
    rng=Random(44109)
    Q=[tuple(x*int(i==j) for i in range(4)) for j in range(4) for x in (1,-1)]
    pairs=list(product(Q,repeat=2))
    weights=[(4+ip(a,b))**2 for a,b in pairs]
    # Ordinary and traceless crossing channels.
    for traceless in (False,True):
        X=rng.sample(pairs,14)
        if traceless:
            X=[tuple((0,)+q[1:] for q in a) for a in X]
        mat=[[sum(w*cov(a,b,T) for T,w in zip(pairs,weights)) for a in X] for b in X]
        positive_definite_test(mat)
    # Two loop sites over two time slices, fixed connecting links.
    total=wrong=0
    for markers in (False,True):
        for j in range(5):
            T=rng.choice(pairs)
            u=rng.choice(Q[2:])
            val=bad=0
            for a,b in product(pairs,repeat=2):
                adj=4*a[0][0]**2-1
                w=(4+ip(*a))**2*(4+ip(*b))**2*cov(a,b,T)
                if markers:
                    w*=3+ip(u,action(u,a[0]))
                val+=adj*w
                bad+=adj*w*(4-adj)
            assert val>=0
            wrong+=bad<0
            total+=1
    assert wrong
    print('2 exact crossing kernels,',total,'character sums,',wrong,'wrong-weight controls')


if __name__=='__main__':
    main()
