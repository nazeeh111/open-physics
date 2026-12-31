"""Independent finite diagnostics for the article on graded meshes.

Run with Python 3.10 or later, without third-party dependencies. Every
certificate comparison is exact. Decimal logarithms are only used for
printing compact tables of the checked ratios.
"""
from collections import Counter
from fractions import Fraction as Q
from math import ceil, log, log2
from random import Random


def log_binary(x):
    return log2(x.numerator)-log2(x.denominator)


def graded(xs,rs,upper):
    assert len(xs)==len(rs)
    for k,(x,y) in enumerate(zip(xs,xs[1:])):
        assert 1000*max(rs[k:k+2]) <= y-x <= upper*min(rs[k:k+2])


def plane_bound(xs,rs,loads):
    """Upper bound on exp(sup|S|) for the entire complex plane.

    Each kernel is the mean log on a circle. On the boundary of one
    circle its own kernel is log r, and every other distance is between
    the two triangle bounds below. Apply the maximum principle on the
    outside and each interior disk. The signed mass is zero at infinity.
    """
    assert sum(loads)==0
    bound=Q(1)
    for j,(x,r) in enumerate(zip(xs,rs)):
        low=high=Q(1)
        for i,(y,power) in enumerate(zip(xs,loads)):
            if not power:
                continue
            if i==j:
                a=b=r
            else:
                a,b=abs(x-y)-r,abs(x-y)+r
                assert a>rs[i]
            low*=min(a**power,b**power)
            high*=max(a**power,b**power)
        bound=max(bound,high,1/low)
    return bound


def radial():
    for m in (4,8,16,32,64):
        xs=[Q(1,2**i) for i in range(m,-1,-1)]
        rs=[x/2048 for x in xs]
        graded(xs,rs,2048)
        target=[1]+[0]*(m-1)+[-1]
        def trial(prefix):
            changes=[v-u for u,v in zip([0]+prefix,prefix+[0])]
            rounded=[u+v for u,v in zip(changes,target)]
            assert sum(rounded)==0 and all(w%2==0 for w in rounded)
            at_zero=max(Q(2)**sum(changes[j]*(m-j) for j in range(m+1)),
                        Q(2)**sum(changes[j]*(j-m) for j in range(m+1)))
            return at_zero,plane_bound(xs,rs,changes)
        near_zero,near_plane=trial([1]*m)
        mix_zero,mix_plane=trial([(-1)**i for i in range(m)])
        assert near_zero==2**m and near_plane>=near_zero
        assert mix_zero==1 and mix_plane<2**21
        print('graded',m,'nearest lower at zero',m,
              'nearest plane upper',round(log_binary(near_plane),6),
              'alternating plane upper',round(log_binary(mix_plane),6))


def cantor(m):
    """Construct cells in integer units 3**(-m), from left to right."""
    out=[]
    def recur(q):
        if q==0:
            out.append((1,True))
            return
        recur(q-1)
        if q==1:
            out.append((1,False))
        else:
            side=[1]+[2*3**j for j in range(q-2)]
            assert sum(side)==3**(q-2)
            out.extend((x,False) for x in side+[3**(q-2)]+side[::-1])
        recur(q-1)
    recur(m)
    assert sum(s for s,_ in out)==3**m
    assert sum(leaf for _,leaf in out)==2**m
    assert len(out)==2**m+sum((2*q+1)*2**(m-q-1) for q in range(m))
    assert len(out)<=4*2**m
    return out


def cantor_checks():
    for m in (3,6,9,12):
        data=cantor(m)
        xs,rs=[],[]
        x=Q(-1,2)
        for s,leaf in data:
            width=Q(s,3**m)
            if leaf: assert width==Q(1,3**m)
            xs.append(x+width/2)
            rs.append(width/5000)
            x+=width
        assert x==Q(1,2)
        graded(xs,rs,10000)
        print('Cantor depth',m,'cells',len(data),'leaves',2**m)


def exchange_checks():
    # Direct exact Gram test of disjoint logarithmic exchanges.
    rng=Random(1953)
    for _ in range(3000):
        depth=rng.randrange(4,300)
        chosen=sorted(rng.choices(range(depth+1),k=2*rng.randrange(1,8)))
        coeff=Counter({depth:1,0:-1})
        covered=0
        for u,v in zip(chosen[::2],chosen[1::2]):
            coeff[u]+=1
            coeff[v]-=1
            covered+=v-u
        assert sum(coeff.values())==0
        energy=sum(a*b*min(x,y) for x,a in coeff.items() for y,b in coeff.items())
        assert energy==depth-covered
    print('min-kernel exchanges checked',3000)


def broad_receiver_checks():
    # The two-sided real projection bound and its available signed
    # quadratic slack, with exactly centered two-point disks. Log tests
    # here use products of squared distances and rational arithmetic.
    rng=Random(1983)
    for _ in range(2000):
        a,b=rng.randrange(1,20),rng.randrange(1,20)
        u,v=1000*a,1000*b
        x=u+rng.randrange(a*1000,a*10000)
        j,k=b,a
        assert j*u==k*v
        r=min(a,b)
        assert j*u*u >= 100000*(j+k)*r*r
        def pair(c,r):
            # Symmetric horizontal displacement, opposite imaginary
            # displacements kept below the declared radius.
            return ((x-c-r//2)**2+(r//2)**2)*((x-c+r//2)**2+(r//2)**2)
        # The smallest source modulus bound from its two real extremes.
        source=((x-r)*(x+r))**2
        assert pair(u,a)**j*pair(-v,b)**k <= source**(j+k)
    print('broad receivers checked',2000)


if __name__=='__main__':
    radial()
    cantor_checks()
    exchange_checks()
    broad_receiver_checks()
