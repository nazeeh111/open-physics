"""Finite controls for slab entropy, repeated time rows and misplaced limits.
All transfer and parity tests use exact integer arithmetic.
"""
from collections import Counter
from itertools import product
from math import log, exp


def times(a,b):
    x,y,z,w=a
    r,s,t,u=b
    return (x*r+y*t,x*s+y*u,z*r+w*t,z*s+w*u)


def trace(a):
    return a[0]+a[3]


def power(a,k):
    out=(1,0,0,1)
    for _ in range(k):
        out=times(out,a)
    return out


def rows():
    ok=wrong=0
    for a,b,t,n in product(range(1,5),range(1,5),range(2,6),range(2,8)):
        T=(a+b,b,b,a+b)
        lam=a+2*b
        for r in range(t):
            P=n*t+r
            Z=trace(power(T,P))
            F=power(T,t)
            for q in range(4):
                num=power(T,r)
                product_hs=1
                for j in range(n):
                    weights=(q+1, j+2, 2+q*j, 1+j) if q else (1,1,1,1)
                    M=tuple(x*y for x,y in zip(F,weights))
                    num=times(num,M)
                    product_hs*=sum(x*x for x in M)
                # Varational bound prior to division by the original trace.
                assert trace(num)**2<=lam**(2*r)*product_hs
                # Subtracting one extra log W(P) is unjustified.
                if trace(num)**2 * Z > lam**(P+2*r)*product_hs:
                    wrong+=1
                ok+=1
    return ok,wrong


def entropy(counts):
    n=sum(counts.values())
    return sum((k/n)*log(n/k) for k in counts.values())


def parity():
    checks=0
    for n in range(1,12):
        # In the stationary parity example, the past differences at
        # the first time in the slab are the left ray of an iid sequence.
        past=Counter()
        with_bit=Counter()
        for y in product(range(2),repeat=n+1):
            p=tuple(a^b for a,b in zip(y,y[1:]))
            past[p]+=1
            with_bit[p,y[-1]]+=1
            assert (y[0]+sum(p))%2==y[-1]
            checks+=1
        assert all(k==2 for k in past.values())
        assert all(k==1 for k in with_bit.values())
        assert abs(entropy(with_bit)-entropy(past)-log(2))<1e-10
    return checks


def meter():
    # Spatially independent noisy copies of one frozen bit per column.
    # Every infinite temporal exterior recovers that bit. Its contribution
    # grows to log 2 as slab width grows and strictly exceeds width-one data.
    count=0
    for q in range(1,5):
        old=0
        for w in range(1,11):
            p=q/10
            # Entropy of a vector of w noisy observations of a hidden bit.
            H=sum(-x*log(x) for z in product(range(2),repeat=w)
                  for k in (sum(z),)
                  for x in ((p**k*(1-p)**(w-k)+(1-p)**k*p**(w-k))/2,))
            conditional=w*(-p*log(p)-(1-p)*log(1-p))
            info=H-conditional
            assert old<info<log(2)
            old=info
            count+=1
    return count


def order():
    tests=0
    for P in (100,200,400,800):
        # Evaluate log trace by log-sum-exp. The very large multiplicity
        # is rounded down, so this is within exp(-P^3) in normalized units.
        def density(u):
            light=log(sum(exp(-u*j/P) for j in range(P+1)))
            heavy=P**3-u*P**2.5
            return (max(light,heavy)+log(1+exp(-abs(light-heavy))))/P**3
        assert density(P)<1e-5
        for u in (1,2,3,4):
            assert density(u)>=1-u/P**.5-1e-10
            tests+=1
    return tests


if __name__=='__main__':
    a,b=rows()
    assert b>0
    print('Exact row bounds',a,'extra subtraction failures',b)
    print('Parity reconstructions',parity())
    print('Frozen column widths',meter())
    print('Thermal order checks',order())

def cycles():
    from fractions import Fraction as Q
    steps=((-1,0),(1,0),(0,-1),(0,1))
    inside=list(product(range(-1,2),repeat=2))
    region=set(product(range(-2,3),repeat=2))
    outside=set(product(range(-3,4),repeat=2))
    def comp(root,subset):
        S={root}
        front=[root]
        for u,v in front:
            for i,j in steps:
                w=(u+i,v+j)
                if w in subset and w not in S:
                    S.add(w)
                    front.append(w)
        return S
    count=holes=0
    for mask in range(2**len(inside)+len(inside)):
        if mask < 2**len(inside):
            bad={x for i,x in enumerate(inside) if mask & (1<<i)}
        else:
            bad=region-{inside[mask-2**len(inside)]}
        if (0,0) not in bad:
            continue
        c=comp((0,0),bad)
        outer=comp((-3,-3),outside-c)
        fill=outside-outer
        holes+=int(c!=fill)
        assert comp((0,0),fill)==fill
        endpoints=Counter()
        for u,v in fill:
            for i,j in steps:
                w=(u+i,v+j)
                if w in outer:
                    assert (u,v) in bad and w not in bad
                    for sign in (1,-1):
                        endpoints[2*u+i+sign*j,2*v+j-sign*i]+=1
        assert set(endpoints.values())=={2}
        count+=1
    z=Q(6,1000)
    assert 2*z**4*(5/(1-z)+z/(1-z)**2)<Q(1,4)
    assert holes>0
    return count,holes


if __name__=='__main__':
    print("Filled Peierls components",cycles())
