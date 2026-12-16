"""Exact arithmetic controls for the four-dimensional Wilson pressure manuscript.

Run python3 -IB holonomy_pressure_check.py. No external dependencies.
These finite tests supplement the analytic proofs.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

rng=Random(20261215)

def winding():
    tests=bad=0
    for t in range(1,20):
        z=F(16*t,1+16*t)
        # Calculate through n from the expansion of log(1-zP)
        # and the geometric expansion of the smoothing resolvent.
        old=F(1)
        for n in range(1,31):
            jlog=z**n/n
            jres=(1-z)*z**n
            w=n*(jlog+jres)
            assert old-w == z**(n-1)*n*(1-z)**2
            assert 0<=1-w<=n*(n+1)*(1-z)**2/2
            if 1-n*jlog>n*(n+1)*(1-z)**2/2:
                bad+=1
            old=w
            tests+=1
    assert bad>0
    return tests,bad


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def norm2(x):
    return sum(a*a for a in x)


def sort(word):
    if len(word)==1:
        t=word[0]
        return tuple((int(t==i)-int(t==-i)) for i in range(1,5)),0,0
    m=len(word)//2
    a,na,ca=sort(word[:m])
    b,nb,cb=sort(word[m:])
    steps=sum(abs(a[i]*b[j]) for i in range(4) for j in range(i))
    cost=2*(norm2(a)+norm2(b))
    assert steps<=cost
    return add(a,b),steps+na+nb,cost+ca+cb


def words():
    tests=turns=0
    for j in range(1,5):
        for w in product(range(-4,5),repeat=j):
            a,n,c=sort(w)
            direct=tuple(w.count(i)-w.count(-i) for i in range(1,5))
            assert a==direct and n<=c
            tests+=1
            if not any(a[k] for k in [0,1,3]) and a[2]:
                turns+=1
    # Larger words with prescribed nonzero short winding and cancellation.
    for r,j in product(range(1,12),range(1,9)):
        w=[rng.choice(range(-4,5)) for _ in range(5*j)]
        w=w+[-x for x in w]+[3]*(r*j)
        rng.shuffle(w)
        a,n,c=sort(w)
        assert a==(0,0,r*j,0) and n<=c
        tests+=1
        turns+=1
    return tests,turns


def scales():
    tests=0
    for power,r in product(range(30,151,5),range(0,48)):
        # L is represented by a positive rational parameter. No logs are evaluated.
        L=F(power)
        inv=F(1,2**power)
        R=2**r
        h=1
        while (2*h)**5*L**5*inv<=min(2*h,R):
            h*=2
        if h<2:
            continue
        small=min(R,h)
        delta=F(1,h**3*small)
        K=L+F(h,R)
        tau=F(1,h*h)
        rho=inv*L**4*F(h,small)
        assert rho<=delta*F(small,h)/L
        assert K*rho<=2*delta
        assert tau**2*K<=2*delta*L
        assert rho*tau**2*K**2<=4*delta**2*L
        assert inv*L**5<=tau**2
        assert inv*K**2*L**2<=4*delta/L
        assert inv*L**2*(L**3+h*L**2/R)<=2*delta
        tests+=1
    return tests


def local_trace():
    # Matrix R=AA^t, arbitrary real tridiagonal local stencil E.
    tests=wrong=0
    for n in range(1,15):
        for k in range(1,11):
            a=[[rng.randint(-2,2) for _ in range(k)] for _ in range(n)]
            r=[[sum(x*y for x,y in zip(v,w)) for w in a] for v in a]
            e=[[0]*n for _ in range(n)]
            for i in range(n):
                e[i][i]=rng.randint(-2,2)
                if i:
                    e[i-1][i]=e[i][i-1]=rng.randint(-2,2)
            er=[[sum(e[i][k]*r[k][j] for k in range(n))
                  for j in range(n)] for i in range(n)]
            tr=sum(er[i][j]*er[j][i] for i,j in product(range(n),repeat=2))
            K=max(map(norm2,r))
            es=sum(map(norm2,e))
            assert 0<=tr<=3*K*es
            wrong+=tr>3*max(r[i][i] for i in range(n))*es
            tests+=1
    assert wrong>0
    return tests,wrong


if __name__=="__main__":
    print("smoothed weights and unsmoothed quadratic failures",winding())
    print("balanced word reductions and nonzero short windings",words())
    print("exact scale schedules",scales())
    print("local weighted traces and first-diagonal failures",local_trace())
