"""Dyadic endpoint activation and smoothing budgets in the joint proof.

The integer coordinate t is a physical radius in units of 2^-N. Each
sampled shell is [t,2t]; the charged occurrence lies within 4t at its
inner radius. This proves the available smoothing measure on that full
shell. These synthetic lists check the extension step independently of
the analytic construction of the separated groups.
"""
from random import Random
from fractions import Fraction as F
from math import factorial


def need(v,c):
    if not v:
        raise ArithmeticError(c)


def profile(k,groups,t,center):
    counts=[0]*k
    for c,rows in groups:
        if abs(center-c)>t:
            continue
        for s,z,j in rows:
            if s<=t:
                counts[j]+=1
    need(all(p>=q for p,q in zip(counts,counts[1:])),'prefix')
    return next((j for j in range(1,k) if counts[j-1]>counts[j]),0)


def test(seed):
    # One endpoint at 0, by translation. Larger powers denote larger
    # physical radii. W=32 in base-two units and both choices are used.
    rng=Random(seed)
    k=rng.choice([2,3,3,3,4,5,9])
    groups=[]
    for i in range(1+rng.randrange(5)):
        center=1<<rng.randrange(10,135)
        rows=[]
        for t in sorted([rng.randrange(1,138) for _ in range(1+rng.randrange(2*k+1))]):
            s=1<<t
            z=center+rng.choice((-1,1))*s//2
            rows.append((s,z,len(rows)%k))
        groups.append((center,rows))
    x=1<<rng.randrange(0,120)
    h=1<<rng.randrange(65,190)
    if seed%12==0:
        x=1<<110
        h=1<<40
        groups.append((x,[(1<<20,x+(1<<19),0)]))
    d=max(h,min(max(abs(x-c),rows[0][0]) for c,rows in groups))
    G=1<<32
    paid=[0]*k
    active=adjusted=edges=0
    for u in range(40,198):
        t=1<<u
        # All tested radii are less than a quarter of the outer radius.
        a=profile(k,groups,t,0)
        shrink=rng.choice((2,4))
        inside=x <= (t>>shrink)
        interval=t>=G*d and t>=2*x
        if interval and not inside:
            need(2*x<=t<16*x,('endpoint switch',seed,u))
            edges+=1
        if not inside or interval or not a:
            continue
        active+=1
        for j in range(a):
            roots=[abs(x-z) for c,rows in groups for s,z,b in rows if b==j and s<=t and c<=t]
            need(roots and min(roots)<=3*t and d<=max(h,2*t),('activation',seed,a,j))
            need(1+F(j,2*k)-F(a,k)<=1,('deficit',k,a,j))
            if t>h//8:
                need(8*t>=d and t<G*d,('short interval',seed,u))
            else:
                # Charge the full shell [t,2t] when 2t<=h/8. The last
                # boundary is handled separately at a cost at most one.
                if 16*t<=h:
                    need(min(roots)<=4*t,'coverage')
                    paid[j]+=1
                    adjusted+=1
    for j in range(k):
        # The floor of log2(h/(2*distance)) is an exact lower bound
        # for the smoothing loss, summed over all occurrences of j.
        available=0
        for c,rows in groups:
            for s,z,b in rows:
                if b==j:
                    dist=abs(x-z)
                    if not dist:
                        available+=1000000
                    else:
                        available+=max(0,(h//(2*dist)).bit_length()-1)
        need(available>=paid[j],('no double charge',seed,j,available,paid[j]))
    need(edges<=4,'switch length')
    return k==3,active,adjusted,edges


def reflected():
    # q=2 is the worst threshold. N^(1/(N-1)) decreases for N>1.
    need(F(13,5)**3>4**2 and sum(F(1,factorial(i)) for i in range(5))>F(8,3),'constants')
    for j in range(501):
        a=F(j,1000)
        need(2*(1+2*a)>=(1+a)**2+1,('attenuation',j))
    print('endpoint comparison, N=4 and 501 attenuation points checked')


if __name__=='__main__':
    rows=[test(seed) for seed in range(600)]
    print('lists / k=3 / activated radii / paid deficits / switching radii',
          len(rows),*(sum(c) for c in zip(*rows)))
    need(all(sum(c)>0 for c in zip(*rows)), "coverage")
    reflected()
