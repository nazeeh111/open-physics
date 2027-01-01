"""Checks for pinning.tex using only Python 3.11+ standard libraries.

Exact SU(2) subgroup transport identities on a four-dimensional torus,
orders and tilts of an exactly integrated finite Wilson transfer,
finite replacement weights, and a gapless Gaussian control.
The finite examples do not test a continuum spectral gap.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product, combinations
from math import asinh, exp, fsum, log, sqrt, tanh
from pathlib import Path
from random import Random
import runpy

root=Path(__file__).resolve().parent

def need(value,why):
    if not value: raise ArithmeticError(why)

def close(x,y):
    need(abs(x-y)<=1e-11*max(1,abs(x),abs(y)),(x,y))

def geometry():
    tools=runpy.run_path(str(root/'gauge_channel.py'))
    mul,inv=tools['mul'],tools['inv']
    n,L=9,3
    axes=tuple(range(4))
    points=tuple(product(range(n),repeat=4))
    group=(-4,-3,-2,-1,1,2,3,4)
    rng=Random(2013291)
    X={(x,i):rng.choice(group) for x,i in product(points,axes)}
    def step(x,i,s=1):
        return x[:i]+((x[i]+s)%n,)+x[i+1:]
    def center(x):
        return tuple((L*((a+1)//L))%n for a in x)
    @cache
    def frame(x):
        c=center(x)
        z,y=1,c
        for i in axes:
            if x[i]==y[i]:continue
            if (x[i]-y[i])%n==1:
                z=mul(z,X[y,i])
                y=step(y,i)
            else:
                y=step(y,i,-1)
                z=mul(z,inv(X[y,i]))
        need(y==x,'endpoint')
        return z
    def face(T,x,i,j,s):
        a=mul(T[x,i],T[step(x,i,s),j])
        b=mul(T[x,j],T[step(x,j,s),i])
        return mul(a,inv(b))
    sites=tuple(x for x in points if center(x)==x)
    Y={}
    for c,i in product(sites,axes):
        z,x=1,c
        for _ in range(L):
            z=mul(z,X[x,i])
            x=step(x,i)
        Y[c,i]=z
    h,hat,Z={},{},{}
    crossings=0
    for x,i in X:
        y=step(x,i)
        hat[x,i]=mul(mul(frame(x),X[x,i]),inv(frame(y)))
        cross=center(x)!=center(y)
        h[x,i]=Y[center(x),i] if cross else 1
        crossings+=cross
        Z[x,i]=mul(hat[x,i],inv(h[x,i]))
        need(mul(Z[x,i],h[x,i])==hat[x,i],'inverse coordinate')
    for c,i in Y:
        need(Z[step(c,i),i]==1,'exact pin')
    for x in points:
        if center(x)==x:continue
        i=max(k for k in axes if center(x)[k]!=x[k])
        b=x if (x[i]-center(x)[i])%n!=1 else step(x,i,-1)
        need(hat[b,i]==1,'tree')
    different=0
    for x,(i,j) in product(points,combinations(axes,2)):
        a=face(X,x,i,j,1)
        b=face(hat,x,i,j,1)
        need(mul(mul(frame(x),a),inv(frame(x)))==b,'face conjugation')
        different+=a!=b
        c=center(x)
        double=c!=center(step(x,i)) and c!=center(step(x,j))
        need(face(h,x,i,j,1)==(face(Y,c,i,j,L) if double else 1),'background')
    need(different>10000,'noncommutativity')
    print('Quaternion SU(2) subgroup, fine sites',len(points),'coarse edges',
          len(Y),'crossings',crossings,'faces changed by conjugation',different)

def repair():
    # The two-spin weight from the directly integrated Wilson kernel.
    tools=runpy.run_path(str(root/'prediction.py'))
    G,_,count=tools['factor']()
    # Primitive integer Boltzmann exponent to base two.
    def cost(i,j):
        a=G[i][j]
        need(a==1<<(a.bit_length()-1),'integer power')
        return 5-a.bit_length()
    words=tuple(product(range(4),repeat=4))
    # One noisy pin at each variable. Compare all choices of boundary,
    # conditioning further on each possible exact value at index 0.
    event_count=0
    marginal={}
    for obs in product((0,3),repeat=4):
        def price(x,i):
            return cost(x[i],x[(i+1)%4])+2*(x[i]!=obs[i])
        def weight(x):
            return 1<<(24-sum(price(x,i) for i in range(4)))
        A={x:weight(x) for x in words}
        marginal[obs]=sum(A.values())
        for fixed in range(4):
            law={x:w for x,w in A.items() if x[0]==fixed}
            Z=sum(law.values())
            S=[0,1]
            # Minimum integral bound uses the whole product prior in
            # the numerator and a single trial in the denominator.
            trial=(fixed,*obs[1:])
            base=sum(price(trial,i) for i in range(4))
            bare=min(sum(price(x,i) for i in range(4)) for x in law)
            R=base+6  # cost - log2(prior mass of the trial)
            moment=0
            for x,w in law.items():
                inner=sum(price(x,i) for i in S)
                ring=sum(price(x,i) for i in (2,3))
                D=inner-2*ring-R
                need(D-inner-ring<=-base-6,'trial comparison')
                moment+=w*Q(2)**D
            need(moment<=Z and bare<=base,'moment')
            for end in range(4):
                sel={x:w for x,w in law.items() if x[-1]==end}
                mass=sum(sel.values())
                H=log(Z/mass,2)
                s=sum(w*sum(price(x,i) for i in S) for x,w in sel.items())/mass
                t=sum(w*sum(price(x,i) for i in range(4)) for x,w in sel.items())/mass
                need(3*(s-H)<=2*(t-H)+R+1e-12,'one event charge')
                event_count+=1
    print('Original Wilson transfer pairs',count,
          'finite trial and tilted-event comparisons',event_count)
    responses=[]
    for j,k in product((0,3),repeat=2):
        def Z(x,y):return marginal[x,j,y,k]
        odds=Q(Z(0,0)*Z(3,3),Z(0,3)*Z(3,0))
        responses.append(float(odds))
    need(min(responses)>1,'retained response')
    print('Conditional coarse odds at two intervening pins',
          [round(v,7) for v in responses])

def signs():
    # A frozen-site action with signed three-body interactions. Include
    # a strongly biased exterior at the last site and a nonlocal common
    # density on the first two. Sum over hidden variables exactly.
    locations=range(6)
    bits=tuple(product((0,1),repeat=6))
    def full(s,a,b):
        power=sum(int(s[i]==s[i+1]) for i in range(5))
        power+=2*(s[0]^s[2]^a)+(s[2]^b^s[3])+2*(a==b)+3*(b==s[5])
        power+=2*((s[1]^s[2])!=s[4])
        return 1<<power
    field={s:sum(full(s,a,b) for a,b in product(range(2),repeat=2)) for s in bits}
    switch=lambda s:tuple(1-i for i in s)
    # Site pairs are (0,1). H is even without the exterior bias.
    H={s:log(field[s]*field[switch(s)]) for s in bits}
    def increment(s,x,n):
        keep=tuple(s[i] if i<x and x-i<=n else 0 for i in locations)
        change=keep[:x]+(s[x],)+keep[x+1:]
        return H[change]-H[keep]
    def term(s,x,n):
        k=increment(s,x,n)
        if n>1:k-=increment(s,x,n-1)
        return k
    labels=tuple((x,n) for x in locations for n in range(1,max(2,x+1)))
    terms={(s,x,n):(term(s,x,n)+term(switch(s),x,n))/2
           for s in bits for x,n in labels}
    for s in bits:
        close(H[s]-H[(0,)*6],fsum(terms[s,x,n] for x,n in labels))
        for x,n in labels:
            close(terms[s,x,n],terms[switch(s),x,n])
            if n==1:continue
            def toggle(t,i):
                return t[:i]+(1-t[i],)+t[i+1:]
            cap=max(abs(H[t]+H[toggle(toggle(t,x),x-n)]-H[toggle(t,x)]-H[toggle(t,x-n)])
                    for t in bits)
            need(abs(terms[s,x,n])<=cap+1e-13,'mixed difference')
    # Independently exercise component exchange in a positive expansion.
    # No deterministic short wires here except inside the two-site test.
    pairs=((1,2),(3,4),(4,5),(0,2,3),(2,4,5),(1,3))
    def same(s,p):
        return all(s[i]==s[p[0]] for i in p)
    def weight(s,k):
        return (1+5*s[5])*(1+13*(s[0]==s[1]))*(k+1)
    disconnected=connected=0
    signed=0
    for mark in product((0,1),repeat=len(pairs)):
        seen={0,1}
        for _ in locations:
            for flag,edge in zip(mark,pairs):
                if flag and seen.intersection(edge):seen.update(edge)
        diff=total=0
        for s in bits:
            # Each even factor has unselected weight 1 and a
            # nonnegative selected term that can favor disagreement.
            w=weight(s,0)
            for i,(flag,edge) in enumerate(zip(mark,pairs)):
                if flag:w*=int(same(s,edge)==(i%2==0))*(i+2)
            total+=w
            diff+=w*(int(s[:2]==(1,1))-int(s[:2]==(0,0)))
        signed+=diff
        if 5 not in seen:
            need(diff==0,'component symmetry')
            disconnected+=total
        else: connected+=total
    need(0<abs(signed)<=connected and disconnected>0,'nontrivial component bound')
    print('Even increments',len(terms),'expansion selections',2**len(pairs),
          'observed difference',round(abs(signed)/(connected+disconnected),6),
          'connection bound',round(connected/(connected+disconnected),6))

def rare():
    # Positive densities, TV tiny before tilting, projective diameter large.
    for b in (8,20,55):
        p=2.**(-b)
        h,l=2.**(b//2),(1-p*2.**(b//2))/(1-p)
        mu=(p*h,(1-p)*l)
        nu=(p,1-p)
        F=(sqrt(l)/p,sqrt(h)/(1-p))
        def norm(t):return F[0]*t[0]/sum(a*f for a,f in zip(t,F))
        val=abs(norm(mu)-norm(nu))
        close(val,tanh(log(h/l)/4))
    need(abs(mu[0]-nu[0])<1e-8 and val>.999,'rare tilt obstruction')
    print('Rare two-point TV %.4g, after common weighting %.9f'%(abs(mu[0]-nu[0]),val))

def gaussian():
    # Exact infinite-line tridiagonal Schur complement at every third
    # site. The smaller root is the correlation per observed spacing.
    def rate(m,tau,L):
        z=2*asinh(m/2)
        # product trace over one period, evaluated by direct recurrence
        a,b,c,d=1.,0.,0.,1.
        for i in range(L):
            v=2+m*m+tau*(i==0)
            a,b,c,d=v*a-c,v*b-d,a,b
        t=a+d
        return 2/(t+sqrt(t*t-4)),exp(-L*z)
    pairs=[]
    for m in (.1,.003,1e-5):
        ratio,raw=rate(m,1,3)
        close(rate(m,0,3)[0],raw)
        need(ratio<.21,'pinned conditional rate')
        pairs.append((round(ratio,7),round(raw,7)))
    need(pairs[-1][1]>.9999,'gapless limit')
    print('Posterior and original correlations at one grid spacing',pairs)

if __name__=='__main__':
    geometry()
    repair()
    signs()
    rare()
    gaussian()
