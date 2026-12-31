"""Independent integer checks of the two weighted-list arguments. Python 3.12, standard library."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import Counter
from random import Random

def require(ok,*detail):
    if not ok: raise ArithmeticError(detail)

def deficits(m,h):
    """m in decreasing scale order, h large sites. Carry counts without expanding occurrences."""
    T=sum(m);r=len(m)
    alpha=min(T,2*r)
    q=[];seen=0
    for i,u in enumerate(m):
        if i<h:
            # Prefix sums, counting signs + | + - | + - | ...
            before=0 if not seen else 2-seen%2
            seen+=u
            q.append(2-seen%2-before)
        else:
            q.append(-(u%2))
    need=1-sum(q)
    require(need>=0 and need%2==0,m,h)
    for j,u in enumerate(m):
        limit=u if j<h else (u*alpha)//T
        inc=2*min(need//2,(limit-q[j])//2)
        require(inc>=0)
        need-=inc
        q[j]+=inc
    require(not need and sum(q)==1 and sum(max(0,d) for d in q)<=r)
    prefix=0
    for i,(u,d) in enumerate(zip(m,q)):
        require(-u<=d<=u and (u-d)%2==0)
        prefix+=d
        if i<h:
            # Every sorted prefix gets at least one. Summation by parts gives the product inequality.
            require(prefix>=1)
        else:
            require(d*T<=alpha*u)
    return q

def parity_checks():
    count=0
    for T in range(1,14,2):
        for cuts in product([0,1],repeat=T-1):
            marks=[0]+[i+1 for i,b in enumerate(cuts) if b]+[T]
            m=[b-a for a,b in zip(marks,marks[1:])]
            for h in range(len(m)+1):
                deficits(m,h);count+=1
    rng=Random(2301)
    for _ in range(9000):
        m=[1+rng.getrandbits(rng.randrange(320)) for _ in range(rng.randrange(1,56))]
        m[0]+=1-sum(m)%2
        deficits(m,rng.randrange(len(m)+1));count+=1
    print('deficit checks',count,flush=True)
    caps=0
    for T in range(1,151,2):
        s=(T-1)//2
        for h in range(0,T+1):
            for q in range(max(0,s-(T-h)),min(s,h)+1):
                q0=min(q,h//2)
                require(0<=s-q0<=T-h and 2*q0<=h and 2*q+h<=2*T)
                caps+=1
    print('cap counts',caps,flush=True)

# Log enclosures with exact interval arithmetic in units 2^-128.
B=1<<128
def ceil(n,d): return -((-n)//d)
def log_unit(n,d):
    require(d<=n<=2*d and d>0)
    # log(n/d)=2 atanh((n-d)/(n+d)). Tail from power 95 is below one scaled unit.
    require(18*B<8*95*3**95)
    a=n-d;b=n+d
    p=B*a//b;q=ceil(B*a,b)
    ll=0;uu=1
    for j in range(1,95,2):
        ll+=2*p//j
        uu+=ceil(2*q,j)
        p=p*a*a//(b*b)
        q=ceil(q*a*a,b*b)
    return ll,uu

L2=log_unit(2,1)
def plus(*terms):return sum(t[0] for t in terms),sum(t[1] for t in terms)
def times(m,t):return (m*t[0],m*t[1]) if m>=0 else (m*t[1],m*t[0])
def interval(x):
    y=B*F(x)
    return y.numerator//y.denominator,ceil(y.numerator,y.denominator)
@lru_cache(None)
def logarithm(x):
    n=x.numerator;d=x.denominator
    require(n>0)
    e=n.bit_length()-d.bit_length()
    n<<=max(0,-e);d<<=max(0,e)
    if n<d: n*=2;e-=1
    return plus(log_unit(n,d),times(e,L2))

@lru_cache(None)
def lognorm(p,weighted):
    """Complete rational critical-point brackets for real roots, with a common 2^-92 endpoint grid."""
    # p sorted tuple ((root,count),...), positive counts
    n=sum(m for a,m in p)
    if n==0:return (0,0)
    left,right=(F(0),F(2*n)) if weighted else (F(-1),F(1))
    # Coordinate grid chosen to include every finite root and both test endpoints.
    from math import lcm,prod
    S=(1<<92)*lcm(*(a.denominator for a,_ in p))
    X,Y=int(S*left),int(S*right)
    roots=[int(S*a) for a,_ in p]
    require(len(roots)==len(set(roots)))
    def deriv(x):
        d=[x-z for z in roots]
        den=prod(d)
        require(den!=0)
        num=S*sum(m*(den//d[i]) for i,(_,m) in enumerate(p))
        if weighted:num-=den
        return num if den>0 else -num
    candidates=[(X,X),(Y,Y)]
    cuts=sorted({X,Y}|{z for z in roots if X<z<Y})
    for a,b in zip(cuts,cuts[1:]):
        if a not in roots and deriv(a)<=0:continue
        if b not in roots and deriv(b)>=0:continue
        while b-a>1:
            u=(a+b)//2;g=deriv(u)
            if g==0:a=b=u
            elif g>0:a=u
            else:b=u
        candidates.append((a,b))
    lo=[];hi=[]
    for a,b in candidates:
        for u in {a,b}:
            if u in roots: continue
            v=interval(F(-u,S)) if weighted else (0,0)
            val=plus(v,*(times(m,logarithm(F(abs(u-z),S))) for z,(_,m) in zip(roots,p)))
            lo.append(val[0])
        if a==b and a in roots:continue
        v=interval(F(-a,S)) if weighted else (0,0)
        val=plus(v,*(times(m,logarithm(F(max(abs(a-z),abs(b-z)),S))) for z,(_,m) in zip(roots,p)))
        hi.append(val[1])
    require(lo and hi and max(lo)<=max(hi))
    return max(lo),max(hi)

def norm(roots,counts,weighted):
    p=Counter()
    for z,m in zip(roots,counts):
        if m:p[F(z)]+=m
    return lognorm(tuple(sorted(p.items())),weighted)

def profile(A,D):
    j=len(A);k=len(D);T=j+k
    def pair(X,Y):
        return plus(norm(A,X,True),norm(D,Y,True))
    den=pair([1]*j,[1]*k);c=[]
    for u in product([0,2],repeat=T):
        if sum(u)==T-1:
            c.append(plus(L2,pair(u[:j],u[j:]),times(-1,den)))
    return min(t[0] for t in c),min(t[1] for t in c)

def realize(A,D,n):
    A=list(map(F,A));D=list(map(F,D))
    T=len(A)+len(D)
    require(T%2 and n%2==0 and n*B>=100*T*T*logarithm(2*n)[1])
    initial=profile(A,D)
    def cap(a):
        return a if abs(2*a)<=n else F(n//2 if a>0 else -n//2)
    A=list(map(cap,A));D=list(map(cap,D))
    j=len(A);k=len(D)
    scaled=profile(A,D)
    eta=F(4*T,n)
    caploss=times(2*T,logarithm((1+eta)/(1-eta)))
    require(initial[1]<=scaled[0]+caploss[0])
    # Bracket the implicit center and use its dyadic floor for this finite example.
    H=1<<76
    goal=plus(times(j-k,logarithm(2*n)),norm(D,[1]*k,True),times(-1,norm(A,[1]*j,True)))
    l,h=-H,H
    while h-l>1:
        mid=(l+h)//2
        t=times(n-T,logarithm(F(H+mid,H-mid)))
        if t[1]<goal[0]:l=mid
        elif t[0]>goal[1]:h=mid
        else:raise ArithmeticError(('center undecided',A,D,n,mid))
    c=F(l,H)
    pos=[(a-2*n)/(a+2*n) for a in A]+[(2*n-b)/(2*n+b) for b in D]+[c]
    # Discard common leading coefficients. Every choice of the central count is forced.
    full=times(-2,norm(pos,[1]*T+[n-T],False))
    scores=[]
    for Fcounts in product([0,1],repeat=T):
        r=sum(Fcounts[:j]);s=k-sum(Fcounts[j:])
        d=T-2*r-2*s
        if d<0:continue
        f=list(Fcounts)+[n//2-sum(Fcounts)]
        g=[u-v for u,v in zip([1]*T+[n-T],f)]
        require(2*f[-1]-(n-T)==j-k-2*r+2*s and min(g+f)>=0)
        t=plus(full,times(2,norm(pos,f,False)),times(2,norm(pos,g,False)),times(-1,logarithm(n)))
        scores.append(t)
    actual=min(t[0] for t in scores),min(t[1] for t in scores)
    require(len(scores)==2**(T-1))
    results=[]
    for lo,hi in (initial,scaled,actual):
        a=lo*10**10//B
        b=ceil(hi*10**10,B)
        require(0<=b-a<=2)
        results.extend((a,b))
    # Require the one-sided estimate with a finite safety margin for dyadic rounding.
    require((actual[0]-initial[1])*n >= -32*T*T*logarithm(2*n)[0])
    return l,len(scores),*results

examples=[
   (['.278464542761074'],[]),
   (['.278464542761074'],['.556929085522148']*2),
   (['.147283932748766','1.472770771447129'],['.2']),
   (['.147283932748766','1.472770771447129'],['.15']),
   ([0,1,1,3,3],[]),
   ([-7,4,5],[-4,1]),
   ([2**60,0,3],[-2**53,1]),
   ([2**60,0,3],[2**53,2**45]),
   ([0,2,3],[4,5,6,8])]

if __name__=='__main__':
    parity_checks()
    print('id n c*2^76 allocations logC²[lo,hi] log(capC²)[lo,hi] log(K²/n)[lo,hi] in units of 10^-10')
    for i,(A,D) in enumerate(examples):
        for n in (1<<17,1<<25):
            print(i,n,*realize(A,D,n),flush=True)
