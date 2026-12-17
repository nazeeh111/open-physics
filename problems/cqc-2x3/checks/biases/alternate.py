"""Independent certificate checks. Standard library only. Input: planes.txt.
Use logarithm of a ratio via the one-sided power series for -log(1-y).
The disk traversal is by binary rectangles. On each rectangle split F
by supermodularity into two univariate lower bounds. For K use the
unexpanded positive squares. The second traversal covers the whole
nonnegative quadrant, with optional exchange of the two readings.
All numerical bounds are integral. All reports use integers or rational numbers.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from collections import Counter

if not __debug__:
    raise ValueError('Enable assertions')

D = 3 * 2**24                 # coordinate denominator
S = 10**8                     # data denominator
U = D*D * 2**24               # scalar denominator
R = D * 2**100                # square-root denominator
DD = D*D
R2 = R*R // DD
UD = U//D
UDD = U//DD

def ceil(n,d):
    return -((-n)//d)

# On b <= a <= 2b, sum (1-b/a)^j / j, 1<=j<=N.
# Horner from j=N to 1. Round U/j and each multiplication down.
# Error in U-units at each iteration is < (previous+1)/2+1,
# hence <3. The tail is <= U * 2**(-N)/(N+1) < 1.
N = 80
assert U < (N+1)*2**N
terms = tuple(U//j for j in range(N,0,-1))

def base(a,b):
    assert b <= a <= 2*b and b>0
    y = a-b
    p = 0
    for term in terms:
        p = (p+term)*y//a
    return p,p+4

log2 = base(2,1)

@lru_cache(None)
def lograt(a,b):
    assert min(a,b)>0
    if a<b:
        l,h=lograt(b,a)
        return -h,-l
    k = a.bit_length()-b.bit_length()
    if (b<<k)>a:
        k-=1
    l,h=base(a,b<<k)
    return l+k*log2[0], h+k*log2[1]

@lru_cache(None)
def radial(w):
    """For s=w/D^2 return g(sqrt(s)), atanh(sqrt(s)), atanh(sqrt(s))/sqrt(s)."""
    assert 0<=w<=DD
    if w==DD:
        return (log2, None, None)
    if not w:
        return ((0,0), (0,0), (U,U))
    m=isqrt(w*R2)
    n=m+int(m*m!=w*R2)
    assert 0<m<=n<R
    z,Z=lograt(R+m,R-m)
    # Bound the change of atanh from m/R to sqrt(s) by (n-m)/(R(1-s)).
    l=z//2
    h=ceil(Z,2)+ceil(U*(n-m)*DD,R*(DD-w))
    t,T=lograt(DD-w, DD)
    # g(r) = r atanh(r) + log(1-r^2)/2.
    return (((2*m*l+t*R)//(2*R),ceil(2*n*h+T*R,2*R)),
            (l,h), (l*R//n,ceil(h*R,m)))

@lru_cache(None)
def disk(a,c):
    assert min(a,c)>=0 and a*a+c*c<=DD
    g,_,_=radial(a*a+c*c)
    u=radial(a*a)[0]
    v=radial(c*c)[0]
    return g[0]-u[1]-v[1], g[1]-u[0]-v[0]

def section(a,c,x):
    """Lower tangent for F(x,c) at (a,c) in the open disk."""
    h,H = radial(a*a+c*c)[2]
    l,L = radial(a*a)[1]
    k = a*h-D*L if x>=a else a*H-D*l
    return disk(a,c)[0]+(x-a)*k//DD

def disk_vertex_lowers(a,b,c,d):
    # F(x,y)>=F(x,c)+F(a,y)-F(a,c) for x>=a,y>=c since each
    # mixed monomial has nonnegative rectangular differences.
    p=(a+b)//2
    q=(c+d)//2
    if p*p+c*c>=DD: p=a
    if q*q+a*a>=DD: q=c
    f=disk(a,c)[1]
    X=[section(p,c,x) for x in (a,b)]
    Y=[section(q,a,y) for y in (c,d)]
    return [(x+y-f)*S for x in X for y in Y]

@lru_cache(None)
def primitives(x):
    """First and second moment integrals of 1 and t^2/(1-t^2)
    on [0,x]. Each is returned as a lower and upper pair in U-units."""
    assert 0<=x<D
    y = x*UD
    v = (x*x*UDD)//2
    a,A=radial(x*x)[1]
    q,Q0=lograt(DD-x*x,DD)
    # integral of t^3/(1-t^2) is -log(1-t^2)/2 - t^2/2
    return ((y,y), (v,v), (a-y,A-y), ((-Q0)//2-v, ceil(-q,2)-v))

@lru_cache(None)
def weights_at(x):
    """For every cut interval [a,b], integrate h(t),t*h(t)
    between a and min(x,b), treating min(x,b)<=a as zero.
    Then the primitive at x with weight h is x*int(h)-int(t*h)."""
    data = [[],[]]
    for j in range(11):
        a=j*D//12
        b=min((j+1)*D//12,x)
        if b<=a: break
        fa=primitives(a)
        fb=primitives(b)
        for k in (0,1):
            i=k*2
            l=fb[i][0]-fa[i][1]
            h=fb[i][1]-fa[i][0]
            t=fb[i+1][0]-fa[i+1][1]
            T=fb[i+1][1]-fa[i+1][0]
            data[k].append((x*l//D-T,ceil(x*h,D)-t,l,h))
    return tuple(data)

@lru_cache(None)
def value(x,weights):
    # Primitive and derivative, scaled by S*U.
    if x<=0: return 0,0,0,0
    f=g=p=q=0
    for block, entries in zip(weights, weights_at(x)):
        for m,(a,b,c,d) in zip(block,entries):
            if m:
                f+=m*a
                g+=m*b
                p+=m*c
                q+=m*d
    return f,g,p,q

def parameter(i):
    d=Q(i,100)
    if i==0:
        t=Q(1)
    else:
        # Largest admissible integer multiple of 1/1000 by bisection,
        # independent of the floor/square-root formula in the article.
        a,b=1000,200000
        valid=lambda m: i*(m*m-2000000)<=10*(10000+i*i)*m
        assert valid(a) and not valid(b)
        while b-a>1:
            p=(a+b)//2
            if valid(p): a=p
            else: b=p
        t=Q(a,1000)
        k=d+1/d
        assert (2*t-k)>=0 and (2*t-k)**2<=k*k+8<(2*(t+Q(1,1000))-k)**2
        assert d*(t+Q(1,1000)-2/(t+Q(1,1000)))>1+d*d
    assert d>=0 and t>=1 and d*(t-2/t)<=1+d*d
    return 1+d*d+Q(2,3)*d*(1+2/t)

lambdas=[parameter(i) for i in range(25)]

def decode(line):
    p,q,w,r,s,v,*tail=map(int,line.split())
    assert len(tail)==114
    g=tail[:25]
    h=tail[25]
    mu=sum(g)
    assert min(g)>=0 and 0<=h<=S and mu+h==S
    squares=[]
    for i,gamma in enumerate(g):
        if gamma:
            c=gamma*UDD/(20000*lambdas[i])
            squares.append((i,c.numerator,c.denominator))
    # Each square contributes c*(100*y-i*x)^2 in S*U units.
    blocks=[tuple(tail[j:j+11]) for j in range(26,114,11)]
    assert len(blocks)==8 and all(len(t)==11 for t in blocks)
    Xb,Xe,Xf,Xg,Zb,Ze,Zf,Zg=blocks
    for mass,bs,es in ((h,Xb,Xe),(S,Xf,Xg),(h,Zb,Ze),(S,Zf,Zg)):
        for b,e in zip(bs,es):
            assert 0<=e<=b<=mass
            # Complete the square: (3b+mass-e)^2+8(mass-e)^2<=9 mass^2.
            assert (3*b+mass-e)**2+8*(mass-e)**2<=9*mass**2
    left=(p,q,w,(Xb,Xf),(Ze,Zg),mu,squares)
    right=(r,s,v,(Zb,Zf),(Xe,Xg),mu,squares)
    return left,right

rows = [decode(l) for l in Path(__file__).with_name('planes.txt').read_text('ascii').splitlines()]
assert len(rows)==34
planes=[p for row in rows for p in row]

def lower(plane,points,fs,x0,y0):
    p,q,w,P,L,mu,squares=plane
    f,_,dl,dh=value(x0,P)
    # Use supporting lines to P and to the positive squared forms of K
    # at the rectangle center. The remaining -mu*v^2/2 - L(v) is
    # concave, so validity at all vertices suffices.
    terms=[(i,n,d,100*y0-i*x0) for i,n,d in squares]
    for (x,y),F in zip(points,fs):
        v=F+(D*w-p*x-q*y)*UD
        v+=f+(x-x0)*(dl if x>=x0 else dh)//D-value(y,L)[1]
        v-=mu*y*y*UDD//2
        for i,n,d,r0 in terms:
            v+= n*r0*(2*(100*y-i*x)-r0)//d
        if v<0: return False
    return True

def bisect(a,b,c,d,depth):
    if b-a>d-c or b-a==d-c and (depth//2)%2==0:
        assert (a+b)%2==0
        p=(a+b)//2
        return (a,p,c,d),(p,b,c,d)
    assert (c+d)%2==0
    p=(c+d)//2
    return (a,b,c,p),(a,b,p,d)

def check_disk():
    for signx,signy in ((1,1),(1,-1),(-1,1),(-1,-1)):
        area=[0]*len(planes)
        counts=Counter()
        deepest=0
        stack=[((0,D,0,D),0,range(len(planes)))]
        while stack:
            box,depth,ids=stack.pop()
            a,b,c,d=box
            deepest=max(deepest,depth)
            counts['visited']+=1
            size=(b-a)*(d-c)
            if a*a+c*c>=DD:
                counts['outside']+=1
                for h in ids: area[h]+=size
                continue
            fs=disk_vertex_lowers(*box)
            points=[(signx*x,signy*y) for x in (a,b) for y in (c,d)]
            x0,y0=signx*((a+b)//2),signy*((c+d)//2)
            nextids=[]
            for h in ids:
                if lower(planes[h],points,fs,x0,y0):
                    area[h]+=size
                else:
                    nextids.append(h)
            if nextids:
                assert depth<44,(signx,signy,box,nextids)
                stack.extend((child,depth+1,nextids) for child in bisect(*box,depth))
            else:
                counts['passed']+=1
            if counts['visited']%10000==0: print('disk progress',signx,signy,counts,flush=True)
        assert all(a==DD for a in area)
        print('disk',signx,signy,counts,'depth',deepest,'complete area per plane',flush=True)


def upper_at(x,y,x0,y0,F,row):
    # Bound H1(x,y)+H2(y,x) less its two plane values. Use a tangent
    # to each negative square at the center; leave each positive
    # square untouched. The P-L differences in the sum are convex.
    v=2*F*S
    for a,b,b0,plane in ((x,y,y0,row[0]),(y,x,x0,row[1])):
        p,q,w,P,L,mu,squares=plane
        v+=(D*w-p*a-q*b)*UD
        v-=mu*b0*(2*b-b0)*UDD//2
        for i,n,d in squares:
            v+=ceil(n*(100*b-i*a)**2,d)
        v+=value(a,P)[1]-value(b,L)[0]
    return v

def mean_pass(box):
    a,b,c,d=box
    # Extend F to a constant bound on boxes that cross the unit circle.
    outer=b*b+d*d>DD
    cap = log2[1]-radial(a*a)[0][0]-radial(c*c)[0][0] if outer else None
    largest=cap if outer else disk(b,d)[1]
    if 300*largest<log2[0]: return "raw"
    x0,y0=(a+b)//2,(c+d)//2
    # Apply the same conditions on the reflected half by relabeling
    # an entire rectangle, even if the rectangle crosses the diagonal.
    if x0<y0:
        a,b,c,d=c,d,a,b
        x0,y0=y0,x0
    vertices=[(x,y,cap if outer else disk(x,y)[1]) for x,y in ((b,d),(a,c),(a,d),(b,c))]
    for j,row in enumerate(rows):
        if all(300*upper_at(x,y,x0,y0,F,row)<2*S*log2[0] for x,y,F in vertices):
            return j+1
    return None

def check_mean():
    area=0
    counts=Counter()
    used=Counter()
    deepest=0
    stack=[((0,D,0,D),0)]
    while stack:
        box,depth=stack.pop()
        a,b,c,d=box
        deepest=max(deepest,depth)
        counts['visited']+=1
        if a*a+c*c>=DD: label='outside'
        elif 5*(a+c)>=6*D: label='cap'
        else: label=mean_pass(box)
        if label is None:
            assert depth<44,box
            stack.extend((child,depth+1) for child in bisect(*box,depth))
        else:
            if type(label) is int:
                used[label]+=1
                counts['affine']+=1
            else: counts[label]+=1
            area+=(b-a)*(d-c)
        if counts['visited']%5000==0: print('mean progress',counts,flush=True)
    assert area==DD and len(used)==len(rows)
    print('mean',counts,'depth',deepest,'complete first quadrant, rows used',len(used),flush=True)

if __name__=='__main__':
    print('All 25 parameter pairs and 34 rows admissible.',flush=True)
    check_mean()
    check_disk()
