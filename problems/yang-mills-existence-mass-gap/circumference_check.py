"""Independent finite tests for the repeated-strip and reflection arguments.

The trace tests use exact arithmetic in the Gaussian integers. They allow
noncommuting kernels, arbitrary imaginary displacements on a four-point
grid, and adjoints. None of the tests presumes a field theory limit.
"""
from itertools import product
from math import asinh, pi, sin
from random import Random

rng = Random(271828)

def mul(A,B):
    a,b,c,d = A
    e,f,g,h = B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def adj(A):
    a,b,c,d = A
    return (a.conjugate(),c.conjugate(),b.conjugate(),d.conjugate())

def tr(A):
    return A[0]+A[3]

def prod(row):
    v = (1,0,0,1)
    for x in row:
        v = mul(v,x)
    return v

def shifted(K,u):
    return mul(mul((1,0,0,1j**(u%4)),K),(1,0,0,1j**((-u)%4)))

K = (1+1j,-1j,2,1-1j)
for n in range(1,4):
    # Odd slots carry the conjugate motion. Project each slot separately.
    for k in (-1,0,1):
        i = {-1:1, 1:2}.get(k,-1)
        F = tuple(x if j==i or (k==0 and j in (0,3)) else 0
                  for j,x in enumerate(K))
        direct = tr(prod([adj(F),F]*n))
        lifted = 0
        for xi in product(range(4),repeat=2*n):
            terms = [shifted(K,x) for x in xi]
            a = prod([t if j%2 else adj(t) for j,t in enumerate(terms)])
            freq = sum(x if j%2 else -x for j,x in enumerate(xi))
            lifted += tr(a)*1j**((-k*freq)%4)
        assert lifted == 4**(2*n)*direct and direct.real>0
        assert direct.imag==0
# A trace of four positive rank-one kernels can be negative.
def projector(a,b):
    return a*a,a*b,a*b,b*b
assert tr(prod([projector(*v) for v in [(1,0),(1,1),(0,1),(-1,1)]])) == -1

def gen():
    return tuple(rng.randrange(-2,3)+1j*rng.randrange(-2,3) for _ in range(4))

for n in range(1,8):
    for _ in range(100):
        A = [shifted(gen(),rng.randrange(4)) for j in range(n)]
        B = [shifted(gen(),rng.randrange(4)) for j in range(n)]
        M,N = prod(A),prod(B)
        x = tr(mul(M,N))
        y = tr(prod(A+[adj(a) for a in reversed(A)]))
        z = tr(prod(B+[adj(b) for b in reversed(B)]))
        assert y.imag==z.imag==0 and min(y.real,z.real)>=0
        assert x.real**2+x.imag**2 <= y.real*z.real

# Construct each reflection at real grid positions before counting runs.
# Each site stores an asymmetric positive multiplicity. Support stays
# inside a short interval. The empty antipodal gap grows with the period.
def runs(row):
    sizes = []
    last = None
    for _,c,n in row:
        if c!=last:
            sizes.append(0)
            last = c
        sizes[-1]+=n
    return tuple(sizes)

def reflect(row):
    a = runs(row)
    k = len(a)-1
    cuts = [i for i in range(1,len(row)) if row[i][1]!=row[i-1][1]]
    pos = cuts[(k-1)//2]
    twice = row[pos-1][0]+row[pos][0]
    def mirror(r):
        s = [(twice-x,c,n) for x,c,n in reversed(r)]
        return r+s
    left = mirror(row[:pos])
    right = mirror(list(reversed(row[pos:])))
    for child in (left,right):
        assert len({x for x,c,n in child})==len(child)
        r0 = row[-1][0]-row[0][0]
        assert abs(child[-1][0]-child[0][0])<=2*r0
    ka,kb = len(runs(left))-1,len(runs(right))-1
    if k%2:
        assert ka==kb==k-1
    else:
        assert (ka,kb)==(k-2,k)
        m=k//2
        assert runs(right)==tuple(reversed(a[m+1:]))+(2*a[m],)+a[m+1:]
    return left,right

def node(a):
    # Independently count the two arrays for large depth after the
    # grid test. The new central run merges with its reflection.
    p=len(a)//2
    for b in [a[:p],tuple(reversed(a[p:]))]:
        yield b[:-1]+(2*b[-1],)+tuple(reversed(b[:-1]))

tested=0
for width in range(2,10):
    for colors in product((0,1),repeat=width):
        if len(set(colors))==1:
            continue
        row = [(i*i+i+1,c,rng.choice((1,7,100001))) for i,c in enumerate(colors)]
        a=runs(row)
        assert tuple(map(runs,reflect(row))) == tuple(node(a))
        tested+=1
# The three-run case obstructs a proposed iteration with a uniform
# gain. The central block doubles each time along the surviving path.
b=(1,1,1)
for j in range(48):
    assert b==(1,2**j,1)
    b=list(node(b))[1]

# For two long-cell regimes test projections including offsets, both
# diagonal signs, both images of each stationary projection, and the
# strict margin at the end of the intended imaginary-time path.
for m in (100,500,1000):
    g=1.
    w=2.5
    y=.98
    P=4*m
    for i in range(1,P//2-2):
        d=min(i,(P-2*w)/2)
        if d<=P/4:
            a,b,u=(g+y)/2,P/8,P/2
        else:
            a,b,u=P/16,P/16,P/8
        H=a+b
        assert H/pi*asinh(sin(pi*a/H)) > y
        for v,sign in product((-.05,.05),(-1,1)):
            intervals=[(-w,0),(d-a,d+w+b),
                       (-w+sign*u,sign*u),
                       (d+sign*(u+v),d+w+sign*(u+v))]
            for j,(l,r) in enumerate(intervals):
                for x,z in intervals[j+1:]:
                    assert all(z+h*P<l or x+h*P>r for h in (-1,0,1))

print("9 independent-frequency projections, one sign counterexample, 700 trace comparisons")
print(tested,"irregular configurations, including tied levels and asymmetric weights")
print("Growth obstruction and both diagonal projection regimes checked")
print("Finite checks only. No thermal limit, locality theorem or gap follows from these tests.")

# Relative momenta on refining grids. One fast unit can be invisible on
# every fixed ternary mesh. A whole class may share that unit. Its
# stabilized differences have a unique grid representative for late h.
def fold(k,n):
    return (k+n//2)%n - n//2

def data(level):
    step = 3**level
    return [0,1,-2,step,step+2,step+5,2*step+1]

cases = 0
for j in range(3,13):
    n=4*3**(2*j)
    q=data(j)
    for t in range(j):
        assert fold(q[3],3**t)==0
    assert fold(q[3],n)==3**j
    for i,k in product(range(7),repeat=2):
        common = i//3==k//3
        u=fold(q[i]-q[k],n)
        assert (abs(u)<=5)==common
        if common:
            q1=data(j+1)
            assert u==fold(q1[i]-q1[k],9*n)
        cases+=1

# Exact finite exhaustive test of common centering and of a case in
# which the center is forced by a ground label. Momentum grid = 2.
from fractions import Fraction as F
good=0
rounded=0
for pt in product((-2,0,2),repeat=3):
    for radius in product((0,1,2,3,4),repeat=3):
        pair=all(abs(pt[i]-pt[j])<=radius[i]+radius[j]
                 for i,j in product(range(3),repeat=2))
        lo=max(p-e for p,e in zip(pt,radius))
        hi=min(p+e for p,e in zip(pt,radius))
        assert pair==(lo<=hi)
        if pair:
            good+=1
            if 0 in radius:
                assert lo==hi==pt[radius.index(0)]
            c=F(lo+hi,2)
            cr=2*round(c/2)
            assert all(abs(x-cr)<=e+1 for x,e in zip(pt,radius))
            if all(not(lo<=x<=hi) for x in range(-10,11,2)):
                rounded+=1
assert rounded>0

# Check the sum vs signed difference exponents, including negative
# transfers, and the particle and antiparticle momenta of each label.
events=0
for i,j,p,q in product(range(6),range(6),range(-5,6),range(-5,6)):
    if abs(p)>i or abs(q)>j:
        continue
    t=F(11,3)
    assert -2*t*i - t*(j-i-(q-p)) == -t*((i+p)+(j-q)) <= 0
    assert abs(q-p)<=i+j
    events+=1
print("folded pairs",cases,"valid centerings",good,"requiring rounding",rounded)
print("exact signed thermal events",events)
