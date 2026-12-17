"""Independent upper bounds for the Section 7 example, independent of limit.py."""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from math import isqrt
from runpy import run_path

if not __debug__:
    raise ValueError("Enable assertions")

lib=run_path(str(Path(__file__).with_name("alternate.py")))
lograt,U,log2=lib['lograt'],lib['U'],lib['log2']

W=145000
D=1450000
samples=[(84569,64,6),(2*29273,9,96),(13*145,0,-100)]
assert all(u*u+v*v<=10**4 and p>0 for p,u,v in samples)
assert sum(p for p,u,v in samples)==W
laws=[(p,u*(D//100),v*(D//100)) for p,u,v in samples]
M=593933
assert sum(p*x for p,x,y in laws)==sum(p*y for p,x,y in laws)==M*W

# Enclose g directly via weighted logs, with sqrt rounded before evaluation.
def g(r,h):
    if r==h: return Q(log2[0],U),Q(log2[1],U)
    a,A=lograt(h+r,h)
    b,B=lograt(h-r,h)
    return Q((h+r)*a+(h-r)*b,2*h*U),Q((h+r)*A+(h-r)*B,2*h*U)

def F(x,y):
    t=10**18
    sq=(x*x+y*y)*t*t
    m=isqrt(sq)
    n=m+int(m*m!=sq)
    l,L=g(abs(x),D)
    r,R=g(abs(y),D)
    return g(m,D*t)[0]-L-R,g(n,D*t)[1]-l-r

raw=sum(p*F(x,y)[1] for p,x,y in laws)/W-F(M,M)[0]
assert raw<-Q(398,100000)

# Compute variance as a sum of squared pairwise differences.
def var(d):
    return sum(p*q*((v-y)-d*(u-x))**2
               for (p,u,v),(q,x,y) in combinations(laws,2))/Q(W*W*D*D)

c=var(0)
k=c+Q(302,100000)
for t in (24,25):
    # Two distinct lines bound sqrt((1+d^2)^2+8d^2) from below.
    a=Q(t*t-8,t*t+8)
    b=Q(16*t,t*t+8)
    assert a*a+b*b/8==1
    def difference(d):
        return k*((2+a)*(1+d*d)+(2+b)*d)/3 - var(d)
    q0=difference(0)
    q1=(difference(1)-difference(-1))/2
    q2=difference(1)-q1-q0
    assert q2>0 and difference(-q1/(2*q2))>0
    print("quadratic t",t,"minimum",difference(-q1/(2*q2)))

# In units 1/(DW), use put prices before the mean and call prices after.
# On the ellipse, (a+b/3)^2+(sqrt(8)b/3)^2<=1 implies by Cauchy
# that Phi <= sqrt(r^2+max(0,3q-r)^2/8)-r, even at transitions.
def bound(h):
    if h<=M:
        q=sum(p*max(h-u,0) for p,u,v in laws)
        r=sum(p*max(h-v,0) for p,u,v in laws)
    else:
        q=sum(p*max(u-h,0) for p,u,v in laws)
        r=sum(p*max(v-h,0) for p,u,v in laws)
    if 3*q<=r: return 0
    return isqrt(r*r+(3*q-r)**2//8)+1-r

# Every breakpoint of either call in [0,.64] is a mesh vertex.
# Convexity bounds the first integral by trapezoids. For the second
# multiply each trapezoid integral by the maximum weight at its right end.
unit=10**18
mesh=sorted(set(range(0,64*D//100+1,D//2500))|{M})
assert mesh[-1]==max(x for p,x,y in laws)
assert {x for p,x,y in laws if 0<=x<=mesh[-1]}<=set(mesh)
assert {y for p,x,y in laws if 0<=y<=mesh[-1]}<=set(mesh)
f=h=0
for x,y in zip(mesh,mesh[1:]):
    area=(y-x)*(bound(x)+bound(y))
    f+=area
    h+=-((-unit*area*y*y)//(D*D-y*y))
f=Q(f,2*D*D*W)
h=Q(h,2*D*D*W*unit)
assert f<Q(151,100000)
assert h<Q(246,10**6)
total=raw+max(f,(k-c)/2)+h
assert total<-Q(2,625)*Q(log2[1],U)
print("upper bounds in 10^-12 nats",
      *[-((-x*10**12)//1) for x in (raw,f,h,total)])
print("upper bound on relaxed expression in 10^-9 bits",
      -((-total*10**9*U)//log2[1]))

# For the conditional state given Z=-1 the difference of the two probabilities
# cannot exceed the largest eigenvalue of Q0-R2. Its nonzero eigenvalues are
# opposite and the sum of their squares is 2-2/3=4/3.
p=Q(laws[0][0]*(D-laws[0][2]),W*(D-M))
r=Q(laws[2][0]*(D-laws[2][1]),W*(D-M))
assert p>Q(9,10) and r<Q(1,40) and p-r>0 and (p-r)**2>Q(2,3)
print("conditional p,r,p-r",p,r,p-r)
