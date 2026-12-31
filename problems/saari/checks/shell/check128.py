"""Exact arithmetic checks for the four-body shell proof in shell128.md."""
from fractions import Fraction as R
from itertools import product

def positive_quadratic(a, b, c):
    assert a > 0 and 4*a*c > b*b

# Requested shell, a direct oscillator comparison over a half period of length pi.
h = R(1237,1000)
H = h*h
Q = 1-1/(2*H)
E = (h**3-1)/(1+H)
assert H < 2 and E**2*(1-Q) < H/2
assert 1-H/3 > E**2*((1-Q)*R(4,3)+4*Q)
def margin(x):
    T = x*x+(1-x)**2+R(1,2)
    return 1-H+H*T/2-E**2*((1-Q)*(T-x*x)+Q*(2-x)**2)
a = (margin(1)+margin(-1))/2-margin(0)
b = (margin(1)-margin(-1))/2
positive_quadratic(a,b,margin(0))
print("1.237 shell minimum squared margin",margin(0)-b*b/(4*a))

# Extended shell. M^2 = m0 + m1*s + m2*s^2 + m3*t^2.
h = R(32,25)
H = h*h
Q = 1-1/(2*H)
kappa = (1+h)/(1+h**-2)
E = kappa-1
B = 1-H/2
assert H < 2 and E**2*(1-Q) < H/2
def margin_three(x):
    T = 1+x*x+(1-x)**2/2
    return 1-H+H*T/2-E**2*((1-Q)*(T-x*x)+Q*(2-x)**2)
positive_quadratic((margin_three(R(1))+margin_three(-R(1)))/2-margin_three(R(0)),
                   (margin_three(R(1))-margin_three(-R(1)))/2,margin_three(R(0)))
m0 = E**2*(3+6*Q)/4
m1 = E**2*(1+2*Q)
m2 = E**2
m3 = 2*(1-Q)*E**2
A = R(363,1000)
beta = R(123,1000)
Lambda = R(3,50)
eta = R(1,20)
intercept = R(131,1000)
assert A*A>intercept
# Prove the two-variable implication by rigorous interval subdivision.
from math import isqrt
def lower_sqrt(x):
    scale = 10**7
    y = R(isqrt(x.numerator*scale*scale//x.denominator),scale)
    assert y*y <= x
    return y

def segment(L,F,Z,C,x,y):
    # L+C*(V-x) > [F*sqrt(A^2+beta*V)+sqrt(Z)]^2 on x<=V<=y.
    # The previous segments have already been folded into L.
    T = L-C*x-F*F*A*A-Z
    p = C-F*F*beta
    if min(T+p*x,T+p*y)<=0:
        return False
    a,b,c = p*p,2*p*T-4*F*F*Z*beta,T*T-4*F*F*Z*A*A
    return (a*x*x+b*x+c>0 and a*y*y+b*y+c>0 and
            (2*a*x+b>=0 or 2*a*y+b<=0 or 4*a*c>b*b))

def ruled_out(a,b,c,d):
    if c>b:
        return True
    L = B+H*(a*a+c*c)
    U = m0+m1*b+m2*b*b+m3*d*d
    if U<L:
        return True
    J = ((1-Q)*(11*b*b+10*b*d+11*d*d)+Q*(5*b+3*d)**2)/4
    F = 1-a-c
    Z = E*E*J
    C = (1+lower_sqrt(L/U))/2
    weights = [R(1,4)-b*b,R(1,4)-d*d]
    weights.extend(i*j for i in (R(1,2)-b,R(1,2)+a) for j in (R(1,2)-d,R(1,2)+c))
    x = R(0)
    for w in sorted(weights):
        if U<L:
            return True
        y = x+(H-1)
        slope = C*w
        if slope:
            y = min(y,x+(U-L)/slope)
        if not segment(L,F,Z,slope,x,y):
            return False
        L += slope*(H-1)
        x += H-1
    return True

def check_box(a,b,c,d,depth=0):
    if ruled_out(a,b,c,d):
        return 1,depth
    assert depth<16, (a,b,c,d)
    m,n = (a+b)/2,(c+d)/2
    results = [check_box(i,j,k,l,depth+1)
               for i,j in ((a,m),(m,b)) for k,l in ((c,n),(n,d))]
    return sum(r[0] for r in results),max(r[1] for r in results)
def check_all_boxes():
    print("1.28 shell coefficient rectangles and max depth",check_box(R(0),R(1,2),R(0),R(1,2)))

# Standard pi bounds independently verified via the Machin identity.
def arctan_bounds(q):
    z = sum((-1)**k * R(1,(2*k+1)*q**(2*k+1)) for k in range(8))
    return z,z+R(1,17*q**17)
l5,u5 = arctan_bounds(5)
l239,u239 = arctan_bounds(239)
l,u = R(15707,10000),R(15708,10000)
assert l < 8*l5-2*u239 < 8*u5-2*l239 < u
p0,p1,p2,p3 = l,-R(6462,10000),R(796,10000),-R(47,10000)
assert -u**3/6 >= p1 and l**5/120 >= p2 and -u**7/5040 >= p3
assert u*u*R(19,8)<6
assert 2*p2+6*p3*R(19,8)>0
x = R(3,2)
slope = p1+2*p2*x+3*p3*x*x
offset = p0+p1*x+p2*x*x+p3*x**3-slope*x
assert slope < 0 and offset+slope*R(19,8)>0
positive_quadratic(slope**2,2*offset*slope+R(2,3),offset**2-R(19,12))

# Spectral quadratic bound on each source. Reference signs and radii are
# for j=1, ordered edges 12, 13, 14, 23, 24, 34.
a,b,c = R(2,3),R(1,4),R(1,12)
C = 1+b/(2*a)
weights = (R(1,2),-R(1,2),-R(1,2))
D = (1,0,0)
directions = (D,(-1,0,0),(0,1,-1),(0,-1,1))
def check_convexity(n):
    cells = [(1+(h-1)*i/n,1+(h-1)*(i+1)/n) for i in range(n)]
    minimum = R(100)
    for K in directions:
        def shift(i,j):
            return Lambda*(K[i]*weights[j]-weights[i]*K[j])-2*a*eta*weights[i]*(D[j]-K[j])
        for i in range(3):
            for l,r in cells:
                scale = a*weights[i]**2
                mul = R(3,2)*C+R(3,4)*shift(i,i)/scale
                v = 6*kappa/r-max(mul*r*r,mul*l*l)
                for j in range(3):
                    if i==j:
                        continue
                    def upper(t,u):
                        f = [weights[j]/weights[i]*(C-kappa/z**3)+shift(i,j)/(2*scale) for z in (t,u)]
                        g = [R(3,4)*l*l+R(15,4)*(t*t-H), R(3,4)*r*r+R(15,4)*(u*u-1)]
                        return max(x*y for x in f for y in g)
                    v -= max(upper(t,u) for t,u in cells)
                minimum = min(minimum,v)
    print("separate convexity lower bound",minimum)
    assert minimum>0
check_convexity(8)
bounds = [R(0)]*7
for v in product((0,1), repeat=6):
    edges = [h if i else R(1) for i in v]
    rsq = [r*r for r in edges]
    gram = [[rsq[i] if i==j else (rsq[i]+rsq[j]-rsq[i+j+2])/2
             for j in range(3)] for i in range(3)]
    def dot(x,y):
        return sum(x[i]*y[j]*gram[i][j] for i in range(3) for j in range(3))
    force = [weights[i]*(1-kappa/edges[i]**3) for i in range(3)]
    W = a*dot(force,force)+b*dot(weights,force)+c*dot(weights,weights)
    n = sum(x!=y for x,y in zip(v,(1,0,0,0,0,1)))
    for K in directions:
        Kforce = [K[i]*(1-kappa/edges[i]**3) for i in range(3)]
        diff = [D[i]-K[i] for i in range(3)]
        virial = dot(K,force)-dot(weights,Kforce)
        adjusted = W-Lambda*virial-2*a*eta*dot(diff,force)+a*eta**2/2*dot(diff,diff)
        bounds[n] = max(bounds[n],adjusted)
        assert adjusted <= intercept+beta*n*(H-1)
print("1.28 shell vertex maxima by number of changed edges")
for n,w in enumerate(bounds):
    print(n,w)
check_all_boxes()
# Finite interval bound with two cubic cutoff ramps, each of length six.
assert 2*E < R(84,100)
assert 2*h+(h+R(84,100))/2 < 4
assert R(84,100)+2+h/6 < R(31,10)
assert a*R(31,10)**2+b*h*R(31,10)+c*h*h<8
assert 6*(H-1)<4
assert (A*A-intercept)*(2**17-12)>100
assert (A*A+4*beta)*R(22,7)+16*h*Lambda+96<100
print("All exact scalar checks passed.")
