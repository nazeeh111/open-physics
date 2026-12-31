"""Rational checks of the signed rates, chord arguments and lower calibration."""
from fractions import Fraction as F
from itertools import product


def check(value, context):
    if not value:
        raise ArithmeticError(context)


def envelopes():
    pairs = 0
    for k in list(range(2, 36))+[41, 64, 129]:
        V = [[c-k*(j<c) for j in range(k)] for c in range(k)]
        h = k*k//4
        for a,c in product(range(k), repeat=2):
            m = abs(a-c)
            joint = sum(map(max, V[a], V[c]))
            check(joint == m*(k-m) <= h, (k,a,c))
            check(sum(max(x,0) for x in V[a]) == a*(k-a), (k,a))
            check(max(a*(k-a),c*(k-c)) <= h, (k,a,c))
            pairs += 1
        if k==4:
            check(sum(max(x,y,0) for x,y in zip(V[2],V[3])) == 5, k)
    print("signed threshold pairs",pairs)


def reduced(x):
    check(1<=x<=2, x)
    u = (x-1)/(x+1)
    n = 22
    lo = 2*sum(u**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))


LOG2 = reduced(F(2))


def log_pair(x):
    """Enclose log(x), for rational x at least one."""
    shift = 0
    while x>2:
        shift += 1
        x /= 2
    return tuple(v+shift*w for v,w in zip(reduced(x),LOG2))


def width_reduction():
    checks = 0
    widths = tuple(range(2,95))+tuple(2**j+offset
              for j in (14,63,251,1025) for offset in (-3,0,3))

    def h(p):
        return F(p*p//4,p)

    for q in (1,2,3,5,7,11,63,127,128,10**5,2**64,2**510):
        lo,hi = log_pair(F(2*q))
        check(lo//1==hi//1 and lo>lo//1, ("log bracket",q))
        m = max(2,1+lo//1)
        cap = log_pair(F(4*m*(q+1)))[1]
        for k in widths:
            L = 1
            while k>2*m*L:
                L *= 2
            a,r = divmod(k,L)
            check(2<=a and a+(r>0)<=2*m, ("width",k,q))
            check(L==1 or m<=a, ("minimum",k,q))
            check((L-r)*h(a)+r*h(a+1)<=h(k), ("coefficient",k,q))
            # Sum 2^(-j) * j <= 2, sum 2^(-j) <= 1.
            check(L==1 or L*(cap+2)<=6*k, ("cuts",k,q))
            checks += 1
    print("width reductions",checks)


def distance2(t,a,b):
    return (t+a)**2+b*b


def long_chords():
    count = 0
    for delta,i,j,k in product((F(1),F(1,3),F(1,8)),(2,4,6,8,11),(5,10,14),(3,6,9,13)):
        a = F(1,2**i)
        b = (1-delta)*a
        l = F(1,2**j)
        y = l+F(1,2**k)
        m = (l+y)/2
        origin = distance2(l,a,b)
        top = distance2(y,a,b)
        mid = distance2(m,a,b)
        check((l+a)**2-b*b >= delta*(l+a)**2, ("curvature",delta,i,j,k))
        check(mid*mid>=top*origin, ("midpoint",delta,i,j,k))
        M = log_pair(mid*mid/(top*origin))[0]/4
        G = log_pair(top/origin)[1]/2
        check(M>=min(G,delta*G*G)/16, ("Jensen",delta,i,j,k))
        count += 1
    print("midpoint bounds",count)


def short_chords():
    count = 0
    # Independent dimensionless interpolation samples. The chosen ratios
    # leave space between the step and the last radius under consideration.
    lam = F(1,2**12)
    for u,i,j,slope in product((6,10,15),(20,25,37,51),(20,24,33,50),
                               (F(0),F(2,3),F(7,8))):
        y = F(1,2**u)
        t0 = y/2**20
        x = y/2**i
        a = y/2**j
        b = slope*a
        v = x+lam*(y-x)
        # The root radius is at least a, so this is an upper bound.
        pay = log_pair(t0/max(x,a))[1]
        d = distance2(x,a,b)
        gain = log_pair(distance2(v,a,b)/d)[0]/2
        loss = log_pair(distance2(y,a,b)/d)[1]*lam/2
        check(gain-loss>=pay, ("payment",u,i,j,slope))
        count += 1
    print("short chord estimates",count)


def calibration():
    checks = 0
    for k,q in product((2,3,4,7,15),(4,8,16)):
        r = k//2
        for s in range(k):
            n = k*q+s
            N = F(n-r,r)
            D = (k-r)*q+max(0,s-r)
            check(D/N >= F(r*(k-r),k), ("rounded width",n,k))
            for d in (F(0),F(1,4),F(1,q+1),F(1,32*q)):
                A = (min(N,1/d) if d else N)/4
                def B2(a):
                    return ((1+a)**2+1)/((1-a)**2+1)
                check(A>=1 and B2(F(1,2))**(n-r)>A**(2*r),("bracket",k,q,d))
                # Test a concrete rational ordinary root at height one.
                lo,hi = F(0),F(1,2)
                for _ in range(23):
                    mid = (lo+hi)/2
                    if B2(mid)**(n-r)<=A**(2*r):
                        lo = mid
                    else:
                        hi = mid
                check(B2(lo)**(n-r)<=A**(2*r)<B2(hi)**(n-r), ("tuning",k,q,d))
                check(2*(1+2*lo)>=(1+lo)**2+1, ("attenuation",k,q,d))
                check(A*d<=F(1,4) and A/N<=F(1,4), ("normalized",k,q,d))
                # A slot containing a marker has norm one. Every other
                # slot of size l contributes squared norm B2(lo)^l.
                row = {0:F(1)}
                for size in [q+1]*s+[q]*(k-s):
                    costs = [B2(lo)**size]+[F(1)]*size
                    next_row = {}
                    for used,price in row.items():
                        for m in range(min(size,r-used)+1):
                            val = price*costs[m]
                            if used+m not in next_row or val<next_row[used+m]:
                                next_row[used+m] = val
                    row = next_row
                check(row[r]==B2(lo)**D, ("allocation",k,q,d))
                checks += 1
    print("two-site calibrations",checks)


if __name__=="__main__":
    envelopes()
    width_reduction()
    long_chords()
    short_chords()
    calibration()
