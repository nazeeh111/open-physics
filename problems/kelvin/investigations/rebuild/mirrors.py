#!/usr/bin/env python3
"""Rebuild the flat quarter-hexagon geometry from one-dimensional mirror data."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from pathlib import Path


if not __debug__:
    raise RuntimeError("Run the proof checker with assertions enabled")
BASE = Path(__file__).resolve().parents[2]
DATA = BASE / "references" / "goal_b_coercivity_cert.json"
PIN = "1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc"
SURROGATE = "structures/certificates/s20v2_a15_rect48_y3reg_surrogate.json"
SCALE = 1 << 36
STEP = Q(1, SCALE)
# Four-limb data for a, b and the angle omega_24, at indices 0, 1 and 3.
LIMBS = [
    ["0x1.47a0850346fc9p-1", "-0x1.d8cbf7e22e3a5p-55", "-0x1.12ffff70555a4p-109", "-0x1.09a80989181dap-163"],
    ["0x1.2bf90787901f2p-2", "-0x1.59f7bf30d20b1p-58", "0x1.05c63fc3c91dep-117", "0x1.7a47f30278900p-173"],
    ["0x1.8539adcaabef3p+1", "0x1.6db7d020b3971p-55", "0x1.7c25e328ecb01p-111", "-0x1.c4f94e6fca17ep-166"],
]
A,B,OMEGA = (sum(Q(float.fromhex(x)) for x in line) for line in LIMBS)
D = 1-A
C = B-Q(".5")
H = D-C
R = Q(".14")


def inputs(source=None):
    blob = DATA.read_bytes()
    assert sha256(blob).hexdigest() == PIN
    cert = json.loads(blob)
    if source is not None:
        raw = Path(source).read_bytes()
        assert sha256(raw).hexdigest() == cert["pins"][SURROGATE]
        jets = json.loads(raw)["jet_qd4_hex"]
        assert [jets[i] for i in (0,1,3)] == LIMBS
        import free
        assert [jets[i] for i in (2,5)] == free.LIMBS
        import validation
        assert jets[4] == validation.ANGLE_LIMBS
    return cert


def down(x):
    return Q((x*SCALE)//1,SCALE)


def up(x):
    return -down(-x)


def root(x):
    x = Q(x)
    r = Q(isqrt((x.numerator*SCALE**2)//x.denominator),SCALE)
    assert r*r <= x < (r+STEP)**2
    return r


def high_root(x):
    return root(x)+STEP


def power(x,n):
    """Upper bound for x^(n/25). Only the exact power check matters."""
    assert x>0
    r = up(Q(float(x)**(n/25)))+STEP
    assert r>0 and r**25 >= x**n
    return r


def report(x,lower=False,digits=8):
    size = 10**digits
    v = x*size//1 if lower else -((-x*size)//1)
    return ("-" if v<0 else "") + f"{abs(v)//size}.{abs(v)%size:0{digits}d}"


def terminal_errors():
    """Total derivative oscillation from the clipped Hessian on either terminal."""
    w = Q(".006")
    p1,p2 = Q(".11"), Q(".175")
    z1 = p1/(2-p1)
    z2 = (high_root(2)+p2)/(root(3)-p2)
    v1,v2 = B,H/high_root(3)
    # The projection of a terminal never leaves its nearest vertex disk.
    assert w*B*high_root(1+z1*z1)<Q(".003")
    assert w*H/root(3)*high_root(1+z2*z2)<Q(".003")
    def total(k,v,velocity,rate):
        return up(k*Q(".23")*velocity**2*(1+rate**2)*power(v,-9)*power(w,16)/Q(".64"))
    a = total(high_root(5)/(2-p1),v1,B,z1)
    d = total(high_root(2)/(root(3)-p2),v2,H/root(3),z2)
    # omega in (3,3.1) gives -tan(omega) > .04 by pi > 3.14.
    assert 3 < OMEGA < Q("3.1")
    assert B*Q(".04")>a
    assert root(2)*(root(2)-p2)/((high_root(3)+p2)*high_root(3))>Q(".5")
    return a,d


def derivatives(cert):
    """Return intervals for Z_12' and Z_24' - D over each of 20 pieces."""
    knots = list(map(Q,cert["knots"]))
    assert len(knots)==21 and knots[0]==0 and knots[-1]==1
    assert knots[1]==Q(".006") and all(knots[i]+knots[20-i]==1 for i in range(21))
    assert all(a<b for a,b in zip(knots,knots[1:]))
    if "mirror_derivatives" in cert:
        return knots,*cert["mirror_derivatives"]
    # Read the 37 curved-receiver speeds only. Do not use the stored F3 metrics.
    speeds = {(name,i):tuple(map(Q,row[2:])) for (name,i),row in cert["robin"] if name in ("12","24")}
    assert len(speeds)==37
    top = []
    right = [None]
    for i in range(19):
        l,h = speeds["12",i]
        assert 0 < l <= h and h>=B
        assert i==0 or l>B
        hi = high_root(h*h-B*B)
        lo = root(l*l-B*B) if i else -hi
        top.append((lo,hi))
        if i:
            l,h = speeds["24",i]
            assert 0 < l <= h and 2*l*l > H*H
            lo = down((H+root(2*l*l-H*H))/2-D)
            hi = up((H+high_root(2*h*h-H*H))/2-D)
            right.append((lo,hi))
    a,d = terminal_errors()
    def grow(interval,err):
        x,y=interval
        return x-err,y+err
    top.append(grow(top[-1],a))
    right[0] = grow(right[1],d)
    right.append(grow(right[-1],d))
    # The cones .05 are now consequences on both mirrors. Compare tan
    # using the dot and oriented area in each projected plane.
    for k in range(20):
        for z in top[k]:
            assert abs(z) < Q(".05")*B*root(5)
        for u in right[k]:
            z=D+u
            assert H/2<z<H
            assert H*abs(z-D)/root(6) < Q(".05")*(z*D/2+H*H/3)
    return knots, top, right


def interval_integrals(knots, rates, both):
    """Piecewise linear lower and upper primitive graphs. The terminal value is zero."""
    lo,hi = Q(0),Q(0)
    tails=[(lo,hi)]
    for j in reversed(range(20)):
        width = knots[j+1]-knots[j]
        a,b=rates[j]
        lo,hi = lo-width*b,hi-width*a
        tails.append((lo,hi))
    tails.reverse()
    if not both:
        return [(tails[i],tails[i+1]) for i in range(20)]
    assert lo<=0<=hi
    heads=[(Q(),Q())]
    for j,(a,b) in enumerate(rates):
        width = knots[j+1]-knots[j]
        lo,hi=heads[-1]
        heads.append((lo+width*a,hi+width*b))
    assert all(max(x,z)<=min(y,t) for (x,y),(z,t) in zip(heads,tails))
    # The two affine envelopes may intersect inside an interval.
    # Use just one valid orientation on the entire interval.
    return [((heads if i<10 else tails)[i],(heads if i<10 else tails)[i+1]) for i in range(20)]


def add(p,q):
    return p[0]+q[0],p[1]+q[1]


def mult(c,p):
    return c*p[0],c*p[1]


def dot(p,q):
    return p[0]*q[0]+p[1]*q[1]


def det(p,q):
    return p[0]*q[1]-p[1]*q[0]



def scaled_sample_set(samples):
    # Use a common exact denominator for all tangent hull vertices. All
    # subsequent matrix comparisons then require only integer products.
    from math import lcm
    den=lcm(*(v.denominator for row in samples for pair in row for p in pair for v in p))
    def vector(p):
        x,y=p
        return x.numerator*(den//x.denominator),y.numerator*(den//y.denominator)
    return [[(vector(u),vector(v)) for u,v in row] for row in samples],den


def metric(scaled,tri,lift=Q(1)):
    """Prove a lower metric and density range with quadratic Bernstein inequalities."""
    samples,den=scaled
    pts=[row[k] for row in samples for k in tri]
    U=tuple(map(sum,zip(*(u for u,_ in pts))))
    V=tuple(map(sum,zip(*(v for _,v in pts))))
    j=det(U,V)
    assert j>0
    a=isqrt((dot(V,V)*SCALE**2)//j)
    b=(-dot(U,V)*SCALE**2)//(a*j)
    c=SCALE**2//a
    assert a>0 and c>0
    p,h,q=a*a,a*b,b*b+c*c
    d=(a*c)**2
    # N is twice the polarized quadratic numerator, J twice the polarized
    # determinant. Corner maxima and the mixed diagonal coefficient suffice.
    def coeff(x,y):
        u,v=x
        r,s=y
        jac=det(u,s)+det(r,v)
        tr=2*(p*dot(u,r)+h*(dot(u,s)+dot(v,r))+q*dot(v,s))
        return jac,tr
    rows=[coeff(x,x) for x in pts]
    rows.extend(coeff(row[tri[0]],row[tri[2]]) for row in samples)
    low=down(Q(min(x[0] for x in rows),2*den*den))
    high=up(lift*Q(max(x[0] for x in rows),2*den*den))
    assert low>0
    n,m=0,1
    for jac,tr in rows:
        if tr*m>n*jac:
            n,m=tr,jac
    tau=Q(n*SCALE*SCALE,d*m)
    determinant=Q(SCALE**4,d)
    assert tau*tau>=4*determinant
    ell=down((tau-high_root(tau*tau-4*determinant))/(2*lift))
    assert 0<ell and (ell*lift)**2<determinant
    assert tau*ell*lift <= (ell*lift)**2+determinant
    # Project the area density onto a proposed affine function f of
    # barycentric coordinates. Bound the squared mismatch by Jensen in
    # the six nonnegative quadratic Bernstein functions.
    def jac_interval(i,j):
        vals=[det(row[i][0],row[j][1])+det(row[j][0],row[i][1]) for row in samples]
        return down(Q(min(vals),2*den*den)),up(lift*Q(max(vals),2*den*den))
    bounds={(i,j):jac_interval(tri[i],tri[j]) for i in range(3) for j in range(i+1)}
    f=[sum(bounds[i,i])/2 for i in range(3)]
    variance=sum(max(abs(lo-(f[i]+f[j])/2),abs(hi-(f[i]+f[j])/2))**2
                 for (i,j),(lo,hi) in bounds.items())/6
    return (Q(a,SCALE),Q(b,SCALE),Q(c,SCALE)),ell,low,high,f,variance
def projected_distances(x,y):
    tips=[(Q(".5"),Q()),(B,D),(-Q(".5"),Q()),(-B,D),(B,-D),(-B,-D)]
    def sq(axis,p):
        a,b = min(axis)-p,max(axis)-p
        return max(Q(),a,-b)**2,max(abs(a),abs(b))**2
    lo,hi=[],[]
    for u,v in tips:
        a,b=sq(x,u)
        c,d=sq(y,v)
        lo.append(root(a+c))
        hi.append(high_root(b+d))
    return lo,hi


def rebuild(cert,verbose=True):
    knots,top,right=derivatives(cert)
    v_table=interval_integrals(knots,top,False)
    u_table=interval_integrals(knots,right,True)
    result={}
    for i,j in product(range(20),repeat=2):
        samples=[]
        xs,ys=[],[]
        for r,k,l,m in product(range(2),repeat=4):
            sample=[]
            for si,ti in product(range(2),repeat=2):
                s,t=knots[i+si],knots[j+ti]
                u=u_table[j][ti][r]
                v=v_table[i][si][k]
                du=right[j][l]
                dv=top[i][m]
                # X = s(.5 + Ct + u), Y = t(D+v) + s u.
                # Affine envelopes of u and v make these bilinear in s,t.
                x=Q(".5")+C*t+u
                y=D+v+s*du
                assert x>0 and y>0 and C+du<0
                xs.append(s*x)
                ys.append(t*(D+v)+s*u)
                sample.append(((x,t*dv+u),(s*(C+du),y)))
            samples.append(sample)
        lo,hi=projected_distances(xs,ys)
        assert (min(lo)==0)==((i,j) in ((19,0),(19,19)))
        if min(lo)==0:
            assert hi[lo.index(0)] < Q(".00651")
        assert sum(x<=Q(".085") for x in lo)<=1
        # Corner order 00, 01, 10, 11. Ends of each tuple are on the shared diagonal.
        triples=((1,3,2),(1,0,2)) if (i,j) in ((0,19),(19,0)) else ((0,2,3),(0,1,3))
        scaled=scaled_sample_set(samples)
        metrics=[metric(scaled,tri) for tri in triples]
        result[i,j]=(lo,hi,metrics)
    if verbose:
        values=[m for _,_,M in result.values() for m in M]
        print("F3 rebuilt triangles",len(values),"minimum ell",report(min(m[1] for m in values),True),
              "minimum J",report(min(m[2] for m in values),True))
        print("Largest tip cell radius",report(max(hi[lo.index(0)] for lo,hi,_ in result.values() if 0 in lo)))
    return result


if __name__=="__main__":
    import sys
    rebuild(inputs(*sys.argv[1:]))
