"""Finite certificates for arbitrarily oriented, opposite leg twists in BPCB."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt
import numpy as np
from quantum_ruler.geometry import constants
from quantum_ruler.plaquettes import _above
from quantum_ruler.thermal import log_up
from quantum_ruler.twists import (BOX,COS,SIN,C0,S0,HMAX,TAN,J,R,SHIFT,TEMP,
                                 FIXED_SPLIT_CAP,GROUND_CAP,polygon,split_thresholds)
from tools.pressure import exp_upper

SCALE=1<<23
BASIS=1<<24


@lru_cache(None)
def term(n, axis, i, j=None):
    """Realification of four times one single-spin or two-spin operator."""
    size=1<<n
    m=np.zeros((size,size),dtype=np.int64)
    s=np.arange(size)
    zi=2*((s>>i)&1)-1
    if axis=='x':
        m[s,s^(1<<i)]=2
    elif axis=='y':
        m[s,s^(1<<i)]=-2*zi
    elif axis=='z':
        m[s,s]=2*zi
    elif axis=='zz':
        m[s,s]=zi*(2*((s>>j)&1)-1)
    elif axis in ('xy','dm'):
        opp=((s>>i)^(s>>j))&1
        m[s,s^(1<<i)^(1<<j)]=2*opp*(zi if axis=='dm' else 1)
    else:
        raise ValueError("operator")
    a=np.zeros_like(m)
    if axis in ('dm','y'):
        return np.block([[a,-m],[m,a]])
    return np.block([[m,a],[a,m]])


def scaled(n, parts):
    """Error in operator norm <= number of terms / SCALE by row sums."""
    if n not in (3,4,6) or not 1<=len(parts)<=64:
        raise ValueError("size")
    h=np.zeros((2<<n,2<<n),dtype=np.int64)
    for weight,name,*sites in parts:
        if not isinstance(weight,Q) or abs(weight)>32:
            raise ValueError("non-rational or oversized term")
        h+=round(weight*SCALE/4)*term(n,name,*sites)
    if not np.array_equal(h,h.T):
        raise ArithmeticError("complex Hamiltonian failed Hermitian check")
    return h,Q(len(parts),SCALE)


def bond(u,v,xy,z,d):
    return [(xy,'xy',u,v),(z,'zz',u,v),(d,'dm',u,v)]


def trimer(field,v):
    """Hold site A-left fixed, keep B-left, A-right and B-right."""
    fx,fz=field
    x,y,z=v
    terms=bond(0,2,J*COS,J,-J*SIN)+bond(1,2,R/2,R/2,Q(0))
    for i in range(3):
        terms.extend([(-fx/2,'x',i),(-fz/2,'z',i)])
    terms.extend([(R*x/4,'x',0),(R*y/4,'y',0),(R*z/4,'z',0),
                  (J*(x*COS-y*SIN)/2,'x',1),(J*(y*COS+x*SIN)/2,'y',1),(J*z/2,'z',1)])
    a,err=scaled(3,terms)
    return a,err,-(fx*x+fz*z)/4


def full_plaquette(fx,fz):
    terms=bond(0,2,J*COS,J,J*SIN)+bond(1,3,J*COS,J,-J*SIN)
    for i in (0,2):
        terms+=bond(i,i+1,R/2,R/2,Q(0))
    for i in range(4):
        terms.extend([(-fx/2,'x',i),(-fz/2,'z',i)])
    return scaled(4,terms)


def check_floor():
    for a,b in polygon(16):
        m,err=full_plaquette(a*HMAX,b*HMAX)
        if not _above((SCALE,m.tolist()),2*GROUND_CAP+err):
            raise ArithmeticError("unrestricted plaquette energy")
    print("PASS unrestricted twisted plaquette",flush=True)


def single_split():
    cnt=0
    octant=list(polygon(8))
    for a,b in octant:
        for (rad,z),(x,y) in product(octant,repeat=2):
            for u,v,w in product((1,-1),repeat=3):
                point=(u*x*rad,v*y*rad,w*z)
                m,err,c=trimer((HMAX*a,HMAX*b),point)
                if not _above((SCALE,m.tolist()),2*FIXED_SPLIT_CAP+err-c):
                    raise ArithmeticError(("one versus three",a,b,point))
                cnt+=1
    if cnt!=4096:
        raise ArithmeticError("polygon incomplete")
    print("PASS",cnt,"sphere and field vertices for the one-spin cut",flush=True)


def reference_matrix(j,d,q,r,fx,fz):
    """Three open rungs with each leg bond multiplied by 3/2."""
    terms=[]
    for u in range(0,6,2):
        terms+=bond(u,u+1,r-R,r-R,Q(0))
    for i in range(4):
        terms+=bond(i,i+2,3*(j-q-J*COS)/2,3*(j+q-J)/2,
                    3*(-1)**i*(d-J*SIN)/2)
    for i in range(6):
        terms.extend([(-fx,'x',i),(-fz,'z',i)])
    return scaled(6,terms)


def pressure_lower(h,error):
    """Six-spin free energy per spin via an integer-checked eigenbasis."""
    if h.dtype!=np.int64 or h.shape!=(128,128) or np.max(np.abs(h))>32*SCALE:
        raise ValueError("reference matrix range")
    levels,vecs=np.linalg.eigh(h.astype(float)/SCALE)
    if not (np.isfinite(levels).all() and np.isfinite(vecs).all()
            and np.max(abs(levels))<32 and np.max(abs(vecs))<1.01):
        raise ValueError("basis range")
    y=np.rint(vecs*BASIS).astype(np.int64)
    z=np.rint(levels*SCALE).astype(np.int64)
    # Each absolute Gram row is bounded by (128^2 * 4 + 1)*2^48
    # naively. Use a sharper guard on the candidate vector amplitudes.
    if np.max(abs(y))>BASIS:
        raise ValueError("basis amplitude")
    # With this guard a complete row sum is <= (128^2+1)*2^48 < 2^63.
    gram=y.T@y
    gram[np.diag_indices(128)]-=BASIS**2
    if int(np.max(abs(gram).sum(axis=1)))*10000>199*BASIS**2:
        raise ArithmeticError("unverified smallest singular value")
    # |res| <= (128+1)*32*2^47. Round before the sum of squares.
    res=(np.abs(h@y-y*z)+255)//256
    if res.max()>1<<24:
        raise ArithmeticError("residual too large")
    sq=int((res*res).sum())
    tol=error+Q(100*256*(isqrt(sq)+1),99*SCALE*BASIS)
    lo=int(z.min())
    s=sum(exp_upper(Q(int(i)-lo,SCALE)/TEMP) for i in z)/2
    # Each eigenvalue occurs twice on realification. No pairing or gap
    # information is needed. log_up(s) remains an upper bound if s<1.
    return (Q(lo,SCALE)-tol-TEMP*log_up(s))/6


def pressure_test():
    a,b=map(Q,constants()['field_trial'])
    rows=[]
    for j,d,q,r in product(*BOX):
        trial=a*(j-q/3)+b*r
        bound=max(trial-pressure_lower(*reference_matrix(j,d,q,r,SHIFT*x,SHIFT*z))
                  for x,z in polygon(12))
        print("angle cover",str(j),str(d),str(q),str(r),float(bound),flush=True)
        rows.append(bound)
    if len(rows)!=16 or max(rows)>Q(constants()['twist_upper']):
        raise ArithmeticError(("anisotropic energy threshold",str(max(rows))))
    print("PASS 192 pressure comparisons",float(max(rows)),flush=True)


def verify_twists():
    (jlo,jhi),(dlo,dhi),(qlo,qhi),_=BOX
    if not (qlo<=dlo*dlo/(4*jhi)<=dhi*dhi/(4*jlo)<=qhi and
            S0*S0*(1+TAN*TAN)>=TAN*TAN and C0*C0*(1+TAN*TAN)<=1 and
            HMAX+SHIFT>=7*Q("2.19")*Q(".67172") and COS*COS+SIN*SIN==1):
        raise ArithmeticError("parameter enclosure")
    if min(split_thresholds(HMAX).values())<=Q(constants()['twist_upper']):
        raise ArithmeticError("insufficient margin")
    check_floor()
    single_split()
    pressure_test()


if __name__=="__main__":
    verify_twists()
