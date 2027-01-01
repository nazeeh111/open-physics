"""Sharp magnetization bounds and a genuine four-spin marginal witness."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, lcm
from .geometry import down, up


def sqrt_upper(x):
    if not isinstance(x,Q) or x<0:
        raise ValueError("need a nonnegative rational radicand")
    k=10**12
    t=isqrt((x*k*k).__floor__())
    return Q(t+(t*t*x.denominator<x.numerator*k*k),k)


def polarization(m, dot=None, axial=False):
    """Covers a disjoint matching. m is the minimum fraction of saturation."""
    if not isinstance(m,Q) or not 0<=m<=1 or type(axial) is not bool:
        raise ValueError("expected a spin polarization lower bound between zero and one")
    upper=1-m if axial else min(Q(1),sqrt_upper(1-m*m))
    out=dict(polarization_lower=str(m),axial=axial,mean_concurrence_upper=up(upper,9))
    if dot is not None:
        if not isinstance(dot,Q):
            raise TypeError("the dot-product upper bound must be rational")
        f=max(Q(0),Q(1,4)-dot)
        if f>1-m:
            raise ValueError("singlet and magnetization lower bounds are incompatible")
        lo=max(Q(0),f-sqrt_upper((1-f)**2-m*m))
        out.update(dot_upper=str(dot),mean_concurrence_lower=down(lo,9))
    return out


def _matrix(n, bonds, z, x, offset=Q(0)):
    """Construct a real spin-half Hamiltonian in the longitudinal basis."""
    if not 1<=n<=4:
        raise ValueError("small cluster only")
    a=[[Q(0)]*(1<<n) for _ in range(1<<n)]
    for i,row in enumerate(a):
        bits=[1 if i&(1<<b) else -1 for b in range(n)]
        row[i]=offset+sum(s*t/2 for s,t in zip(bits,z,strict=True))
        for b,w in enumerate(x):
            row[i^(1<<b)] += w/2
        for u,v,w in bonds:
            row[i] += w*bits[u]*bits[v]/4
            if bits[u]!=bits[v]:
                row[i^(1<<u)^(1<<v)] += w/2
    if any(row[j]!=a[j][i] for i,row in enumerate(a) for j in range(len(a))):
        raise ArithmeticError("bad spin matrix")
    den=lcm(*(entry.denominator for row in a for entry in row))
    return den, [[int(r*den) for r in row] for row in a]


def _above(m, t):
    """Exact leading minors of the matrix minus t I, with fraction-free elimination."""
    den,a=m
    b=[[t.denominator*x for x in row] for row in a]
    n=len(b)
    for i in range(n):
        b[i][i]-=den*t.numerator
    prev=1
    for k in range(n):
        diag=b[k][k]
        if diag<=0:
            return False
        for i in range(k+1,n):
            for j in range(i,n):
                val,rem=divmod(diag*b[i][j]-b[i][k]*b[k][j],prev)
                if rem:
                    raise ArithmeticError("non-exact matrix division")
                b[i][j]=b[j][i]=val
        prev=diag
    return True


def _bottom(m):
    den,a=m
    scale=10**5
    lo=-(1+max(sum(map(abs,row)) for row in a)//den)*scale
    hi=(max(a[i][i] for i in range(len(a)))//den+1)*scale
    while hi-lo>1:
        mid=(hi+lo)//2
        if _above(m,Q(mid,scale)):
            lo=mid
        else:
            hi=mid
    if not _above(m,Q(lo,scale)):
        raise ArithmeticError("uncertified bottom")
    return Q(lo,scale)


def _parallel(j,r,h,x):
    """Energy per two-rung operator for a product across the two rungs."""
    d=max(Q(0),j-r*(1-x*x)/2)
    return -3*r/4-d*d/(2*j)-(h-r*x)**2/(4*j)


def _trimer(j,r,h,x,z):
    # Spin 0 in a pure state with Bloch vector (x,0,z).
    return _matrix(3,[(0,2,j),(1,2,r/2)],
                   [r*z/4-h/2,j*z/2-h/2,-h/2],[r*x/4,j*x/2,Q(0)],-h*z/4)


def _vertices():
    """Vertices of a rational polygon containing the circle, up to x reversal."""
    for i in range(4):
        u,v=Q(i,4),Q(i+1,4)
        yield (u+v)/(1+u*v), (1-u*v)/(1+u*v)
        yield (u+v)/(1+u*v),-(1-u*v)/(1+u*v)


@lru_cache(None)
def costs(j,r,h):
    """Lower energy per spin, biseparable then unrestricted, for the test operator."""
    if any(type(z)!=Q or z<=0 for z in (j,r)) or type(h)!=Q or h<0:
        raise ValueError("use positive spin couplings and nonnegative field")
    # Exhaustion is unnecessary. Every grid point is itself a valid lower bound.
    xs=[Q(i,100) for i in range(101)]
    across_rungs=max(_parallel(j,r,h,x) for x in xs)
    across_legs=max(_parallel(r/2,2*j,h,x) for x in xs)
    diagonal=-(r+2*j)/4-h*h/(2*(r+2*j))
    bisep=min(across_rungs,across_legs,diagonal)
    for x,z in _vertices():
        m=_trimer(j,r,h,x,z)
        if not _above(m,bisep):
            bisep=min(bisep,_bottom(m))
    full=_matrix(4,[(0,1,r/2),(2,3,r/2),(0,2,j),(1,3,j)],[-h/2]*4,[Q(0)]*4)
    return bisep/2,_bottom(full)/2


def weight(upper,b,g):
    if upper<g:
        raise ValueError("limit below a certified physical floor")
    if b<=g:
        return Q(0)
    return max(Q(0),(b-upper)/(b-g))


def direct(upper, j=Q("3.54"), r=Q("12.67"), h=Q("9.5")):
    """Test j*leg_dot+r*rung_dot/2-h*magnetization_per_rung/2 against biseparability."""
    if not isinstance(upper,Q):
        raise TypeError("need an exact upper bound")
    b,g=costs(j,r,h)
    p=weight(upper,b,g)
    return dict(leg=str(j),rung=str(r),field_energy=str(h),observable_upper=str(upper),
                biseparable_lower=down(b,9),unrestricted_lower=down(g,9),
                genuine_four_spin_fraction_lower=down(p,8),
                test="excluded" if p>0 else "unresolved")
