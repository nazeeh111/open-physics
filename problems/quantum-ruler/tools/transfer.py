"""Transfer-matrix comparisons for spin-ladder pair ranges.

No diagonalization is accepted on its own. Signed integer projections,
basis and residual checks enclose the sums. All beta-grid points use
directed rounding. See docs/pairs.md for the off-grid argument.
"""
from fractions import Fraction as Q
from math import ceil, lcm

import numpy as np

from quantum_ruler.pair_grid import GRID, KINDS, read_table, validate
from tools.pressure import projected, integer_spectrum
from tools.offset_bounds import _log, verify as verify_warm


def graph(n,r,t=Q(0),z=Q(0),closed=False):
    """Exchange terms on an open section or an alternating comparison ring."""
    if (type(n) is not int or type(closed) is not bool or
        not all(type(v) is Q and v>=0 for v in (r,t,z)) or t<z*z or
        (closed and n!=8) or (not closed and (t or z or not 1<=n<=6))):
        raise ValueError("invalid ring or open section")
    d=lcm(r.denominator,t.denominator,z.denominator)
    if max(d,d*r,d*t,d*z)>200:
        raise ValueError("outside integer input guard")
    e=[(i,(i+2)%(2*n),d) for i in range(2*n if closed else 2*n-2)]
    e+=[(i,i+1,int(d*r)) for i in range(0,2*n,2)]
    if t:e+=[(2*i+a,2*((i+3)%n)+a,int(d*t)) for i in range(0,n,2) for a in (0,1)]
    if z:e+=[(2*i+a,2*((i+2)%n)+(1-a),int(d*z)) for i in range(n) for a in (0,1)]
    if closed:
        perms=[[2*(((1-i if k&2 else i)+(n//2 if k&1 else 0))%n)+(a^((k>>2)&1))
             for i in range(n) for a in (0,1)] for k in range(8)]
    else:
        perms=[[2*(n-1-i if k&2 else i)+(a^(k&1))
             for i in range(n) for a in (0,1)] for k in range(4)]
    signature=sorted((min(i,j),max(i,j),w) for i,j,w in e)
    for p in perms:
        test=sorted((min(p[i],p[j]),max(p[i],p[j]),w) for i,j,w in e)
        if test!=signature or sorted(p)!=list(range(2*n)):
            raise ArithmeticError("non-invariant coupling")
    if any([p[j] for j in v]!=perms[i^k] for i,p in enumerate(perms) for k,v in enumerate(perms)):
        raise ArithmeticError("invalid symmetry action")
    return e,perms,d


def spectrum(n,r,t=Q(0),z=Q(0),closed=False):
    """Return lower and upper spectral grids in units of 10^-7."""
    bonds,perms,d=graph(n,r,t,z,closed)
    lo,hi=[],[]
    for m in range(n+1):
        count=1 if m==n else 2
        for w,a in projected(n,m,bonds,perms):
            low,high=integer_spectrum(w,a,enclose=True)
            lo.extend([v*10**7//(4*d) for v in low]*count)
            hi.extend([ceil(v*10**7/(4*d)) for v in high]*count)
    if (not len(lo)==len(hi)==1<<(2*n) or
        min(lo)<-32*10**7 or max(hi)>32*10**7 or
        any(a>b for a,b in zip(lo,hi))):
        raise ArithmeticError("invalid spectrum")
    return lo,hi


def _step(t,upper):
    """Bound exp(-t/160000000) in units of 2^-31."""
    if type(t) is not int or not 0<=t<=64*10**7:
        raise ValueError("invalid shifted energy")
    big,levels=1<<61,28
    v=160000000<<levels
    a=((big*v+t+v-1)//(v+t) if upper else (big*(v-t))//v)
    for _ in range(levels):
        a=(a*a+(big-1 if upper else 0))//big
    return (a+((1<<30)-1 if upper else 0))>>30


def log_grid(energies,upper):
    """Return log Z bounds at beta=j/16, j=0,...,128."""
    origin=min(energies)
    if len(energies)>65536 or type(upper) is not bool:
        raise ValueError("invalid sector count or rounding direction")
    a=np.asarray([_step(x-origin,upper) for x in energies],dtype=np.int64)
    if int(a.min())<0 or int(a.max())!=1<<31:
        raise ArithmeticError("invalid first exponential step")
    w=np.full(len(a),1<<31,dtype=np.int64)
    logs=[]
    for j in range(129):
        # 65536 terms each <= 2^31. All products plus the bias are < 2^63.
        logs.append(_log(Q(int(w.sum()),1<<31),int(upper))-Q(j*origin,16*10**7))
        w=(w*a+((1<<31)-1 if upper else 0))>>31
    return logs


def sections(r):
    rows={}
    for n in range(2,7):
        low,high=spectrum(n,r)
        rows[n]=log_grid(high,False),log_grid(low,True)
    return rows



def check_sections(logs,recorded):
    for n in range(2,7):
        lo,hi=logs[n]
        a,b=recorded[n]
        if any(not a[j]<=lo[j]<=hi[j]<=b[j] for j in range(16,129)):
            raise ArithmeticError("open-section enclosure failed")


def verify():
    verify_warm()
    pressures,logs=read_table()
    for r in GRID:
        check_sections(sections(Q(r,200)),logs[r])
        print("open sections",r,"of 200",flush=True)
    for name,(t,z) in KINDS.items():
        for r in (108,124):
            e,_=spectrum(8,Q(r,200),t,z,True)
            ring=log_grid(e,True)
            if any(ring[j]/16>pressures[name][r][j] for j in range(16,129)):
                raise ArithmeticError("tilted ring pressure failed")
            print("tilted ring",name,r,"minimum energy floor",min(e),flush=True)
    validate(pressures,logs)


if __name__=="__main__":
    verify()
