"""Pure rational verification of the continuum cover, given finite pressure bounds.

The expensive reconstruction of the input bounds is in tools/transfer.py.
"""
from fractions import Fraction as Q
from math import ceil, floor
from .geometry import DATA, up, down, constants
from .spectra import read_json

GRID=tuple(range(108,125))
KINDS={'long':(Q('.35'),Q(0)), 'diagonal':(Q('.04'),Q('.20'))}
LIMIT=Q('.246')
SCALE=1<<68


def exp_bound(v,above):
    """Directed bound on SCALE*exp(v) by repeated squaring."""
    if not isinstance(v,Q) or abs(v)>64:
        raise ArithmeticError("outside normalized moment range")
    n=1<<37
    x=ceil(SCALE*n/(n-v)) if above else floor(SCALE*(n+v)/n)
    for _ in range(37):
        x=(x*x+(SCALE-1 if above else 0))//SCALE
    return x


def enough(press,r,b):
    """Convex upper on the tilted ring pressure, as a function of ratio."""
    return ((124-r)*press[108][b]+(r-108)*press[124][b])/16


def box(press,logs,coef,r,i):
    """A comparison over a whole trapezoid. All beta indices are in sixteenths.
    r is the lower ratio in units of 1/200, i is the lower beta index.
    """
    if r not in range(108,124,2) or i not in range(16,128,2):
        raise ValueError("box outside the grid")
    # (u^2-1)(2u+5u^2)^2 in ascending order.
    poly=(0,0,-4,-20,-21,20,25)
    # Use an affine majorant in (beta, beta*r). Give the two ends
    # of the beta interval the same coefficient on the second coordinate.
    left,right=Q(r,200),Q(r+2,200)
    shifts=[(enough(press,r,b)-coef*Q(b,16)*LIMIT,
             enough(press,r+2,b)-coef*Q(b,16)*LIMIT) for b in (i,i+2)]
    slope=sum((h-l)/((right-left)*Q(b,16)) for (l,h),b in zip(shifts,(i,i+2)))/2
    vs=[]
    for (l,h),b in zip(shifts,(i,i+2)):
        p=slope*Q(b,16)*(right-left)
        t=max(l,h-p)
        vs.extend([(r,b,t),(r+2,b,t+p)])
    mid=sum(t for _,_,t in vs)/4

    def test(k,b,t,part,upper):
        return sum(v*exp_bound(logs[k][j][int(upper)][b]-2*j*t,upper)
                   for j,v in enumerate(poly) if (v>0 if part else v<0))
    positives=[test(k,b,t,True,True) for k,b,t in vs]
    scores=[v+test(k,b,t,False,True) for v,(k,b,t) in zip(positives,vs)]
    # For each positive term, extract the actual interpolation weights
    # of the point from 4 times Jensen's inequality at the centroid.
    # Each upper at a vertex is multiplied by (1-weight) before negation.
    surplus=4*test(r+1,i+1,mid,True,False)-sum(positives)+min(scores)
    return Q(surplus,SCALE)


def cold(press,coef,trial):
    # A fixed trial is used between successive r breakpoints, and the
    # reference log Z / beta is decreasing in beta.
    grid=(108,Q(800,7),124)
    values=[]
    for a,b in zip(grid,grid[1:]):
        values.append(min(max((enough(press,r,128)/8+u+v*r/200)/coef
                              for r in (a,b)) for u,v in trial))
    return max(values)


def validate(pressures,logs,verbose=True):
    result={}
    trial=[tuple(map(Q,t)) for t in constants()["trials"].values()]
    total=0
    for name,(t,z) in KINDS.items():
        press=pressures[name]
        c=max(t/2,z)
        extreme=cold(press,c,trial)
        # Every positive lower bound validates a whole continuum of
        # couplings, including the gaps between all displayed grid points.
        values=[(box(press,logs,c,r,i),r,i)
                for r in range(108,124,2) for i in range(16,128,2)]
        total+=len(values)
        worst,r,i=min(values)
        result[name]=dict(cold_upper=up(extreme,10),boxes=len(values),
                          polynomial_lower=down(worst,9),corner_indices=[r,i])
        if verbose:
            print(name,result[name],flush=True)
        if worst<=0 or extreme>=LIMIT:
            raise ArithmeticError("non-neighbor comparison failed")
    if total!=896:
        raise ArithmeticError("missing pressure comparisons")
    if verbose:
        print("PASS 896 closed boxes and two low-temperature comparisons",flush=True)
    return result


UNIT=10**6


def read_table():
    raw=read_json(DATA/"ranges.json")
    if (not isinstance(raw,dict) or set(raw)!={"schema","rings","sections"} or
        raw["schema"]!="qr-log-grid/1" or set(raw["rings"])!=set(KINDS) or
        set(raw["sections"])!=set(map(str,GRID))):
        raise ValueError("invalid pressure ledger")

    def grid(line):
        if (not isinstance(line,list) or len(line)!=113 or
            not all(type(v) is int and 0<v<64*UNIT for v in line)):
            raise ValueError("invalid pressure row")
        return {i+16:Q(x,UNIT) for i,x in enumerate(line)}

    pressures={}
    for k,rows in raw["rings"].items():
        if set(rows)!={"108","124"}:
            raise ValueError("missing comparison endpoint")
        pressures[k]={int(i):grid(v) for i,v in rows.items()}
    sections={}
    for r,row in raw["sections"].items():
        if set(row)!=set(map(str,range(2,7))):
            raise ValueError("incomplete pressure row")
        sections[int(r)]={}
        for n,(low,high) in row.items():
            lo,hi=grid(low),grid(high)
            if any(lo[i]>hi[i] for i in lo):
                raise ValueError("reversed enclosure")
            sections[int(r)][int(n)]=(lo,hi)
    return pressures,sections


if __name__=="__main__":
    validate(*read_table())
