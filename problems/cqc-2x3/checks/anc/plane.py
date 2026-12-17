#!/usr/bin/env python3
"""Exact product comparisons for a uniform plane, plus the scalar flag.

Standard Python, integer and rational arithmetic. The complete five-variable
calculation takes longer than the other certificates. There are no external
data files. Set --jobs to run independent interpolation slices concurrently.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, gcd, isqrt


def check(ok, what):
    if not ok:
        raise ValueError(what)


def evaluate(a, b, k, w, h, losses):
    """D, or the left side of the measurement-loss comparison."""
    X = b*(2+(1-k)*b)*(1+w)
    Z = a*(2+(1-k)*a)
    r, s = 1+a, 1-k*b
    H = r*r*X+s*s*Z
    y, u, c = H+h, r*X+s*Z, r-s
    G = s*s*a*a+r*r*b*b+2*k*r*s*a*b
    p = r*r*X*X*a*a+s*s*Z*Z*b*b-2*k*r*s*a*b*X*Z
    d = r*s*(Z*b*b-X*a*a)-k*a*b*(r*r*X-s*s*Z)
    W = (H*y-u*u-p)**2-4*u*u*p
    T = (H*G*y-G*u*u-d*d)**2-4*G*u*u*d*d
    V = ((H*G*y-G*u*u-d*d-G*X*Z*(c*c+G))**2
         -4*G*(u*d+c*G*X*Z)**2)
    M = ((y-X*(1+a)**2)*(y-X*(1-a)**2)
         *(y-Z*(1+b)**2)*(y-Z*(1-b)**2)*(y-X-Z)**2)
    L = H*H*T*M
    D = L-W*V*(y-X)**2*(y-Z)**2
    if not losses:
        return D
    A = X*a*a*(2*y+X*(6-4*a+a*a))
    B = Z*b*b*(2*y+Z*(6-4*b+b*b))
    return 3*(3-k)*y*y*(A+B)*D+(3*k-1)**2*A*B*L


@lru_cache(maxsize=None)
def matrix(n, a=0, b=1, c=1, d=0, interpolate=False):
    """Columns are coefficients after x=(a+b*t)/(c+d*t), times (c+d*t)^n.

    Interpolate from nodes 0 through n if requested, clearing n!.
    Otherwise the source entries are ordinary monomial coefficients.
    """
    rows = [[0]*(n+1) for _ in range(n+1)]
    for j in range(n+1):
        col = [1]
        scale = 1
        if interpolate:
            factors = [(a-i*c,b-i*d) for i in range(n+1) if i != j]
            den = 1
            for i in range(n+1):
                if i != j:
                    den *= j-i
            check(factorial(n)%den == 0, 'interpolation denominator')
            scale = factorial(n)//den
        else:
            factors = [(a,b)]*j+[(c,d)]*(n-j)
        for s,t in factors:
            col = [s*x+t*y for x,y in zip(col+[0],[0]+col)]
        for i,v in enumerate(col):
            rows[i][j] = scale*v
    return tuple(tuple(row) for row in rows)


def transform(values, stride, mat):
    """Apply one integer matrix along a tensor axis, in place."""
    n = len(mat)
    width = n*stride
    check(len(values)%width == 0, 'tensor size')
    rows = [[(j,x) for j,x in enumerate(row) if x] for row in mat]
    for base in range(0,len(values),width):
        for start in range(base,base+stride):
            v = values[start:base+width:stride]
            if any(v):
                values[start:base+width:stride] = [
                    sum(v[j]*x for j,x in row) for row in rows]


def flag():
    # x=2B and y=3t in the piecewise quadratic of the paper.
    for i,(left,right) in enumerate(((0,2),(2,3),(3,6))):
        data = [[],[],[]]
        for x in range(5):
            for y in range(5):
                u = (6-x)**2
                v = (6-2*x)**2 if i<2 else 0
                w = (6-3*x)**2 if i<1 else 0
                s = (6-y*x)**2
                # 648 times the three coefficients, in ascending order.
                c0 = -1296+9*(u+v+w+36)+648*x-54*y*x*x
                c1 = 18*u+6*w+432-36*s
                c2 = 9*u+w+144-6*y*s
                for row,val in zip(data,(c0,c2,4*c0*c2-c1*c1)):
                    row.append(val)
        for row in data:
            transform(row,1,matrix(4,0,1,1,1,True))
            transform(row,5,matrix(4,left,right,1,1,True))
            check(min(row)>=0,'flag coefficient')
    print('Flag inequality verified on three rectangles.')


def grid_slice(args):
    """At fixed integer k interpolate in a,b,w,h, in that order of storage."""
    losses,k = args
    n,W,H = (36,15,11) if losses else (28,12,8)
    v = [evaluate(a,b,k,w,h,losses) for a in range(n+1) for b in range(n+1)
         for w in range(W+1) for h in range(H+1)]
    stride = scale = 1
    for degree in (H,W,n,n):
        transform(v,stride,matrix(degree,interpolate=True))
        stride *= degree+1
        scale *= factorial(degree)
    check(stride==len(v), "grid size")
    ans = {}
    for i,t in enumerate(v):
        if t:
            j,h = divmod(i,H+1)
            j,w = divmod(j,W+1)
            a,b = divmod(j,n+1)
            q,rem = divmod(t,scale)
            check(rem==0, "grid denominator")
            if losses:
                check(h<=10 and w+h<=15 and 19<=a+b+h<=72, "large grid degrees")
            else:
                check(h<=6 and w<=11 and a+b<=56, "small grid degrees")
            ans[h,w,a,b] = q
    return ans


def grid(losses, schedule):
    K = 51 if losses else 40
    values = {}
    for k,data in enumerate(schedule(grid_slice, [(losses,j) for j in range(K+1)])):
        for key,q in data.items():
            if key not in values:
                values[key] = [0]*(K+1)
            values[key][k] = q
        if k%10==0 or k==K:
            print("  Interpolated through k =", k, "of", K, flush=True)
    return values


def to_powers(values):
    """Recover exact k powers, including the low-degree cancellations."""
    K = 51
    m = matrix(K,interpolate=True)
    scale = factorial(K)
    for key,x in values.items():
        h,w,a,b = key
        d = a+b+h-19
        v = [sum(c*t for c,t in zip(row,x)) for row in m]
        check(all(t%scale==0 for t in v), "angular denominator")
        check(not any(v[d+1:]), "negative power after normalization")
        values[key] = [v[i]//scale for i in range(min(d,K)+1)]


def angular_columns(values, end):
    """Small interval in k, or normalized variables with u=1/k.

    The normalization on the second interval is
        5^10 u^(-19) P(ua,ub,1/u,w,4uh/5).
    The degree in u is a+b+h-19-j on the source monomial with
    powers (a,b,j,w,h). Here a,b,h in that degree formula are exponents.
    """
    cols = []
    angles = 54 if end else 41
    mat = matrix(53,5,end,4,4) if end else matrix(40,0,1,3,3,True)
    for key,x in values.items():
        h,w,a,b = key
        if end:
            d = a+b+h-19
            factor = 4**h*5**(10-h)
            cols.append([factor*sum(row[d-i]*t for i,t in enumerate(x))
                         for row in mat])
        else:
            cols.append([sum(t*c for c,t in zip(x,row)) for row in mat])
    for i in range(angles):
        v = [col[i] for col in cols]
        g = max(1,gcd(*v))
        yield i,{key:t//g for key,t in zip(values,v) if t}


def small_sector(data, side):
    # (a,b)=(mt,m) or (m,mt), m in [0,3/2], t in [0,1].
    n = max(a+b for h,w,a,b in data)
    m = max((a,b)[side] for h,w,a,b in data)
    W,H = 11,6
    u = H+1
    t = (W+1)*u
    s = (m+1)*t
    v = [0]*((n+1)*s)
    for (h,w,a,b),q in data.items():
        v[(a+b)*s+(a,b)[side]*t+w*u+h] = q
    transform(v,t,matrix(m,0,1,1,1))
    transform(v,s,matrix(n,0,3,2,2))
    shift = s+t+u-1
    triples = 0
    for i,z in enumerate(v):
        if z < 0:
            x,y,w,h = i//s,i//t%(m+1),i//u%(W+1),i%u
            check(0<x<n and 0<y<m and 0<w<W and 0<h<H, "triple indices")
            p,q = v[i+shift],v[i-shift]
            check(p>0 and q>0 and 4*p*q>=z*z, "triple positivity")
            v[i+shift] = v[i-shift] = v[i] = 0
            triples += 1
    check(min(v)>=0,"small sector remainder")
    return triples


def small_slice(args):
    i,data = args
    return [small_sector(data,side) for side in (0,1)]


def small_check(schedule):
    print("No loss required. Interpolating D.", flush=True)
    data = grid(False,schedule)
    stats = list(schedule(small_slice,angular_columns(data,0)))
    check(len(stats)==41, "small slice count")
    print("Small angles verified on both sectors. Triples", list(map(sum,zip(*stats))),
          flush=True)


# The remaining signs use small univariate tests followed by AM-GM pairs.
# The order of the four variables throughout is (a,b,w,h).
SHORT = ((1,0,1,-1),(0,0,0,1),(1,-1,0,0),(1,-1,1,-1),(1,0,0,-1))
LONG = ((1,0,1,-1),(0,0,0,-1),(0,0,1,-1),(1,-1,1,-1),(1,0,0,-1),
        (1,-1,0,-1),(1,1,1,-1),(0,1,0,-1),(0,1,1,-1),(2,0,1,-1),
        (2,-1,1,-1),(0,-1,0,-1),(1,-1,0,0),(1,1,0,0),(0,0,1,0))
DEG = (36,36,15,10)
STRIDE = (37*16*11,16*11,11,1)
SIZE = 37*STRIDE[0]


def coord(i):
    return tuple(i//s%(n+1) for s,n in zip(STRIDE,DEG))


def univariate(v, depth=0):
    """Return the number of binary splits, or -1 if no proof at this depth."""
    if min(v)>=0:
        return 0
    if depth==6 or min(v[0],v[-1])<0:
        return -1
    total = 1
    for start,delta in ((0,1),(1,0)):
        mat = matrix(len(v)-1,start,1,1,delta)
        child = [sum(x*y for x,y in zip(row,v)) for row in mat]
        count = univariate(child,depth+1)
        if count<0:
            return -1
        total += count
    return total


def lines(ids, direction):
    # Partition the relevant exponents into progressions with the given step.
    step = sum(s*x for s,x in zip(STRIDE,direction))
    check(step!=0,"zero step")
    lengths = {}
    for i in ids:
        active = [(a,n,d) for a,n,d in zip(coord(i),DEG,direction) if d]
        back = min((a if d>0 else n-a)//abs(d) for a,n,d in active)
        forward = min((n-a if d>0 else a)//abs(d) for a,n,d in active)
        lengths[i-back*step] = back+forward+1
    for start,length in lengths.items():
        yield range(start,start+length*step,step)


def line_checks(v, directions, denominator):
    pending = [i for i,t in enumerate(v) if t<0]
    count = steps = 0
    for num in range(1,denominator+1):
        for d in directions:
            if not pending:
                break
            for group in lines(pending,d):
                i,j = 0,len(group)-1
                while i<j and not v[group[i]]:
                    i += 1
                while i<j and not v[group[j]]:
                    j -= 1
                ids = group[i:j+1]
                if min(v[ids[0]],v[ids[-1]])<0:
                    continue
                take = [min(v[k],v[k]*num//denominator) for k in ids]
                n = univariate(take)
                if n<0:
                    continue
                for k,t in zip(ids,take):
                    v[k] -= t
                count += 1
                steps += n
            pending = [i for i in pending if v[i]<0]
    return pending,count,steps


@lru_cache(maxsize=512)
def neighbors(radii):
    spans = [range(-r,r+1) for r in radii]
    return [step for delta in product(*spans)
            if (step := sum(u*t for u,t in zip(delta,STRIDE)))>0]


def pair_checks(v, pending):
    """Reserve integer coefficients for sums of three-term inequalities."""
    def capacity(i):
        radii = tuple(min(4,a,n-a) for a,n in zip(coord(i),DEG))
        pairs = [(i+r,i-r) for r in neighbors(radii) if v[i+r]>0 and v[i-r]>0]
        return 2*sum(isqrt(v[x]*v[y]) for x,y in pairs),pairs

    order = sorted((Fraction(capacity(i)[0],-v[i]),i) for i in pending)
    count = 0
    for _,i in order:
        q,pairs = capacity(i)
        a = -v[i]
        if q<=a:
            return -1
        for x,y in pairs:
            v[x] = v[x]*(q-a)//q
            v[y] = v[y]*(q-a)//q
        v[i] = 0
        count += len(pairs)
    return count


def nonnegative(v):
    if min(v)>=0:
        return Counter(plain=1)
    for index,(directions,denom) in enumerate(((SHORT,3),(SHORT[:2],3),(LONG,2),(LONG,3),(LONG,4))):
        u = v.copy()
        pending,n,s = line_checks(u,directions,denom)
        m = pair_checks(u,pending)
        if m>=0:
            check(min(u)>=0,"residual coefficient")
            return Counter({f"rule {index+1}":1,"lines":n,"splits":s,
                            "pair targets":len(pending),"pairs":m})
    raise ValueError("uncertified polynomial")


def large_slice(args):
    end,index,data = args
    v = [0]*SIZE
    for (h,w,a,b),t in data.items():
        v[((a*37+b)*16+w)*11+h] = t
    cuts = ((0,1,1,1),(5,8,5,5))
    counts = Counter()
    for i,cut in enumerate(cuts):
        if end==12 and i:
            continue
        x = v.copy()
        transform(x,STRIDE[1],matrix(36,*cut))
        for j,cut2 in enumerate(cuts):
            if (end==12) != (i==j==0):
                continue
            y = x.copy()
            transform(y,STRIDE[0],matrix(36,*cut2))
            try:
                counts.update(nonnegative(y))
            except ValueError as exc:
                raise ValueError((end,index,j,i)) from exc
    return counts


def large_check(schedule):
    print("With measurement losses. Interpolating P.", flush=True)
    values = grid(True,schedule)
    print("  Recovering angular powers.", flush=True)
    to_powers(values)
    stats = Counter()
    for end in (12,8):
        print("  Normalized upper endpoint", end,"/ 4", flush=True)
        columns = angular_columns(values,end)
        tasks = ((end,i,column) for i,column in columns)
        total = 0
        for i,result in enumerate(schedule(large_slice,tasks)):
            stats.update(result)
            total += 1
            if i%10==0 or i==53:
                print("  Checked through angular coefficient",i,"of 53",flush=True)
        check(total==54,"angular column count")
    print("Intermediate angles verified.",dict(stats),flush=True)


def suite(schedule, which):
    if which in ("all","flag"):
        flag()
    if which in ("all","small"):
        small_check(schedule)
    if which in ("all","large"):
        large_check(schedule)
    print("Plane checks passed for",which,flush=True)


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--part",choices=("all","flag","small","large"),default="all")
    args = parser.parse_args()
    check(args.jobs>0,"job count")
    if args.jobs==1:
        suite(map,args.part)
    else:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            suite(pool.map,args.part)
