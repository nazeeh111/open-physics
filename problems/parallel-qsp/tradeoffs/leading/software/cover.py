#!/usr/bin/env python3
"""Integer cover for one weighted endpoint with three complex root locations.

Usage: python3 -BSO software/cover.py
The lower and upper logarithms are constructed with integer arithmetic.
Each point or triangle of weights is checked on all the indicated boxes.
"""
from functools import lru_cache
from fractions import Fraction as Rational
from itertools import product

UNIT = 1 << 20
SCALE = 1 << 17
GRID = 1 << 11
SHIFT = GRID.bit_length() - 1
LOG_SHIFT = 2 * (SCALE.bit_length() - 1)
STEP = UNIT // SCALE


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def log_table():
    """Lower bound on UNIT*log(j/GRID). The error is less than two."""
    last = Rational(1, 3)
    require(2 * UNIT * last**21 / (21 * (1 - last**2)) < 1, 'log tail')
    result = []
    for j in range(GRID, 2 * GRID + 1):
        t = Rational(j - GRID, j + GRID)
        total = 2 * UNIT * sum(t**i / i for i in range(1,21,2))
        result.append(total.numerator // total.denominator)
    return result


LOG = log_table()
LN2 = LOG[-1]


def log_low(k, shift=0):
    """Lower integer bound on UNIT*log(k/2^shift), for positive k."""
    b = k.bit_length() - 1
    e = b - shift
    return LOG[((k << SHIFT) >> b) - GRID] + e*(LN2 + 2 if e < 0 else LN2)


def dist_high(k):
    """Upper log distance from a squared distance in SCALE units."""
    b = k.bit_length() - 1
    e = b - LOG_SHIFT
    i = ((k << SHIFT) >> b) - GRID
    return (LOG[i + 1] + 3 + e*(LN2 if e < 0 else LN2 + 2)) // 2


def dist_low(k):
    return log_low(k, LOG_SHIFT) // 2


def deltas(odd, weights, H, cutoff):
    """Exponent changes of sufficient sublists and their negative parts."""
    for j in range(3):
        if odd < 0:
            # Choose the extra copy at j or decrease j by three if possible.
            yield tuple(1 if i == j else -1 for i in range(3))
            if min(v[j] for v in weights) * cutoff > H:
                yield tuple(-3 if i == j else 1 for i in range(3))
        elif j == odd:
            yield tuple(-1 if i == j else 0 for i in range(3))
        else:
            yield tuple(1 if i == odd else -2 if i == j else 0 for i in range(3))


def radius(odd, cutoff):
    """Outward rounded common bound on distances to the three probes."""
    for j in range(1, 65):
        if odd < 0:
            if 27*cutoff*j**3 >= 4*64*(128+j)**2 and j*cutoff >= 64:
                return j*(SCALE//64)
        elif (27*cutoff*j)**2 >= 4*64**2*(54*cutoff+4):
            return j*(SCALE//64)
    raise ArithmeticError('radius')


def available(t, weights, H, threshold, delta, change, cutoff, left, right, depth):
    """True if this time interval has not been excluded for this selection."""
    uppers = []
    ratio, check_ratio = delta, True
    gain = delta
    for (a,b,c,d), change_i in zip(t,change):
        far = max(b-left, right-a)
        upper = dist_high(far*far + d*d)
        uppers.append(upper)
        gain += change_i*upper
        if change_i > 0:
            ratio += change_i*upper
        elif change_i < 0:
            near = max(0, a-right, left-b)
            k = near*near + c*c
            if k:
                ratio += change_i*dist_low(k)
            else:
                check_ratio = False
    if check_ratio and ratio <= 0:
        return False
    # Maximizing an affine or convex upper bound over the triangle.
    u,v,w = uppers
    limit = threshold + H*left*STEP
    for i,j,k in weights:
        base = i*u + j*v + k*w - limit
        if gain >= 0:
            possible = base*cutoff + H*gain > 0
        else:
            possible = any(base*(-e) + h*gain > 0
                           for e,h in zip(change,(i,j,k)) if e < 0)
        if possible:
            break
    else:
        return False
    if depth == 0:
        return True
    mid = (left + right)//2
    return (available(t,weights,H,threshold,delta,change,cutoff,left,mid,depth-1)
            or available(t,weights,H,threshold,delta,change,cutoff,mid,right,depth-1))


def lower(box,weights,H):
    """One common lower bound for the full weighted norm on the box."""
    best = -H * (UNIT + LN2 + 2)
    for t in range(0, 2*SCALE+1, SCALE//8):
        row=[]
        for a,b,c,d in box:
            s = max(0,a-t,t-b)
            y = s*s+c*c
            if not y:
                break
            row.append(dist_low(y))
        else:
            x,y,z = row
            best = max(best, min(i*x+j*y+k*z for i,j,k in weights)-H*t*STEP)
    return best


def check(odd, weights, cutoff, max_depth=72):
    """Check a point or triangle of weights, sorted by real projection."""
    H = sum(weights[0])
    require(all(min(v) >= 0 and sum(v) == H for v in weights), 'simplex')
    delta = 2*(LN2 + 2) - log_low(27*cutoff)
    changes = list(deltas(odd,weights,H,cutoff))
    h = radius(odd,cutoff)
    stack = [([(-h,2*SCALE+h,0,h)] * 3,0)]
    width = [1+max(v[j] for v in weights) for j in range(3)]
    count = deepest = 0
    while stack:
        box,d = stack.pop()
        count += 1
        deepest = max(deepest,d)
        # Impose the order of real parts.
        x0 = max(box[0][0],box[1][0])
        x1 = min(box[2][1],box[1][1])
        box[0] = (box[0][0],min(box[0][1],x1),*box[0][2:])
        box[1] = (x0,x1,*box[1][2:])
        box[2] = (max(x0,box[2][0]),*box[2][1:])
        if any(a>b for a,b,_,_ in box):
            continue
        v = lower(box,weights,H)
        if any(not available(box,weights,H,v,delta,e,cutoff,0,2*SCALE,10)
               for e in changes):
            continue
        if d>=max_depth:
            raise ArithmeticError(('unresolved',cutoff,weights,odd,box,count,deepest))
        # Any positive-width bisection is valid. Prefer influential coordinates.
        _,i,k = max(((weight*(row[k+1]-row[k]))**2 * width[i],i,k)
                    for i,row in enumerate(box) for k,weight in ((0,10),(2,7)))
        row = box[i]
        require(row[k+1]-row[k] > 1, ('resolution',box))
        mid = (row[k]+row[k+1])//2
        for pos in (k,k+1):
            fresh = list(box)
            fresh[i] = row[:pos]+(mid,)+row[pos+1:]
            stack.append((fresh,d+1))
    return count,deepest


def triangles(H):
    """Barycentric triangles cut out by the grid of mesh 1/H."""
    for sign in (1,-1):
        lo = int(sign < 0)
        for x in range(lo,H):
            for y in range(lo,H-sign-x-lo+1):
                z = H-sign-x-y
                m = (x,y,z)
                yield tuple(tuple(m[j]+sign*int(i==j) for j in range(3))
                            for i in range(3))


def counts(T,odd):
    first = [1 if odd<0 or i==odd else 2 for i in range(3)]
    for a in range(first[0],T,2):
        for b in range(first[1],T-a,2):
            c = T-a-b
            if c>=first[2] and (c-first[2])%2==0:
                yield ((a,b,c),)


def run(odd,cutoff=25,mesh=24,tail=True):
    total = peak = cells = 0
    for T in range(5,cutoff,2):
        for weights in counts(T,odd):
            n,d = check(odd,weights,T)
            cells += 1
            total += n
            peak = max(peak,d)
    print('finite',odd,cutoff,cells,total,peak,flush=True)
    if not tail:
        return
    total = peak = cells = 0
    for weights in triangles(mesh):
        n,d = check(odd,weights,cutoff)
        cells += 1
        total += n
        peak = max(peak,d)
    require(cells==mesh**2,'mesh')
    print('tail',odd,cutoff,mesh,cells,total,peak,flush=True)


if __name__=='__main__':
    for pattern in (-1,0,1,2):
        run(pattern)
