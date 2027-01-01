"""Certify diameter exclusions in a continuous momentum box at the K point.

The matrix comparisons use exact integers after a floating search for a
Gram factor. See docs/directions.md for the interpolation bound.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import numpy as np

from quantum_ruler.spectra import cos_range

# Units of the two triangular reciprocal primitive vectors.
RADIUS = Q(1,40)
UNIT = 1 << 20
SCALE = UNIT**2
# Use the best verified bound applicable to each case.
GOALS = {(3,7):Q('2.51'), (2,7):Q('3.14'), (3,9):Q('2.82'),
         (1,7):Q('4.51'), (1,9):Q('5.15'), (2,9):Q('3.42')}


def canonical(s):
    """Remove translations, swap the coordinates or invert both."""
    def origin(cloud):
        x,y = zip(*cloud)
        return tuple(sorted((a-min(x),b-min(y)) for a,b in cloud))
    return min(origin([(z*x,z*y) for x,y in t]) for t in
               (s,[(b,a) for a,b in s]) for z in [1,-1])


def clusters(squared):
    """Every pattern with at least 4 points and diameter^2 strictly below squared."""
    if type(squared) != int or not 1 <= squared <= 12:
        raise ValueError("unsupported diameter")
    def visit(s, tail):
        if len(s)>=4:
            yield canonical(s)
        for i,(x,y) in enumerate(tail):
            yield from visit(s+[(x,y)],
                             [(u,v) for u,v in tail[i+1:]
                              if (u-x)**2+(v-y)**2-(u-x)*(v-y)<squared])
    m = isqrt(4*(squared-1)//3)+1
    return sorted(set(visit([],list(product(range(m),repeat=2)))),key=lambda p:(len(p),p))


@lru_cache(None)
def interactions(n, mag, axes):
    """Matrices for twice the anisotropic spin product for each unordered pair."""
    if axes not in (2,3) or not 2 <= n <= 9 or not 0 <= mag <= n//2:
        raise ValueError("unsupported sector")
    xs = [x for x in range(1<<n) if x.bit_count()==mag]
    idx = {x:i for i,x in enumerate(xs)}
    # Sparse records. Off-diagonal exchange coefficient 1, diagonal ±1/2.
    ii,jj,edges,sgn = [],[],[],[]
    for k,(i,j) in enumerate(combinations(range(n),2)):
        flag = (1<<i)|(1<<j)
        col = []
        for a,x in enumerate(xs):
            opp = (x>>i ^ x>>j)&1
            col.append(1-2*opp)
            if opp:
                ii.append(a)
                jj.append(idx[x^flag])
                edges.append(k)
        sgn.append(col)
    return (np.array(sgn,dtype=np.int64).T,tuple(np.array(i,dtype=np.int64)
                                                for i in (ii,jj,edges)))


@lru_cache(None)
def scaled_cos(q):
    lo,hi = cos_range(q,q,1)
    v = round((lo+hi)*SCALE/4)*2
    if max(abs(Q(v,SCALE)-x) for x in [lo,hi]) > Q(1,10**9) or abs(v)>SCALE:
        raise ArithmeticError("cosine enclosure failed")
    return v


def matrix(n, mag, axes, c):
    """Integer matrix of the off-site part, scaled by 2^40."""
    sgn,(i,j,k) = interactions(n,mag,axes)
    h = np.zeros((len(sgn),len(sgn)),dtype=np.int64)
    if axes==3:
        np.fill_diagonal(h,sgn@(c//2))
    h[i,j] = c[k]
    return h


def prove_bound(h, target):
    """Prove target*I - h is positive by exhibiting an integer Gram matrix."""
    n = len(h)
    # All magnitudes below fit int64. Verify these conditions before multiplying.
    if not 1<=n<=126 or not 0<target<32*SCALE or np.max(np.abs(h))>20*SCALE:
        raise ValueError("outside verified arithmetic range")
    margin = -h.copy()
    margin[np.diag_indices(n)] += target
    if not np.array_equal(margin,margin.T):
        raise ValueError("asymmetric matrix")
    # Search only. Every entry of the residual is recomputed below.
    try:
        y = np.linalg.cholesky((margin-(SCALE//5000)*np.eye(n))/SCALE)
    except np.linalg.LinAlgError:
        return False
    if not np.isfinite(y).all() or np.max(np.abs(y)) >= 8:
        raise ValueError("invalid Gram candidate")
    x = np.rint(UNIT*y).astype(np.int64)
    # Dot products bounded by 126 * 64 * 2^40. Even the sum of
    # 126 residual magnitudes is < 126 * (126*64+52) * 2^40 < 2^63.
    residual = margin-x@x.T
    return bool((2*np.diag(residual) >= np.abs(residual).sum(axis=1)).all())


@lru_cache(None)
def pair_signs(n):
    """Products of dichotomic signs for a single spin direction."""
    return np.array([[a*b for a,b in combinations((1,)+u,2)]
                     for u in product((1,-1),repeat=n-1)],dtype=np.int64)


def verify_cloud(points, axes, target):
    """Subdivide a square until the integer bound covers it or the proof fails."""
    n = len(points)
    edge = [(a-u,b-v) for (a,b),(u,v) in combinations(points,2)]
    spread = sum(x*x+y*y for x,y in edge)
    sectors = (n//2,) if axes==3 else range(n//2+1)
    # Both maximum two-axis and maximum three-axis values are reduced by
    # spin inversion. For the rotation scalar one central sector suffices.
    total = 0
    for k in (1,2,4,8,16):
        step = 2*RADIUS/k
        err = Q(10*spread,n)*step**2+(n-1)*Q(1,10**9)
        raw = (target-1-err)*Q(n*axes,4)
        if raw <= 0:
            continue
        z = (raw*SCALE).__floor__()
        vals = [Q(1,3)-RADIUS+i*step for i in range(k+1)]
        ok = True
        for a,b in product(vals,repeat=2):
            c = np.array([scaled_cos(2*(u*a+v*b)) for u,v in edge],dtype=np.int64)
            if axes == 1:
                # Twice the eigenvalue of the off-site part is sum c_ij s_i s_j.
                total += 1
                if (pair_signs(n)@c).max() > 2*z:
                    ok = False
                    break
                continue
            for m in sectors:
                total += 1
                if not prove_bound(matrix(n,m,axes,c),z):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return k,total
    raise ArithmeticError(f"diameter proof failed for {points} at cap {target} and {axes} axes")


def verify_triangles():
    from quantum_ruler.geometry import constants
    data = constants()['triangular']
    if data["half_width_rlu"] != str(RADIUS):
        raise ValueError("incorrect grid")
    for (axes,s),cap in GOALS.items():
        witness = Q(data[f"{axes}:{s}"])
        if cap != witness:
            raise ValueError("incorrect comparison point")
        # One through three sites cost <= 7/3 for p >= 2 and <=3 for p = 1.
        if cap < (Q(7,3) if axes>1 else Q(3)):
            raise ValueError("small factors must be included")
        clouds = clusters(s)
        records = [verify_cloud(p,axes,cap) for p in clouds]
        print(f"diameter^2 < {s}, {axes} axes <= {cap}. Shapes by size",
              dict(Counter(map(len,clouds))), "grids",dict(Counter(k for k,_ in records)),
              "tests",sum(m for _,m in records),flush=True)
    print("PASS triangular-lattice diameter bounds",flush=True)


if __name__=='__main__':
    verify_triangles()
