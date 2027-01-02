"""Verify every nodal inequality, seam, reference flux and divergence price."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from pathlib import Path
from struct import iter_unpack
import lzma

import mesh as m
from mesh import c, ZERO, UNIT


BOX = 10**6
HERE = Path(__file__).resolve().parent


def read_fields(path,n):
    count = len(m.nodes(6*n))
    raw = lzma.decompress(path.read_bytes())
    assert len(raw) == 8*count*5*3*4
    values = iter_unpack('<iii',raw)
    return [[tuple(next(values) for _ in range(5))+(ZERO,) for _ in range(count)] for _ in range(8)]


def check_constraints(data,n,Y):
    N = 6*n
    ids = m.index(N)
    pairs = tuple(combinations(range(6),2))
    bound = 0
    points = {}
    for (z,_,_,_),F0 in zip(data,Y,strict=True):
        for w in F0:
            for i,j in pairs:
                a,b,d = w[i]
                x,y,t = w[j]
                v = (a-x)**2+(b-y)**2+(d-t)**2
                if v>bound:
                    bound=v
        assert bound <= UNIT**2
        for g in c.GROUP:
            for u,v in m.outer(N):
                k,sites = m.seam(z,g,N,u,v)
                values = F0[ids[u,v]]
                # All absent entries are zero, including any name that
                # does not occur in the other incident chart.
                q = tuple(sorted((site,c.ortho(g,w)) for site,w in zip(sites,values[:5],strict=True)
                                 if w != ZERO))
                assert points.setdefault(k,q) == q, (k,points[k],q)
    assert len(points) == 46 + 92*(N-1) + 54 + 276*(N-1)
    return bound,len(points)


@cache
def exps_dict(d):
    return {c.idx(t):c.multi(t) for t in c.exps(d)}


def cofactor_boxes(control,q,X,J,offset):
    """Enclose the three columns of the inverse transpose of (X,X_x,X_y).

    Here the actual position relative to the selected site is X/q.
    The remaining two columns are the same for the rescaled parameters
    r grad(x) and r grad(y), respectively.
    """
    def cross(A,B):
        return [c.combine([(1,c.prod(A[i],B[j])),(-1,c.prod(A[j],B[i]))])
                for i,j in [(1,2),(2,0),(0,1)]]
    mon = exps_dict(6)
    V = [c.combine([(1,P),(-k*q//2,mon)]) for P,k in zip(X,offset,strict=True)]
    D = c.pair(V,J)
    assert q%2==0 and set(D)==set(exps_dict(16))
    assert all(t>0 for t in D.values()) if offset==ZERO else all(t<0 for t in D.values())
    U = dict(zip(c.exps(6),control,strict=True))
    def derivative(a):
        def val(t,j,k):
            return U[tuple(x+(l==j) for l,x in enumerate(t))][k]
        return [{c.idx(t):6*c.multi(t)*(val(t,a,k)-val(t,0,k)) for t in c.exps(5)}
                for k in range(3)]
    def limits(B,d):
        K = c.prod(B,exps_dict(16-d))
        vals = [K.get(a,0)*q*BOX//b for a,b in D.items()]
        return min(vals),max(vals)+1
    return ([limits(A,10) for A in J]
            + [limits(A,11) for A in cross(derivative(2),V)+cross(V,derivative(1))])


def cost(A,B,C,side,boxes,normalization):
    # The signed difference uses the selected owner minus the alternative.
    # All upper estimates include the option of a zero field.
    best = 0
    x,y,z = boxes[:3]
    def subtract(p,q):
        return (p[0]-q[0],p[1]-q[1],p[2]-q[2])
    for alt in range(6):
        if alt==side:
            continue
        p,q,r = subtract(A[side],A[alt]),subtract(B[side],B[alt]),subtract(C[side],C[alt])
        du,dv = subtract(q,p),subtract(r,p)
        a = max(i*x[i>=0] + j*y[j>=0] + k*z[k>=0] for i,j,k in (p,q,r))
        for i,(lo,hi) in zip(du+dv,boxes[3:],strict=True):
            b = i*normalization
            a += b*(hi if b>=0 else lo)
        if a>best:
            best=a
    return best


def flux(q,J,values,n):
    """Exact flux over one original polynomial patch."""
    stencil,den = m.stencil(n)
    A = [m.power_coefficients(v,10) for v in J]
    # Sum the moment vectors against the nodal jump.
    diff = [c.sub(row[0],row[1]) for row in values]
    val = sum(c.dot((c.dot(row,w) for row in A), y) for w,y in zip(stencil,diff,strict=True))
    return F(val,den*q*q*UNIT)


def verify(path,n,debug):
    assert __debug__ and 1 <= n <= 128
    Y = read_fields(path,n)
    data = m.get_data()
    norm,nodes = check_constraints(data,n,Y)
    print('Patches per fan',36*n*n,'nodes in eight lists',8*len(Y[0]))
    print('Common nodes in the lift modulo periods',nodes)
    print('Maximum squared pair norm x 10^18',norm,flush=True)
    Q = F()
    mx = 0
    for f,(entry,field) in enumerate(zip(data,Y,strict=True)):
        z,mult,_,_ = entry
        val = F()
        worst = (0,)
        for h,idx in enumerate(m.charts(n)):
            values = [field[k] for k in idx]
            q,control,X,J = m.patch_geometry(entry,h)
            val += flux(q,J,values,n)
            for side,offset in enumerate([ZERO,z[1]]):
                boxes = cofactor_boxes(control,q,X,J,offset)
                for a,b,r,s in m.cells(n):
                    loss = cost(values[a],values[b],values[r],side,boxes,n*s)
                    if loss>worst[0]:
                        worst = loss,h,side,idx[a],idx[b],idx[r]
        Q += mult*val
        mx = max(mx,worst[0])
        if debug:
            print('Family',f,'flux',float(val),'loss',worst[0]/(UNIT*BOX),worst[1:],flush=True)
    print('Fine triangles including all images',276*36*n*n)
    print('Full reference flux lower x 10^15',Q*10**15//4)
    print('Divergence price upper x 10^15',mx)
    return Q/4,F(mx,UNIT*BOX)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('table',type=Path)
    parser.add_argument('--debug',action='store_true')
    opt=parser.parse_args()
    verify(opt.table,opt.n,opt.debug)
