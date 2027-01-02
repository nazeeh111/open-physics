"""Independent exact replay of the radial patch-field certificate.

Run python3 -I -B independent.py 12 /path/to/trial12.xz.
Uses only Python's standard library and checks/area_independent.py.
The field and geometry are external inputs. No optimizer, primary verifier,
mesh tables, homogeneous polynomial code or transcript is imported.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
import lzma
from math import comb, factorial, lcm
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions before running the certificate')
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'checks'))
import area_independent as a

ZERO=(0,0,0)
UNIT=10**9
ROUND=10**6
DISPLAY=UNIT*ROUND


@cache
def tri(n):
    return tuple((i,k-i) for k in range(n+1) for i in range(k+1))


def number(n,i,j):
    """Serialization uses rows of lengths n+1,n,...,1."""
    assert 0<=i and 0<=j and i+j<=n
    return i*(2*n+3-i)//2+j


def faces(n):
    # Iterate triangles by row of constant i+j. The reversed ones have
    # (-1/n,0), (0,-1/n) as their two local chart directions.
    for i,j in tri(n-1):
        yield i,j,1
        if i+j<n-1:
            yield i+1,j+1,-1


def read_input(n,path):
    data=path.read_bytes()
    raw=lzma.decompress(data,format=lzma.FORMAT_XZ)
    count=(6*n+1)*(6*n+2)//2
    values=array('i')
    values.frombytes(raw)
    assert values.itemsize==4 and len(values)==8*count*15
    if sys.byteorder=='big':
        values.byteswap()
    print('Field xz SHA256',sha256(data).hexdigest())
    print('Field raw SHA256',sha256(raw).hexdigest())
    ans=[]
    start=0
    for _ in range(8):
        tab=[]
        for _ in range(count):
            q=values[start:start+15]
            start+=15
            tab.append(tuple(zip(q[0::3],q[1::3],q[2::3]))+(ZERO,))
        ans.append(tab)
    return ans


def read_geometry():
    blob=(ROOT/'investigations/refinement/graded66.json').read_bytes()
    print('Graded geometry SHA256',sha256(blob).hexdigest())
    obj=json.loads(blob)
    q=obj['scale']
    assert type(q) is int and q==10**13
    assert obj['subdivisions']==6 and obj['degree']==6 and len(obj['fans'])==8
    out=[]
    for (origin,axis,e,f),ctrl in obj['fans']:
        assert len(ctrl)==703 and all(len(v)==3 and all(type(k) is int for k in v) for v in ctrl)
        x,d=tuple(origin),tuple(axis)
        e,f=frozenset(map(tuple,e)),frozenset(map(tuple,f))
        assert len(e)==len(f)==4 and len(e&f)==3 and ZERO in e&f and d in e&f
        assert x in a.sites and a.site(a.add(x,d)) in a.sites[2:]
        out.append((x,d,e,f,ctrl))
    return q,out


def transformations(entry):
    """Act on the actual doubled lattice. The last two sets keep file order."""
    origin,normal,left,right,_=entry
    for axes in permutations(range(3)):
        parity=sum(axes[i]>axes[j] for i in range(3) for j in range(i+1,3))%2
        for s in product((1,-1),repeat=3):
            def transform(t,s=s,p=axes):
                return (s[0]*t[p[0]],s[1]*t[p[1]],s[2]*t[p[2]])
            x=a.site(a.add(transform(origin),(2*parity,)*3))
            d=transform(normal)
            e,f=frozenset(map(transform,left)),frozenset(map(transform,right))
            orientation=s[0]*s[1]*s[2]*(-1)**parity
            yield x,d,e,f,orientation,transform


def occurrences(data):
    """Recover all fan multiplicities from unweighted Voronoi incidences."""
    missing=a.skeleton()
    result=[]
    for entry in data:
        images=set()
        for x,d,e,f,sign,_ in transformations(entry):
            l,r=(e,f) if sign==1 else (f,e)
            images.add((x,d,l,r))
            images.add((a.site(a.add(x,d)),a.mul(-1,d),
                        frozenset(a.sub(v,d) for v in r),
                        frozenset(a.sub(v,d) for v in l)))
        assert images<=missing and len(images)%2==0
        missing.difference_update(images)
        result.append(len(images)//2)
    assert not missing and sum(result)==276
    print('Fan multiplicities',*result,flush=True)
    return result


def nodal_bound(table):
    best=0
    for chart in table:
        for row in chart:
            for (x,y,z),(p,q,r) in combinations(row,2):
                d=(x-p)**2+(y-q)**2+(z-r)**2
                if d>best:
                    assert d<=UNIT**2,'pair norm over one'
                    best=d
    return best


def incidence(x,d,e,f):
    """Formal barycentric vertices and node label names, in one common lift."""
    central=(x,a.add(x,d))
    el=tuple(sorted(a.add(x,k) for k in e))
    er=tuple(sorted(a.add(x,k) for k in f))
    common,=(set(el)&set(er))-set(central)
    left,=set(el)-set(er)
    right,=set(er)-set(el)
    return (tuple(sorted(central)),el,er),central+(common,left,right)


def seam_check(data,table,n):
    """Glue by the three incidence groups of a fan, modulo one lattice period.

    Nonzero barycentric coefficients select groups. Translation uses the
    least site in their union, including sites outside the two wall labels.
    Each nonzero vector is compared together with its actual lifted site.
    """
    N=6*n
    cache_nodes={}
    counts=Counter()
    redundant=0
    for chart,entry in zip(table,data,strict=True):
        distinct={}
        for x,d,e,f,sign,rot in transformations(entry):
            groups,names=incidence(x,d,e,f)
            for active in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]:
                take=tuple(i for i,b in enumerate(active) if b)
                least=min(min(groups[i]) for i in take)
                base=a.sub(least,a.site(least))
                vert=tuple(tuple(a.sub(p,base) for p in groups[i]) for i in take)
                targets=tuple(a.sub(p,base) for p in names)
                if len(take)==3:
                    key=tuple(sorted(vert))
                    rev=vert[1]>vert[2]
                    # A stabilizer can give the same fan twice. Check all
                    # interior values after identifying its two endpoints.
                    if key not in distinct:
                        distinct[key]=rev,targets,rot
                        continue
                    rev0,other,rot0=distinct[key]
                    redundant+=1
                    for i,j in tri(N-3):
                        u,v=i+1,j+1
                        idx=number(N,u,v)
                        alt=number(N,v,u) if rev0!=rev else idx
                        one={p:rot(q) for p,q in zip(targets,chart[idx]) if q!=ZERO}
                        two={p:rot0(q) for p,q in zip(other,chart[alt]) if q!=ZERO}
                        assert one==two,('interior image disagreement',idx,alt)
                    continue
                for k in (range(1,N) if len(take)==2 else (N,)):
                    weights=[0,0,0]
                    weights[take[0]]=k
                    weights[take[-1]]+=N-k
                    idx=number(N,*weights[1:])
                    key=tuple(sorted(zip((weights[i] for i in take),vert,strict=True)))
                    values={p:rot(q) for p,q in zip(targets,chart[idx]) if q!=ZERO}
                    if key in cache_nodes:
                        assert cache_nodes[key]==values,('seam disagreement',idx,key)
                    else:
                        cache_nodes[key]=values
                        counts[tuple(sorted(map(len,vert)))]+=1
        assert distinct
    assert counts==Counter({(2,):54,(4,):46,(2,4):276*(N-1),(4,4):92*(N-1)})
    print('Junctions, face centers, spoke nodes, arc nodes',
          counts[4,],counts[2,],counts[2,4],counts[4,4])
    print('Common field nodes',len(cache_nodes),'redundant fan images tested',redundant,flush=True)


def local_patch(ctrl,patch):
    i,j,e=patch
    return {(u,v):ctrl[number(36,6*i+e*u,6*j+e*v)] for u,v in tri(6)}


def coordinates(P,q,d,delta):
    # The correction touches only the interior (1,1) control of the first
    # small triangle, and only on families from a twelve-faced site.
    den=lcm(q,delta.denominator)
    shift=int(delta*den)
    X=[a.poly({uv:p[k]*(den//q)+(d[k]*shift if uv==(1,1) else 0)
               for uv,p in P.items()}) for k in a.axes]
    return den,X,a.jacobian(X)


def dot_poly(v,w):
    return a.combine(*[(1,a.prod(t,u)) for t,u in zip(v,w,strict=True)])


def correction(q,data,weights):
    # A rank-one update of the parametrization changes cone volume
    # affinely. Its derivative is the normal flux of the unit basis
    # variation because that variation vanishes on all three edges.
    B=a.poly({ij:int(ij==(1,1)) for ij in tri(6)})
    base=slope=Q()
    for (origin,d,_,_,ctrl),mult in zip(data,weights,strict=True):
        if origin not in a.sites[:2]:
            continue
        for patch in faces(6):
            P=local_patch(ctrl,patch)
            den,X,J=coordinates(P,q,d,Q())
            base+=mult*a.integral(dot_poly(X,J),16)/(3*den**3)
            if patch==(0,0,1):
                slope+=mult*a.integral_pair(B,a.combine(*zip(d,J)),16)/den**2
    assert slope>0
    return (2-base)/slope


def fine_mesh(n):
    ids=tuple(tri(n))
    lookup={x:k for k,x in enumerate(ids)}
    sub=[]
    for i,j,sign in faces(n):
        sub.append((lookup[i,j],lookup[i+sign,j],lookup[i,j+sign],sign))
    assert len(sub)==n*n
    return ids,sub


def node_integrals(n,ids,sub):
    """Generate moments by complete homogeneous polynomials in four variables.

    For a fine triangle with three integer vertices (u_k,v_k), repeat
    vertex i once. In prod_k(1-u_k x-v_k y)^(-1), the coefficient x^a y^b
    multiplied by a! b!/((a+b+3)! n^(a+b+2)) is the integral of the
    nodal hat i against u^a v^b on this triangle.
    """
    pairs=tri(10)
    D=factorial(13)*n**12
    multiplier=[factorial(i)*factorial(j)*(D//(factorial(i+j+3)*n**(i+j+2)))
                for i,j in pairs]
    by_key={v:k for k,v in enumerate(pairs)}
    prev=[(k,by_key.get((i-1,j),-1),by_key.get((i,j-1),-1))
          for k,(i,j) in enumerate(pairs) if i+j]
    def append(coeff,pt):
        x,y=pt
        out=list(coeff)
        for k,i,j in prev:
            out[k]+=x*out[i]+y*out[j]
        return out
    matrix=[[0]*len(pairs) for _ in ids]
    for p,q,r,_ in sub:
        # Final spare entry is identically zero for a negative exponent.
        row=[1]+[0]*len(pairs)
        for i in (p,q,r):
            row=append(row,ids[i])
        for i in (p,q,r):
            terms=append(row,ids[i])
            for k,b in enumerate(multiplier):
                matrix[i][k]+=b*terms[k]
    # Check reproduction of constant and affine functions for each moment.
    for k,(i,j) in enumerate(pairs):
        total=sum(row[k] for row in matrix)
        assert factorial(i+j+2)*total==D*factorial(i)*factorial(j)
        for axis,power in enumerate((i,j)):
            moment=sum(pt[axis]*row[k] for pt,row in zip(ids,matrix))
            assert (i+j+3)*moment==n*(power+1)*total
    return matrix,D


def patch_flux(den,J,local,integrals):
    hats,D=integrals
    keys=[a.key(i,j) for i,j in tri(10)]
    total=0
    for axis in a.axes:
        jump=[Y[0][axis]-Y[1][axis] for Y in local]
        for i,key in enumerate(keys):
            total+=J[axis].get(key,0)*sum(y*row[i] for y,row in zip(jump,hats))
    return Q(total,den**2*UNIT*D)


def derivative(X,key):
    # Power encoding in the independent Cartesian implementation.
    return [{k-key:v*((k//key)%128) for k,v in row.items() if (k//key)%128}
            for row in X]


def cross(v,w):
    return [a.combine((1,a.prod(v[i-2],w[i-1])),(-1,a.prod(v[i-1],w[i-2])))
            for i in a.axes]


@cache
def bern_table():
    # Tensorized binomial transform truncated on i+j<=16.
    return tuple(tuple(comb(i,j) for j in range(i+1)) for i in range(17))


@cache
def basis_weights():
    return tuple(tuple((a.key(i,j),factorial(i)*factorial(j)*factorial(16-i-j))
                       for j in range(17-i)) for i in range(17))


def controls(poly):
    """Return degree-16 Cartesian-to-Bernstein coefficients times 16!."""
    C=bern_table()
    rows=[]
    for weights in basis_weights():
        terms=[poly.get(k,0)*w for k,w in weights]
        rows.append([sum(x*y for x,y in zip(terms,C[j])) for j in range(len(terms))])
    return [sum(w*rows[k][j] for k,w in enumerate(C[i])) for i,j in tri(16)]


def side_data(X,J,den,axis,side):
    # The three dual vectors for (r,u,v) are J, X_v cross V, V cross X_u,
    # divided by the same signed V.J. Coefficients are never taken from
    # the primary homogeneous formulas. Retain their correlations.
    shift=[side*den*k//2 for k in axis]
    V=[a.combine((1,x),(-q,{0:1})) for x,q in zip(X,shift)]
    D=dot_poly(V,J)
    norm=controls(D)
    sign=1-2*side
    assert min(sign*d for d in norm)>0
    actual=sign*a.integral(D,16)/(3*den**3)
    u=derivative(X,a.key(1,0))
    v=derivative(X,a.key(0,1))
    arrays=[controls(p) for p in J+cross(v,V)+cross(V,u)]
    rows=tuple(zip(norm,*arrays,strict=True))
    assert len(rows)==153 and all(len(r)==10 for r in rows)
    # Outward boxes on the nine components, rounded at 10^-6. Matching
    # upper floors for negative denominators is important on the far side.
    boxes=[]
    for column in arrays:
        terms=[den*ROUND*b//d for b,d in zip(column,norm,strict=True)]
        boxes.append((min(terms),max(terms)+1))
    return actual,rows,boxes


def contract(row,d):
    # Coefficient row = (V.J, J, X_v cross V, V cross X_u).
    _,x,y,z,u,v,w,j,k,l=row
    a,b,c,e,f,g=d
    return u*a+v*b+w*c+j*e+k*f+l*g


def candidate_price(three,n,rows,boxes,den,best):
    # On each triangle the value field is a convex combination of
    # the three intercepts. Both gradients are exactly constant.
    x,y,z=three
    coeff=(n*(y[0]-x[0]),n*(y[1]-x[1]),n*(y[2]-x[2]),
           n*(z[0]-x[0]),n*(z[1]-x[1]),n*(z[2]-x[2]))
    il,ir=boxes[0]
    jl,jr=boxes[1]
    kl,kr=boxes[2]
    vertex=max(i*(ir if i>=0 else il)+j*(jr if j>=0 else jl)+k*(kr if k>=0 else kl)
               for i,j,k in three)
    bound=vertex+sum(c*(hi if c>=0 else lo) for c,(lo,hi) in zip(coeff,boxes[3:]))
    # Recheck any potential maximizer using simultaneous, unrounded
    # coefficients of the numerator and denominator. This is valid
    # because all the cone denominator coefficients have one sign.
    if bound<=best:
        return bound,best,False
    price=best
    mult=den*ROUND
    for row in rows:
        signed=row[0]
        xx,yy,zz=row[1:4]
        term=contract(row,coeff)
        for i,j,k in three:
            raw=(term+i*xx+j*yy+k*zz)*mult
            # Exactly directed ceiling for either sign of the determinant.
            loss=-((-raw)//signed)
            if loss>price:
                price=loss
    assert price<=bound
    return bound,price,True


def run(n,path):
    assert 1<=n<=128
    q,data=read_geometry()
    weights=occurrences(data)
    tables=read_input(n,path)
    norm=nodal_bound(tables)
    print('Nodal vectors checked against each other and zero',8*len(tables[0]))
    print('Greatest squared distance x10^18',norm,flush=True)
    seam_check(data,tables,n)
    shift=correction(q,data,weights)
    assert abs(shift)<Q(1,10**6)
    print('Reconstructed normal displacement',shift,flush=True)
    ids,sub=fine_mesh(n)
    integrals=node_integrals(n,ids,sub)
    print('Exact constant/linear hat tests',3*len(tri(10)),flush=True)
    vol=[Q(),Q()]
    total=Q()
    best=boxmax=visits=refined=0
    location=None
    for index,(entry,mult,Y) in enumerate(zip(data,weights,tables,strict=True)):
        origin,d,_,_,ctrl=entry
        family=Q()
        for i,j,sgn in faces(6):
            patch=i,j,sgn
            delta=shift if patch==(0,0,1) and origin in a.sites[:2] else Q()
            den,X,J=coordinates(local_patch(ctrl,patch),q,d,delta)
            local=[Y[number(6*n,i*n+sgn*u,j*n+sgn*v)] for u,v in ids]
            family+=patch_flux(den,J,local,integrals)
            for side in range(2):
                mass,rows,boxes=side_data(X,J,den,d,side)
                vol[side if origin in a.sites[:2] else 1]+=mult*mass
                for alt in range(6):
                    if alt==side:
                        continue
                    diffs=[(p[side][0]-p[alt][0],p[side][1]-p[alt][1],
                            p[side][2]-p[alt][2]) for p in local]
                    for v0,v1,v2,step in sub:
                        triple=diffs[v0],diffs[v1],diffs[v2]
                        bound,new,used=candidate_price(triple,n*step,rows,boxes,den,best)
                        boxmax=max(bound,boxmax)
                        visits+=1
                        refined+=used
                        if new>best:
                            location=(index,patch,side,alt,ids[v0],step)
                            best=new
        total+=mult*family
        print('Fan',index,'single flux x10^18 down',family*10**18//1,
              'running divergence ceiling x10^15',best,flush=True)
    assert vol==[2,6] and total>0
    assert visits==8*36*2*5*n*n and 0<best<=boxmax
    full=total/4
    print('Volume totals for the two site types',*vol)
    print('Fine wall triangles in all images',sum(weights)*36*n*n)
    print('Tested case count',visits,'simultaneous refinements',refined)
    print('Reduced rational flux',full)
    print('Full flux floor and ceiling x10^15',full*DISPLAY//1,-((-full*DISPLAY)//1))
    print('Separate coefficient box ceiling x10^15',boxmax)
    print('Simultaneous coefficient ceiling x10^15',best)
    print('Witness (fan, patch, owner, alternative, fine origin, sign)',location)
    return full,Q(best,DISPLAY)


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('table',type=Path)
    opt=parser.parse_args()
    run(opt.n,opt.table)
