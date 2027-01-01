"""Exact four-dimensional complementary-plaquette calculation.

Uses only Python 3.11+ standard library. All sign decisions are integer
or rational. Floating-point numbers are printed for orientation only.
The finite witness is an open box with six sites per axis. It tests the
deterministic coefficient, not the large-period error bound.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd, prod
from functools import reduce


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def shift(x,j):
    return x[:j]+(x[j]+1,)+x[j+1:]


def add(row,j,v):
    row[j]=row.get(j,0)+v


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def box(n):
    V=tuple(product(range(n),repeat=4))
    E=tuple((x,i) for x in V for i in range(4) if x[i]+1<n)
    index={e:j for j,e in enumerate(E)}
    out={x:[] for x in V}
    for a,(x,i) in enumerate(E):
        out[x].append((a,-1))
        out[shift(x,i)].append((a,1))
    faces={}
    for x,i in E:
        for j in range(i+1,4):
            if (x,j) in index:
                faces[x,i,j]=(index[x,i],index[shift(x,i),j],
                              index[shift(x,j),i],index[x,j])
    # Assemble d0 d0^t + d1^t d1 directly from incidences.
    H=[{} for e in E]
    for row in list(out.values())+[
            tuple(zip(s,(1,1,-1,-1))) for s in faces.values()]:
        for i,c in row:
            for j,d in row:
                add(H[i],j,c*d)
    rows=[]
    for k,r in enumerate(H):
        columns=tuple(i for i,d in r.items() if d and i!=k)
        need(all(r[j]==-1 and E[j][1]==E[k][1] for j in columns),
             'Hodge blocks')
        rows.append((r[k],columns))

    def mul(a):
        return [d*a[i]-sum(a[j] for j in c) for i,(d,c) in enumerate(rows)]

    def source(face):
        v=[0]*len(E)
        for i,c in zip(faces[face],(1,1,-1,-1)):
            v[i]=c
        return v

    def div(a):
        return [sum(a[i]*c for i,c in row) for row in out.values()]

    return E,faces,rows,mul,source,div


def factors():
    # The path eigenvalues lie in Z[sqrt(3)]. The factors are
    # only a recipe for candidate solutions. Each residual is checked.
    values=((0,0),(1,0),(2,-1),(2,0),(2,1),(3,0))
    sums={(sum(x[0] for x in r),sum(x[1] for x in r))
          for r in product(values,repeat=4)}
    factors=[]
    for a,b in sorted(sums):
        if b==0 and a>0:
            factors.append((a,-1,0))
        if b>0:
            need((a,-b) in sums and a*a>3*b*b,'conjugates')
            factors.append((a*a-3*b*b,-2*a,1))
    return factors


def solve(H,rhs):
    v=rhs[:]
    u=[0]*len(v)
    scale=1
    for c,d,e in factors():
        w=H(v)
        u=[c*x-d*y-e*z for x,y,z in zip(u,v,w)]
        v=[c*x+d*y+e*z for x,y,z in zip(v,w,H(w) if e else w)]
        scale*=c
    need(not any(v) and H(u)==[scale*x for x in rhs], 'integer residual')
    common=reduce(gcd,u,scale)
    return [x//common for x in u],scale//common


def terms(data,p,q,move=False):
    E,faces,rows,H,source,div=data
    a,da=solve(H,source(p))
    b,db=solve(H,source(q))
    need(not any(div(a)) and not any(div(b)), 'transverse columns')
    need(all(a[e]==0 for e in faces[q]) and all(b[e]==0 for e in faces[p]),
         'zero opposite orientations')
    if move:
        # Both potentials vanish at all vertices of the two faces.
        def f(x):
            return (x[0]-1)*(x[0]-2)
        def g(x):
            return x[2]*(x[2]-3)*(x[2]-4)
        for face in (p,q):
            x,i,j=face
            for y in (x,shift(x,i),shift(x,j),shift(shift(x,i),j)):
                need(f(y)==g(y)==0,'test support')
        for r,(x,i) in enumerate(E):
            a[r]+=da*(f(shift(x,i))-f(x))
            b[r]+=db*(g(shift(x,i))-g(x))
    J=[0]*len(E)
    mag=local=0
    for (x,i,j),(e,f,g,h) in faces.items():
        if i>=2 or j<2:
            continue
        A,C=a[e],a[g]
        B,D=b[h],b[f]
        mag+=A*C*B*D
        local+=(A-C)**2*(B-D)**2
        J[e]+=C*(B+D)
        J[g]-=A*(B+D)
        J[f]+=B*(A+C)
        J[h]-=D*(A+C)
    # Compute the current again as signed three-by-three minors.
    alt=[0]*len(E)
    signs=(1,1,-1,-1)
    for face in faces.values():
        for i,j,k in combinations(range(4),3):
            for r,s,t in ((i,j,k),(j,k,i),(k,i,j)):
                e,f,g=face[r],face[s],face[t]
                alt[g]+=signs[r]*signs[s]*signs[t]*(a[e]*b[f]-a[f]*b[e])
    need(J==alt and not any(div(J)), 'oriented cubic source')
    z,dz=solve(H,J)
    need(not any(div(z)),'transverse solution')
    den=(da*db)**2
    return Q(dot(J,z),8*den*dz),Q(mag,2*den),Q(local,4*den)


def main():
    data=box(6)
    edges,faces,rows,*_=data
    need(len(edges)==4320 and len(faces)==5400,'6^4 incidence counts')
    # Check that every scalar block is a graph Laplacian with
    # nonnegative diagonal correction, positive at its two normal ends.
    for (x,i),(d,J) in zip(edges,rows):
        need(d-len(J)==int(x[i] in (0,4)),'boundary diagonal')
    print('Box with six sites per axis, links',len(edges),'faces',len(faces))
    p=((1,1,0,0),0,1)
    q=((2,2,3,3),2,3)
    ex,mag,loc=terms(data,p,q)
    need(ex>0 and mag>0 and loc>0,'nonzero contributions')
    threshold=(mag-ex)/loc
    print('Exchange, magnetic, representation terms',
          tuple(format(float(v),'.11g') for v in (ex,mag,loc)))
    print('Exact threshold',threshold)
    need(Q(17318,10000)<threshold<Q(17319,10000),'sign threshold')
    for ratio in (Q(3,8),Q(4,9),Q(1)):
        value=ex-mag+ratio*loc
        need(value<0,'negative complementary pair')
        print('Ratio',str(ratio),'coefficient per color factor',format(float(value),'.11g'))
    e,m,l=terms(data,p,q,True)
    need(e!=ex and e-m==ex-mag and l==loc,'gradient change')
    print('Changed gauge, two terms change, full coefficient exactly preserved')
    # Another geometry in the very same volume gives the other sign.
    e,m,l=terms(data,((2,2,2,2),0,1),((2,2,3,2),2,3))
    need(e>m and l>0,'positive complementary pair')
    print('Positive control in the same box verified')


if __name__=='__main__':
    main()
