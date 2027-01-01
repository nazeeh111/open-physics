"""Exact finite checks for planes.tex, Python 3.11+ with standard library.

The noncentral example integrates a 4 by 4 plane at fixed S3/C3 data.
The independent transfer check uses a straight line in the product
sign model. The plane count includes all possible spatial orientations
on a separate 4 by 4 by 4 torus. These are finite diagnostics.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product, permutations
from math import prod

eta = Q(2, 3)


def need(value, msg):
    if not value:
        raise ArithmeticError(msg)


def matrix_product(a, b):
    cols = tuple(zip(*b))
    return [[sum(i*j for i,j in zip(row,col)) for col in cols] for row in a]


def trace_product(a, b):
    return sum(a[i][j]*b[j][i] for i in range(len(a)) for j in range(len(b)))


def noncentral_plane():
    # S3 = C3 semidirect {+1,-1}. Standard character h(a,s)
    # equals zero on the odd component and 3*[a=0]-1 on C3.
    def mul(u,v):
        a,s = u
        b,t = v
        return ((a + s*b) % 3, s*t)

    def inv(u):
        a,s = u
        return ((-s*a) % 3, s)

    def h(u):
        return (3*(u[0] == 0)-1) if u[1] == 1 else 0

    def face(a,b,c,d,s,t):
        return h(mul(mul((a,s),(d,t)),mul(inv((b,s)),inv((c,t)))))

    group = tuple(product(range(3), (1,-1)))
    for x in group:
        need(sum(h(mul((u,1),x)) for u in range(3)) == 0, 'zero fibre mean')
        for y in group:
            need(h(mul(mul(y,x),inv(y))) == h(x), 'conjugation invariance')
    need(mul((1,1),(0,-1)) != mul((0,-1),(1,1)), 'noncentral example')
    for a,b,c,d in product(range(3), repeat=4):
        for s,t in product((1,-1),repeat=2):
            need(face(a,b,c,d,s,t) == 3*((a+s*d-t*b-c)%3==0)-1,
                 'signed plaquette')

    n = 4
    rows = tuple(product(range(3),repeat=n))

    @cache
    def transfer(s,t):
        # Horizontal quotient holonomy s in the last column.
        # Vertical quotient t is uniform along the row. Sum over
        # the 3^4 vertical translations at this row exactly.
        S = [1,1,1,s]
        @cache
        def weight(e):
            return sum(prod(3+2*(3*((e[i] + S[i]*c[(i+1)%n]-c[i])%3==0)-1)
                            for i in range(n)) for c in rows)
        return [[weight(tuple((a[i]-t*b[i])%3 for i in range(n)))
                 for b in rows] for a in rows]

    table = []
    for s in (1,-1):
        m = transfer(s,1)
        block = matrix_product(matrix_product(m,m),m)
        for t in (1,-1):
            # Average over 32 lifted links. A factor 3 per face
            # comes from retaining the denominator of eta.
            z = Q(trace_product(block,transfer(s,t)),3**(3*n*n))
            target = 1 + (2*eta**(n*n) if s == t == 1 else 0)
            need(z==target,'twisted 4x4 active plane')
            table.append((s,t,(z-1)/eta**16))
    need(sum(v!=table[0][2] for _,_,v in table)==3,'twist-blind control')
    print('S3/C3, all 3^32 lifts per plane, reduced coefficients',
          [(s,t,int(v)) for s,t,v in table])


def nonabelian_fibres():
    # S4 over the sign map, with nonabelian kernel A4. The matrix
    # (1+h(g*x^-1)) on same fibres is 12 times identity.
    # For a distinct pair of fibres the entries are all one.
    G = tuple(permutations(range(4)))
    e = G[0]
    def odd(x):
        return sum(x[i]>x[j] for i,j in combinations(range(4),2)) % 2
    def mul(x,y):
        return tuple(x[j] for j in y)
    def inv(x):
        return tuple(x.index(i) for i in range(4))
    def h(x):
        return 12*(x==e)-(1-odd(x))
    K = tuple(x for x in G if not odd(x))
    need(len(K)==12 and any(mul(x,y)!=mul(y,x) for x,y in product(K,repeat=2)),
         'A4 kernel')
    for x,y in product(G,repeat=2):
        need(0<=1+h(x)<=12,'kernel interval')
        need(h(mul(mul(y,x),inv(y)))==h(x),'class')
        need(sum(h(mul(x,mul(k,y))) for k in K)==0,'arbitrary ends')
        # h is the scaled kernel of an orthogonal projection.
        r=sum(h(mul(x,inv(z)))*h(mul(z,inv(y))) for z in G)
        need(r==12*h(mul(x,inv(y))),'positive definite projection')
    print('S4/A4, nonabelian kernel, checked endpoint pairs',len(G)**2)


def sign_ring():
    # Active temporal edges in a straight line of four spatial links.
    # Sum four independent temporal marks and four gauge signs.
    # Record by the intersection of the two endpoint mark sets.
    signs = tuple(product((-1,1),repeat=4))
    masks = tuple(product((0,1),repeat=4))
    multiplicity = lambda bits:2**(4-sum(bits))
    count = 0
    changed = 0
    for active,relative in product(masks, signs):
        raw = projected = 0
        for direction in masks:
            ready = [active[i]*direction[i-1]*direction[i] for i in range(4)]
            raw += multiplicity(direction)*prod(3+2*ready[i]*relative[i]
                                                for i in range(4))
            projected += multiplicity(direction)*sum(
                prod(3+2*ready[i]*relative[i]*g[i-1]*g[i] for i in range(4))
                for g in signs)
        projected = Q(projected,3**8*2**4)
        raw = Q(raw,3**8)
        need(projected == 1 + (eta/3)**4*prod(active)*prod(relative),
             'gauge projection on a cycle')
        changed += raw!=projected
        count += 1
    need(changed>0,'gauge average needed')
    eig = (eta/3)**4*Q(multiplicity((1,1,1,1)),3**4)
    need(eig==(eta/9)**4,'endpoint probability')
    print('Projected line',count,'kernels, omitting the gauge average changes',
          changed,'line multiplier',str(eig))


def spatial_planes():
    n=4
    # Enumerate every subset of the twelve coordinate planes.
    planes=[]
    for normal,z in product(range(3),range(n)):
        sites=[x for x in product(range(n),repeat=3) if x[normal]==z]
        links={(x,i) for x in sites for i in range(3) if i!=normal}
        need(len(links)==2*n*n,'plane link count')
        planes.append(links)
    line={((x,0,0),0) for x in range(n)}
    z,free = Counter(), Counter()
    for take in product((False,True),repeat=len(planes)):
        occ=set()
        for yes,p in zip(take,planes):
            if yes:
                if p & occ:
                    break
                occ.update(p)
        else:
            z[sum(take)] += 1
            if not occ.intersection(line):
                free[sum(take)] += 1
    t=(eta/9)**(n*n)
    full=sum(a*t**i for i,a in z.items())
    cond=sum(a*t**i for i,a in free.items())
    need(full==1+3*((1+t)**4-1),'full spatial multiplier')
    need(cond==1+2*((1+t)**3-1)+(1+t)**4-1,'line conditioning')
    need(1<cond<full,'exclusion is strict')
    ratio=(eta/9)**n*cond/full
    need((eta/9)**n/full<ratio<(eta/9)**n,'corrected eigenvalue')
    print('Spatial compatible plane counts',list(sorted(z.items())),
          'after requiring a temporal line',list(sorted(free.items())))


def exterior():
    # Remove rectangles with disjoint closed one-link enlargements.
    # Test the connectivity used to peel the complementary plane.
    n=12
    plane=set(product(range(n),repeat=2))
    def box(x,y,a,b,r=0):
        return {((x+i)%n,(y+j)%n) for i in range(-r,a+r) for j in range(-r,b+r)}
    def connected(S):
        seen=set()
        fringe=[next(iter(S))]
        while fringe:
            v=fringe.pop()
            if v in seen:
                continue
            seen.add(v)
            x,y=v
            for a,b in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
                u=(a%n,b%n)
                if u in S and u not in seen:
                    fringe.append(u)
        return seen==S
    pairs=0
    for i,j,a,b in product(range(n),range(n),range(1,5),range(1,4)):
        if box(0,0,4,3,1)&box(i,j,a+1,b+1,1):
            continue
        need(connected(plane-box(0,0,3,2)-box(i,j,a,b)),'exterior connectivity')
        pairs+=1
    need(not connected(plane-box(0,0,n,1)-box(0,n//2,n,1)),
         'wrapping counterexample')
    print('Exterior plane geometries',pairs,'two wrapping cuts disconnect')


def boundary():
    # A 3 by 3 sign plane. All twelve exterior links have fixed marks
    # selecting this plane. First integrate the twelve internal signs
    # at prescribed marks, including the fully active case. The nine
    # plaquettes are spins with one parity relation.
    n=3
    def f(i,j):
        return n*i+j
    pairs=[(f(i,j),f(i+di,j+dj))
           for i,j in product(range(n),repeat=2)
           for di,dj in ((0,1),(1,0)) if i+di<n and j+dj<n]
    need(len(pairs)==12,'free link count')
    center=f(1,1)
    all_faces=(1<<9)-1
    polarities=Counter()
    for u in range(1<<12):
        x=0
        for k,(i,j) in enumerate(pairs):
            if (u >> k) & 1:
                x^=1<<i | 1<<j
        polarities[x]+=1
    need(len(polarities)==256 and set(polarities.values())=={16},
         'all parity lists with equal multiplicity')
    patterns=Counter()
    for u in range(1<<12):
        active=all_faces
        for k,(i,j) in enumerate(pairs):
            if not ((u>>k)&1):
                active &= ~(1<<i|1<<j)
        patterns[active]+=2**(12-u.bit_count())
    need(sum(patterns.values())==3**12,'three choices per interior link')
    for parity in (1,-1):
        norm,moment=Q(0),Q(0)
        for subset,count in patterns.items():
            z=b=0
            for x, multiplicity in polarities.items():
                # For a negative boundary product flip one corner face.
                v=x ^ (parity<0)
                minus=(subset & v).bit_count()
                positive=subset.bit_count()-minus
                w=multiplicity * 5**positive
                z+=w
                b+=w*(-1 if (v>>center)&1 else 1)
            mass=Q(count,3**12 * 2**12 * 3**subset.bit_count())
            norm+=mass*z
            moment+=mass*b
        need(norm==1+parity*eta**9/3**12, 'fixed boundary partition')
        need(moment==eta/3**4+parity*eta**8/3**12,
             'fixed boundary central face')
        need(0<abs(moment/norm-eta/3**4)<Q(2,3**12),
             'finite boundary effect not exactly zero')
    print('Open sign patch, 2 boundary fluxes, 4096 lifts and 3^12 mark choices each')



def obstructions():
    def plaquette(n,i,j):
        a=(i,j,0)
        b=((i+1)%n,j,1)
        c=(i,(j+1)%n,0)
        d=(i,j,1)
        return {a,b,c,d}

    # Binary face ranks by elimination, independent of the peeling argument.
    for n in (4,5,7,10):
        pivots={}
        for i,j in product(range(n),repeat=2):
            row=sum(1 << (2*(n*x+y)+z) for x,y,z in plaquette(n,i,j))
            while row:
                p=row.bit_length()-1
                if p not in pivots:
                    pivots[p]=row
                    break
                row ^= pivots[p]
        need(len(pivots)==n*n-1,'flat quotient count')
        p=Q(1,2**len(pivots))
        t=(eta/9)**(n*n)
        p1=p*(1+t)/(1+p*t)
        # An enormous aspect ratio tests the quantitative probability
        # claim without constructing the other N^2 independent copies.
        N=1 << (6*n*n)
        delta=N*N*(p1-p)
        need(delta**2>10**6*N*N*(p+p1),'separation of counts')
    print('Binary flatness ranks and two thin directions at n=4,5,7,10')
    counts=[]
    for n in (12,16,32,64,128):
        m=n-4
        r=n*n-m*m
        boundary=[set(),set()]
        links=[set(),set()]
        for i,j in product(range(n),repeat=2):
            t=int(i>=m or j>=m)
            cell=plaquette(n,i,j)
            boundary[t]^=cell
            links[t]|=cell
        need(boundary[0]==boundary[1] and len(boundary[0])==4*m,
             'two fillings')
        need([len(s) for s in links]==[2*m*m+2*m,2*r+2*m],
             'mark costs')
        inside=eta**(m*m)/3**len(links[0])
        outside=eta**r/3**len(links[1])
        need(inside/outside==(eta/9)**(m*m-r),'amplified perimeter')
        if n>=32:
            need(inside/outside<Q(1,10**600),'skinny exterior')
        counts.append(len(links[1]))
    print('Complementary filling link counts',counts)
    # T = 1 + a f(x) f(y) on two equiprobable signs. T^j has
    # the same form with a^j. At length five and fixed initial sign
    # the two ends of the remaining transition are dependent.
    a=(eta/9)**4
    signs=(-1,1)
    kernel=[[(1+a*a*x)*(1+a*x*y)*(1+a*a*y) for y in signs] for x in signs]
    det=kernel[0][0]*kernel[1][1]-kernel[1][0]*kernel[0][1]
    need(det==4*a*(1-a**4)**2>0,'odd seam rank and positivity')
    print('Odd five-slice seam has a positive determinant')



if __name__=='__main__':
    noncentral_plane()
    nonabelian_fibres()
    sign_ring()
    spatial_planes()
    exterior()
    boundary()
    obstructions()
