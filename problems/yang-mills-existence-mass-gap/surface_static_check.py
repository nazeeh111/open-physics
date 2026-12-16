"""Exact finite tests for the surface-law proof. No scaling inference."""
from fractions import Fraction as F
from itertools import product
from math import log
from random import Random

rng=Random(304821)

def delta(a,b,c):
    return a+b-2*c

def stencil():
    good=bad=0
    for it in range(256):
        a,b,c,d,e,f,g=[rng.randrange(-80,81) for _ in range(7)]
        # Row order (+,+),(+,-),(-,+),(-,-),(+,0),(-,0),(0,0).
        lhs=2*delta(e,f,g)
        diag=delta(a,d,g)+delta(b,c,g)
        axial=delta(a,b,e)+delta(c,d,f)
        assert lhs==diag-axial
        good+=1
        bad+=lhs!=diag
    assert bad>200
    # Axial reflection positivity by Laplace transforms, with a cusp. The diagonal
    # derivative bound would require a constant growing as 1/h.
    ratios=[]
    for k in range(4,15):
        h=F(1,2**k)
        # C(t,x)=1/((1+|t|)(1+|x|)) at x=1/2.
        c=lambda t,x:F(1)/(1+abs(t))/(1+abs(x))
        gain=abs(c(h,F(1,2))-c(0,F(1,2)))
        ratios.append(gain/h**2)
    assert ratios[-1]/ratios[0]>1024
    return good,bad

def double_cuts():
    good=bad=0
    for L in (48,60,120,216):
        for sign in (-1,1):
            for dx in (-1,0,1):
                for t0,t1 in product((-2,0,2),repeat=2):
                    grid=[(t0+i*L//2+(t1-t0)*i,j*(L//3+dx))
                          for i,j in product(range(2),repeat=2)]
                    proj=[(t+sign*x)%L for t,x in grid]
                    assert len(set(proj))==4
                    good+=1
            wrong={(i*L//2+sign*j*L//2)%L
                        for i,j in product(range(2),repeat=2)}
            assert len(wrong)==2
            bad+=1
    for h,t,x in product(range(-11,12),repeat=3):
        t1,x1=t+h,x+h
        t2,x2=t1+h,x1-h
        assert (t2,x2)==(t+2*h,x)
        assert (t1+x1-t-x)%2==0 and (t2-x2-t1+x1)%2==0
    return good,bad

def finite_rigidity():
    # Compress a two-energy transfer. The measured weights at t=0,P/2
    # differ by the square of the half-period heat difference.
    good=bad=0
    for i,j in product(range(8),repeat=2):
        a,b=F(i+1,8),F(j+1,8)
        for m in range(-5,6):
            diff=(a*a+b*b-2*a*b)*m*m
            assert diff==(a-b)**2*m*m
            assert (diff==0)==(i==j or m==0)
            good+=1
            bad+=diff>0
    # Noncommuting symmetric matrix pair with a single energy. Constancy
    # of the two-point functions alone does not imply commutation.
    for r,s in product(range(-3,4),repeat=2):
        # A=diag(r,-r), B[0,1]=B[1,0]=s, B has diagonal zero.
        abab=-2*r*r*s*s
        aabb=2*r*r*s*s
        signed=2*abab-2*aabb
        assert signed==-2*(2*r*s)**2
    return good,bad

def arrays():
    # Rank-one row-column law. Every pair is independent, but an
    # aligned rectangle differs in variation from the product.
    rows=((-1,-1),(-1,1),(1,-1),(1,1))
    def law(common):
        mass={}
        for r,c in product(rows,repeat=2):
            x=(r[0]*c[0],r[0]*c[1],r[1]*c[0],r[1]*c[1]) if common else r+c
            mass[x]=mass.get(x,F())+F(1,16)
        return mass
    a,b=law(True),law(False)
    assert sum(abs(a.get(y,F())-b[y]) for y in b)==1
    for i,j in product(range(4),repeat=2):
        if i==j: continue
        marginal=lambda u,v:sum(z for y,z in a.items() if y[i]==u and y[j]==v)
        for u,v in rows: assert marginal(u,v)==F(1,4)
    return 12,1

def signed_trace():
    # Positive hidden-label mixtures with thermal weights in finite bands,
    # represented after orthogonal rotation of a degenerate 2D block.
    c,s=F(3,5),F(4,5)
    r=((c,s),(-s,c))
    outcomes=range(3)
    dist=((F(1,2),F(1,3),F(1,6)), (F(),F(1,2),F(1,2)))
    def a(i,j,y): return sum(r[i][q]*dist[q][y]*r[j][q] for q in range(2))
    good=0
    for k in range(1,5):
        for y in product(outcomes,repeat=k):
            left=sum(product_value(a(ix[l-1],ix[l],y[l]) for l in range(k))
                     for ix in product(range(2),repeat=k))/2
            right=sum(product_value(dist[q][z] for z in y) for q in range(2))/2
            assert left==right
            good+=1
    assert a(0,1,0)<0
    return good

def product_value(seq):
    out=F(1)
    for num in seq: out*=num
    return out

def entropy_check():
    # Variation error tends to zero but the mutual information does not.
    # Distribute mass 1/n uniformly along 2**n extra diagonal points.
    for n in (8,16,32,64,128):
        eps=1/n
        info=-(1-eps)*log(1-eps)-eps*log(eps)+log(2)
        assert info>log(2) and 2*eps<=.25
    return 5


def rank2(rows):
    piv={}
    for row in rows:
        while row:
            col=row.bit_length()
            if col not in piv:
                piv[col]=row
                break
            row^=piv[col]
    return len(piv)

def flat_signs():
    # Cellular coboundary ranks over F2 on 3D and 4D tori.
    cases=0
    for dim,L in ((3,2),(3,3),(3,4),(4,2),(4,3),(4,4)):
        pts=list(product(range(L),repeat=dim))
        idx={p:n for n,p in enumerate(pts)}
        def step(p,i,h=1):
            return p[:i]+((p[i]+h)%L,)+p[i+1:]
        def edge(p,i):
            return 1<<(dim*idx[p]+i)
        def vertex(p):
            return sum(edge(p,i)+edge(step(p,i,-1),i) for i in range(dim))
        def face(p,i,j):
            return edge(p,i)^edge(p,j)^edge(step(p,j),i)^edge(step(p,i),j)
        rows=[face(p,i,j) for p in pts for i in range(dim)
              for j in range(i+1,dim)]
        nrank=rank2(rows)
        vertices=rank2(vertex(p) for p in pts)
        assert vertices==len(pts)-1
        assert len(pts)*dim-nrank-vertices==dim
        loops=[sum(edge(step(pts[0],i,h),i) for h in range(L))
               for i in range(dim)]
        assert rank2(rows+loops)==nrank+dim
        if dim==3:
            V=len(pts)
            assert F(2,2**V)*F(2**vertices,2**(3*V))==F(1,2**(3*V))
        cases+=1
    return cases

if __name__=="__main__":
    print("stencil identities and failed one-term omissions",*stencil())
    print("rectangle gaps and failed half-period shifts",*double_cuts())
    print("spectral identities and strict energy losses",*finite_rigidity())
    print("independent ordered pairs and rectangle variation",*arrays())
    print("signed trace products",signed_trace())
    print("entropy discontinuity examples",entropy_check())
    print("flat sign orbit and independent holonomy ranks",flat_signs())
