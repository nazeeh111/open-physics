"""Independent finite diagnostics for Information from partial observations.

Exact mask algebra and a Boolean gauge analogue, then numerical circle-kernel
contractions and exact two-state posterior tests. No regulator extrapolation.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, cos, pi, exp, log, fsum, sqrt

def doubled_masks():
    # Two elementary square products with one common link.
    # A mask may determine a product without determining either square.
    z = tuple(product((0,1), repeat=7))
    a = (1<<4)-1
    b = ((1<<4)-1)<<3
    c = a^b
    def visible(mask):
        # Bits of information about both square parities.
        return min(2, sum(mask&s == s for s in (a,b,c)))
    # Independently count the conditional support for masks of linear data.
    for mask in range(1<<7):
        vals = {(int(sum(bits[0:4])) % 2, int(sum(bits[3:7])) % 2)
                for bits in z if all((mask>>j)&1==0 or bits[j]==0 for j in range(7))}
        assert (1<<(2-visible(mask)))==len(vals)
    # Differentiate the expected value coefficient by coefficient in p.
    derivative = [0]*7
    gains = [0]*7
    for mask in range(1<<7):
        u = mask.bit_count()
        for t in range(8-u):
            if u+t:
                derivative[u+t-1] += (u+t)*(-1)**t *comb(7-u,t)*visible(mask)
        for edge in range(7):
            if (mask>>edge)&1: continue
            delta = visible(mask | (1<<edge))-visible(mask)
            assert 0<=delta<=1
            for t in range(7-u):
                gains[u+t] += (-1)**t *comb(6-u,t)*delta
    assert derivative==gains==[0,0,0,8,0,6,-7]
    # A full erasure probability finite identity at every rational p.
    for i in range(29):
        p=F(i,28)
        prob=sum(p**m.bit_count()*(1-p)**(7-m.bit_count())*visible(m) for m in range(128))
        assert prob==2*p**4+p**6-p**7
    # Sixth moments of distinct triples in a Walsh Gaussian analogue.
    # Independent Rademacher variables have the same square-free products.
    for edge in range(7):
        triangles = [square^(1<<edge) for square in (a,b) if (square>>edge)&1]
        def vals(bits):
            return sum((-1)**sum(bits[j] for j in range(7) if (tri>>j)&1)
                       for tri in triangles)
        observed=sum(vals(bits)**2 for bits in z)
        assert observed==len(z)*len(triangles)
    print("mask ranks 128; rational expectations 29; triple orthogonality 7")

def circle_links():
    # Fourier modes h(g)=exp(i*m*g), Poincare constant one, exact Fisher
    # identity from integration by parts for the potential r cos(g).
    theta = [i*pi/1024 for i in range(2048)]
    cosines = [cos(t) for t in theta]
    n=wrong=0
    for r in (0.,.125,.375,1.,2.,4.,16.,64.,128.):
        weights=[exp(r*(c-1)) for c in cosines]
        z=fsum(weights)
        avg=lambda obs: fsum(x*y for x,y in zip(weights,obs))/z
        fisher=avg([r*r*(1-c*c) for c in cosines])
        assert abs(fisher-r*avg(cosines))<1.e-10
        for m in range(1,15):
            c=avg([cos(m*t) for t in theta])
            assert (m*c)**2 <= fisher*(1-c*c)+1.e-10
            wrong+= (m*c)**2 > fisher*(1-c*c)/2+1.e-8
            n+=1
    assert wrong
    print("circle Fisher tests",n,"wrong half factors rejected",wrong)

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def transpose(x):
    return list(zip(*x))

def trace(x):
    return x[0][0]+x[1][1]

def scale(x,c):
    return [[u*c for u in row] for row in x]

def add(x,y):
    return [[u+v for u,v in zip(row,col)] for row,col in zip(x,y)]

def power(x,p):
    out=x
    for _ in range(p-1):
        out=matmul(out,x)
    return out

def posterior():
    n=bad=0
    for aa,d,b,t in product((3,4,5),(2,3),(1,2),(2,3,5,7)):
        K=[[F(aa),F(b)],[F(b),F(d)]]
        z=matmul(K,K)
        L=[[F(1),F(0)],[F(0),F(t)]]
        marked=matmul(z,L)
        total=trace(marked)
        rho=scale(matmul(K,matmul(L,K)),1/total)
        assert trace(rho)==1
        # Independent direct posterior mixture and conditional mutual information.
        p=[[K[i][j]**2*L[i][i]/total for j in range(2)] for i in range(2)]
        px=list(map(sum,p))
        pr=list(map(sum,transpose(p)))
        I=fsum(float(x)*log(x/u/v) for row,u in zip(p,px)
               for x,v in zip(row,pr))
        mix=[[F(0),F(0)],[F(0),F(0)]]
        for i in range(2):
            mix=add(mix,scale([[K[i][a]*K[i][b] for b in range(2)] for a in range(2)],
                              px[i]/z[i][i]))
        assert mix==rho
        affinity=fsum(sqrt(x*u*v) for row,u in zip(p,px) for x,v in zip(row,pr))
        assert I>=-2*log(affinity)-1.e-13
        for k in (2,3,4,7):
            pur=trace(power(rho,k))
            assert trace(power(marked,k))==pur*total**k
            assert 0<pur<=1
            assert -log(pur)<=k*I+1.e-12
            bad += trace(power(z,k)) != pur*trace(z)**k
            n+=1
    assert bad
    print("rational marked traces",n,"wrong unmarked versions",bad)

def graph_scale():
    for length in range(100):
        assert 18**length * F(1,36)**(length+1)== F(1,36*2**length)
    for L in range(2,17):
        for s in (0,2,4,6):
            N=8*(L+2)+s
            M=N//2-L-1
            assert 2*L+1+M+(M+1)==N
            assert M>=N//4
    print("erasure prefix identities 100; exact slab connectors 60")

if __name__=="__main__":
    doubled_masks()
    circle_links()
    posterior()
    graph_scale()
