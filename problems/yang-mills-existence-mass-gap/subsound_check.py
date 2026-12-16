"""Exact polynomial positivity and Fourier tests for shifted trace examples."""
from fractions import Fraction as Q
from collections import defaultdict
from math import comb, lcm

# Rows use powers in lambda^(1/d); the base polynomial is specified
# by Bernstein coefficients in ((lambda^(1/d))^stride, 1-w).
EXAMPLES = [
    # d, stride, Bernstein degrees, scaling denominator, free entries.
    (17,4,6,10,1000000,(
     356037,360984,279363,1103375,0,1181390,396939,955381,774964,
     54516,404557,0,682539,0,1416248,193178,1311731,1277057,
     0,387131,28546,734575,156094,0,645076,56174,0,
     0,88964,302502,0,909408,655444,779227,1176653,1365105,
     0,0,373667,59845,0,442539,0,553659,252523,
     0,0,0,491139,270283,530770,600078,686119,766790,
     0,0,0,0,208088,269132,434571,611255,803394)),
    (15,5,4,7,1000000,(
     286044,341300,536433,571988,703962,762412,
     0,457245,0,879217,379039,1010172,
     0,124796,514356,0,744463,369253,
     0,19363,285127,413310,581775,638399,
     0,0,112834,243935,472477,725727)),
    (13,4,3,5,100000,(
     40858,42420,76620,89053,
     5014,53153,26455,74101,
     0,20640,60087,46397,
     0,4915,30888,62279)),
]


def expand(d,stride,n,m,den,data):
    # U=t^{-1/d} [1−(1−z^((d+1)/2)) H(z^stride,v)].
    assert len(data)==(n+1)*(m-1) and d%2==1
    h=defaultdict(Q)
    for i in range(n+1):
        for j in range(1,m+1):
            c=Q(1) if j==m else Q(data[i*(m-1)+(j-1)],den)
            assert c>=0
            for I in range(i,n+1):
                for J in range(j,m+1):
                    h[I*stride,J]+=c*comb(n,i)*comb(m,j)*comb(n-i,I-i)*comb(m-j,J-j)*(-1)**(I+J-i-j)
    # All lower-face values vanish; the upper face gives H=1.
    for i in range(n+1):
        assert sum(h[i*stride,j] for j in range(m+1)) == int(i==0)
    u=defaultdict(Q)
    u[0,0]=1
    for (i,j),c in h.items():
        u[i,j]-=c
        u[i+(d+1)//2,j]+=c
    return u


def laplace(d,u):
    # D=t d_t at fixed y, z=lambda^(1/d), v=t²/(t²+y²).
    # On a monomial t^(-a) z^i v^j one has logarithmic D-derivative
    # g+2j(1-v), g=(-1+2i(1-z^d))/d. Combine D²−D with t² d_yy.
    out=defaultdict(Q)
    for (i,j),c in u.items():
        g=Q(2*i-1,d)
        h=Q(-2*i,d)
        out[i,j]+=c*(g*g-g + 4*j*g + 4*j*j-2*j)
        out[i+d,j]+=c*((2*g-1+4*j)*h+2*h)
        out[i+2*d,j]+=c*(h*h-2*h)
        out[i,j+1]-=c*4*j*(g+j)
        out[i+d,j+1]-=c*4*j*h
    return {k:v for k,v in out.items() if v}


def bernstein(poly,lower):
    poly=dict(poly)
    poly[0,0]-=lower
    n=max(i for i,j in poly)
    m=max(j for i,j in poly)
    scaled={(i,j):v/(comb(n,i)*comb(m,j)) for (i,j),v in poly.items()}
    den=lcm(*(v.denominator for v in scaled.values()))
    scaled=[(i,j,int(v*den)) for (i,j),v in scaled.items()]
    return [[sum(c*comb(x,i)*comb(y,j) for i,j,c in scaled if i<=x and j<=y)
             for y in range(m+1)] for x in range(n+1)]


def split(line):
    result=[[],[]]
    while line:
        scale=2**(len(line)-1)
        result[0].append(scale*line[0])
        result[1].append(scale*line[-1])
        line=[x+y for x,y in zip(line,line[1:])]
    return result[0],result[1][::-1]


def verify(G,depth=0):
    if min(map(min,G))>0: return 1,depth
    if min(G[x][y] for x in (0,-1) for y in (0,-1))<=0:
        raise ArithmeticError('nonpositive corner')
    assert depth<32
    children=zip(*(split(row) for row in G))
    results=[verify(tuple(zip(*child)),depth+1) for child in children]
    return sum(k for k,_ in results),max(d for _,d in results)


if __name__=='__main__':
    for entry in EXAMPLES:
        d=entry[0]
        P=laplace(d,expand(*entry))
        G=bernstein(P,Q(1,10000 if d==17 else 1000))
        print(f'α=1/{d}, degree ({len(G)-1}, {len(G[0])-1}), leaves and depth {verify(G)}')
