"""Independent exact polarization and corner checks. Run with python3 -B check37.py."""
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import factorial
from pathlib import Path
import gzip,json,sys

ROOT=Path(__file__).resolve().parent
C=F(79,100)
xi=F(7,25)
eta=F(13,25)
rows=[(20,23,560,360,166),(23,24,560,360,166),(24,25,568,368,168)]
j1,j2,j3=F(-67,100),F(-3,4),F(-3,4)
jp1,jp2,jp3=F(-5,8),F(-87,100),F(-7,20)

def direct_coefficients(row,s,t,hs,ht,pi,pip):
    """Recover all 37 by testing rank-one functionals separately on both products."""
    _,hi,ru,rv,r0=row
    m=F(hi,100)**2
    ru=F(ru,1000)*(2*m-t)/m**2
    rv=F(rv,1000)*(2*m-s)/m**2
    def linear(j,k,l,h,p,r):
        return (C*h*(j-1)-p-r,C*h*k,C*j/3-r,C*(k/3+h*l),C*l/3)
    a,b,g,l,w=linear(j1,j2,j3,ht,pi,F(31,500))
    A,B,G,L,W=linear(jp1,jp2,jp3,hs,pip,F(9,125))
    om=(1+1/eta)*W**2
    def trace(u,v,v2,c):
        j=j1*u+j2*v+j3*c
        jp=jp1*v+jp2*u+jp3*c
        k=g*u+(l-w)*v+w*c
        scalar=((69+308*s)*u*u/1000 + ((825+4700*t)*v*v+79*v*v2-8*v2*v2)/10000)
        cost=C*(j*j+2*j*u+jp*jp+2*jp*v)/3
        return scalar-cost-(1+xi)*k*k-om*c*c+F(3,2)*(ru*u*u+rv*v*v)
    def gamma(u,v,v2,c,u2=0,uc=0,vc=0):
        d=a*u+b*v+g*u2+l*c+w*uc
        dp=A*v+B*u+G*v2+L*c+W*vc
        e=(a-g)*u+(b-l+w)*v
        m=A*v+B*u
        n=G*v2+(L-W)*c
        first=(1+1/xi)*s*e*e
        second=t*((m+n)**2+eta*n*n+2*W*m*(c+vc))
        return -2*(v*d+u*dp)-first-second-F(3,2)*(ru*u*u+rv*v*v)
    def probe(f,i,k):
        z=[F(0)]*7
        z[i]=z[k]=F(1)
        return f(*z[:4]) if f is trace else f(*z)
    def polarized(f,sign):
        d=[probe(f,i,i) for i in range(4)]
        return [sign*(d[i] if i==j else (probe(f,i,j)-d[i]-d[j])/2)
                for i,j in product(range(4),repeat=2)]
    last=[probe(gamma,i,j)-probe(gamma,i,i)-probe(gamma,j,j)
          for i,j in [(1,4),(1,5),(0,6),(1,6)]]
    return polarized(trace,1)+polarized(gamma,-1)+last+[F(r0,1000)]

def series(s,t):
    def h(u):
        return sum(u**i/F(3+2*i) for i in range(12))
    def p(u,v):
        z=0
        for i in range(1,12):
            for j in range(1,13-i):
                n=i+j
                q=F(factorial(n-1),factorial(i)*factorial(j-1)*(2*n-1))
                z+=q*(F(21,100) if i==1 else 1)*u**(i-1)*v**(j-1)
        return z
    return h(s),h(t),p(s,t),p(t,s)

def corner(row,s,t):
    hi=row[1]
    m=F(hi,100)**2
    loss=F(3,1000) if hi<25 else F(3,4000)+F(7,1000)*(1-s/m)
    def rnd(x):
        n=3*10**10
        z=x*n
        q,r=divmod(z.numerator,z.denominator)
        return F(q+int((r*2>z.denominator) or (r*2==z.denominator and q%2)),n)
    return [rnd(x)-(loss if i in [0,5,36] else 0)
        for i,x in enumerate(direct_coefficients(row,s,t,*series(s,t)))]

def run():
    sys.path.insert(0,str(ROOT))
    import square
    # Multi-degree (1,1) in s,t, total degree 2 in four independent analytic arguments.
    # The integer simplex of order two is unisolvent by finite differences.
    simplex=[tuple(map(F,p)) for p in product(range(3),repeat=4) if sum(p)<=2]
    assert len(simplex)==15
    for row in rows:
        lo,hi=row[:2]
        m=F(hi,100)**2
        six=[square.var(6,i) for i in range(6)]
        pol=square.weights_box(*six[:2],m,terms=six[2:],prod=F(row[4],1000))
        assert len(pol)==37
        assert all(k[0]<=1 and k[1]<=1 and sum(k[2:])<=2 for p in pol for k in p.d)
        for s,t in product([F(0),F(1)],repeat=2):
            for terms in simplex:
                vals=direct_coefficients(row,s,t,*terms)
                assert [p.at(s,t,*terms) for p in pol]==vals
        for i,(s,t) in enumerate(product((m,F(0)),(m,F(lo,100)**2))):
            path=ROOT/f'box{hi}-{i}.json.gz'
            with gzip.open(path,'rt') as f:
                q=json.load(f,parse_float=F)['target']
            coeff=[F(n,q['common']) for n in q['coeffs']]
            assert coeff==corner(row,s,t)
        print(hi,'all 37 coefficients agree on 60 unisolvent probes and at all four rounded targets')
if __name__=='__main__':
    run()
