"""Exact finite tests of the new identities in the interpolation and divisor arguments, using only CPython.

Rational Cauchy interpolation uses genuinely complex, geometrically spaced
nodes. Weighted divisors are evaluated by Newton sums, independently of the
contour log calculation. The tests do not replace the limiting estimates.
"""
from fractions import Fraction as F
from math import prod
from random import Random


def check(test,where):
    if not test:
        raise ArithmeticError(where)


class Z:
    """Rational complex arithmetic."""
    def __init__(self,x,y=0):
        if isinstance(x,Z):
            self.x,self.y=x.x,x.y
        else:
            self.x,self.y=F(x),F(y)
    def __add__(self,b):
        b=Z(b)
        return Z(self.x+b.x,self.y+b.y)
    __radd__=__add__
    def __neg__(self):
        return Z(-self.x,-self.y)
    def __sub__(self,b):
        return self+(-Z(b))
    def __rsub__(self,b):
        return Z(b)-self
    def __mul__(self,b):
        b=Z(b)
        return Z(self.x*b.x-self.y*b.y,self.y*b.x+self.x*b.y)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=Z(b)
        return self*Z(b.x/b.norm(),-b.y/b.norm())
    def __rtruediv__(self,b):
        return Z(b)/self
    def norm(self):
        return self.x**2+self.y**2
    def __eq__(self,b):
        return (self-b).norm()==0


def dense():
    directions=[Z(3,4)/5,Z(-3,4)/5,Z(5,12)/13,Z(-7,24)/25,Z(0,1)]
    count=0
    for l in (2,4,7,11):
        for seed in range(3):
            nodes=[directions[(i+seed)%5]/(4**(i+1)) for i in range(l)]
            def weights(u):
                return [prod((u-w)/(v-w) for w in nodes if w!=v) for v in nodes]
            for direction in directions[:3]:
                u=direction/(100*4**l)
                c=weights(u)
                check(sum(c)==1,'constant')
                check(max(v.norm() for v in c)<4,'coefficient sizes')
                for v in (Z(2,1),Z(-1,2),Z(3,-2)):
                    approx=sum(b/(v-w) for b,w in zip(c,nodes))
                    error=1/(v-u)-approx
                    check(error==prod((u-w)/(v-w) for w in nodes)/(v-u),'interpolation')
                    check(error.norm()<=F(1,16**l),'far error')
                    count+=1
                # Partial fractions of Q/n, at the center, core and remote point.
                residues=[-w*b for w,b in zip(nodes,weights(Z(0)))]
                for v in (Z(0),u,Z(-2,1)):
                    Q=prod(-w/(v-w) for w in nodes)
                    check(Q==sum(cj/(v-w) for cj,w in zip(residues,nodes)),'Q expansion')
                    if v==Z(-2,1):
                        check(Q.norm()<=F(1,16**l),'Q remote')
                    else:
                        check((Q-1).norm()<=F(1,1000),'Q core')
    print('complex Cauchy comparisons',count,'and corresponding rational-field tests')


def buffer():
    count=0
    for width in (512,1024,2048):
        for seed in range(12):
            rng=Random(seed)
            # Every radius in the band occurs. Some counts are very large.
            m=[rng.randrange(1,10**rng.randrange(1,10)) for _ in range(width)]
            initial=rng.choice([1,2,101,10**8])
            inside=initial+sum(m)
            tail=F(0)
            best=F(10**15)
            # At t=2^(-j), tail = sum_{r>t} (t/r) count(r).
            for j in range(width):
                inside-=m[j]
                tail=(tail+m[j])/2
                if j<width//5:
                    direct=sum(F(m[i],2**(j+1-i)) for i in range(j+1)) if j%97==0 else tail
                    check(tail==direct,'tail recurrence')
                if 3*width<5*j<4*width:
                    best=min(best,tail/inside)
            check(best<F(1,3),'small normalized tail')
            count+=1
    print('fully occupied buffers',count)


def moments(coeffs,d):
    # Monic coefficients in descending order.
    check(coeffs[0]==1,'monic')
    a=coeffs+[0]*(d+1)
    p=[0]
    for k in range(1,d+1):
        p.append(-k*a[k]-sum(a[j]*p[k-j] for j in range(1,k)))
    return p


def divisor():
    # H0(v)=v-u/L. H=H0 + sum_i 1/(L^2 (v-p_i/L)).
    # In X=Lv the cleared numerator has integer coefficients
    # (X-u)*D+D', where D=product_i(X-p_i).
    # On |v|=1 the perturbation quotient has modulus <= 2m/L^2.
    # The coefficient bound in the proof is tested on both separated
    # poles and repeated poles canceled by clearing the denominator.
    checks=nonzero=0
    d=10
    for m in (1,2,5,18,50,128,256,512):
        L=64*m
        for repeat in (False,True):
            for u in (0,2*m,-2*m):
                poles=[(j%3 if repeat else j)-m//2 for j in range(m)]
                D=[1]
                for p in poles:
                    D=[x-y*p for x,y in zip(D+[0],[0]+D)]
                num=[x-u*y for x,y in zip(D+[0],[0]+D)]
                for j in range(m):
                    num[j+2]+=(m-j)*D[j]
                P=moments(num,d)
                # Compute log(H/H0) as a Laurent expansion at infinity.
                a=[F(0)]*(d+1)
                loga=[F(0)]*(d+1)
                for j in range(2,d+1):
                    a[j]=F(sum(sum(p**k*u**(j-2-k) for k in range(j-1))
                               for p in poles),L**j)
                    loga[j]=a[j]-sum(F(k,j)*loga[k]*a[j-k] for k in range(1,j))
                total=F(0)
                for j in range(1,d+1):
                    actual=F(P[j]-u**j-sum(p**j for p in poles),L**j)
                    # The weighted argument principle after integration by parts.
                    check(actual==-j*loga[j],('weighted divisor',m,repeat,u,j))
                    total+=actual*F((-1)**j,j*2**j)
                    nonzero+=actual!=0
                    checks+=1
                # The chosen polynomial has derivative bounded by one.
                check(abs(total)<=F(3*m,L**2),'bound independent of pole count')
    print('exact weighted divisor moments',checks,'nonzero',nonzero)


if __name__=='__main__':
    dense()
    buffer()
    divisor()
