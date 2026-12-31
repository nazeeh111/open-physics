"""Formal series at a pole with pairs of masses 1,1 and d^3,d^3.
The three ambient components use the bilinear square 2xy+h^2. The
recurrence is in relative coefficients, with leading minus amplitudes
1 and d*a. In case C the ring imposes a^2=-i*r/6 after order two.
"""
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache

ZERO=(0,)*7

@lru_cache(None)
def times_monomial(x,y,special):
    i,j,t,p,e,h,k=(v+w for v,w in zip(x,y))
    f=Q(1)
    if special:
        u,t=divmod(t,2)
        i+=u
        j+=u
        f=Q(-1,6)**u
    ii,i=divmod(i,2)
    jj,j=divmod(j,3)
    return (i,j,t,p,e,h,k),Q(-1)**ii*Q(2)**jj*f

def poly(x):return x if isinstance(x,P) else P(x)

class P:
    """Sparse Laurent polynomial, with i^2 = -1 and r^3 = 2."""
    special=False
    def __init__(self,x=0):
        self.v=x if isinstance(x,dict) else ({ZERO:Q(x)} if x else {})
    def __bool__(self):return bool(self.v)
    def __add__(self,y):
        y=poly(y)
        if not y:return self
        if not self:return y
        out=self.v.copy()
        for a,b in y.v.items():
            out[a]=out.get(a,0)+b
            if not out[a]:del out[a]
        return P(out)
    __radd__=__add__
    def __neg__(self):return P({a:-b for a,b in self.v.items()})
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        if not isinstance(y,P):
            return P({a:b*y for a,b in self.v.items()}) if y else P()
        if not y or not self:return P()
        out=defaultdict(int)
        for x,b in self.v.items():
            for t,c in y.v.items():
                a,z=times_monomial(x,t,P.special)
                out[a]+=b*c*z
        return P({a:b for a,b in out.items() if b})
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:
            assert len(self.v)==1
            (x,b),=self.v.items()
            assert not any(x[4:])
            a,f=times_monomial(tuple(-l for l in x),ZERO,P.special)
            return P({a:f/b})**(-n)
        if n==0:return P(1)
        if n==1:return self
        t=self**(n//2)
        return t*t*(self if n%2 else 1)
    def __truediv__(self,y):return self*poly(y)**-1
    def __rtruediv__(self,y):return (self**-1)*y
    def __repr__(self):
        return ' + '.join(str(v)+''.join('*'+x+('^'+str(n) if n!=1 else '') for x,n in zip('iradEHK',u) if n) for u,v in sorted(self.v.items())) or '0'

i,r,a,d,E,H,K=(P({tuple(int(j==k) for j in range(7)):Q(1)}) for k in range(7))
def conv(u,v,n):
    return sum((x*v[n-j] for j,x in u.items() if n-j in v),P())
def power(u,f,n):
    return sum(((Q(-1,2)*j-n)*u[j]*f[n-j] for j in range(1,n+1)),P())/n
def pair(u,v,n):
    return conv(u[0],v[1],n)+conv(u[1],v[0],n)+conv(u[2],v[2],n)

def equations(case,order,special=False):
    """Unshifted physical series. Characteristic zero throughout."""
    assert not special or case=="C"
    P.special=special
    times_monomial.cache_clear()
    m=d**3
    q=2*r*d**2
    c={(1,1):P(1),(1,-1):P(-1 if case=='C' else 1),
       (-1,1):i,(-1,-1):(1 if case=='A' else -1)*i}
    u=[{-2:P(1)},{2:P(Q(1,2))},{2:H}]
    v=[{-1:d*a},{1:r*d/a},{1:d*K}]
    w=[{0:E},{0:P(1)},{}]
    squares=[{0:P(1)} for _ in range(2)]
    factors=[{0:P(1)} for _ in range(2)]
    remote_square={t:{0:P(1)} for t in c}
    remote_factor={t:{0:P(1)} for t in c}
    answers={}
    def force(row,j,n):
        total=P()
        for (e,b),cc in c.items():
            f=remote_factor[e,b]
            y=2*conv(f,w[j],n-3)+e*conv(f,u[j],n-3)+b*conv(f,v[j],n-3)
            total+=cc**3*y*[m*e,b,Q(1,2)][row]
        return total
    for n in range(1,order+1):
        for j in range(3):w[j][n]=(1+m)*force(2,j,n)/(n*n)
        for row in ([1,0] if n==2 else [0,1]):
            p=2-row
            vec,other=(u,v) if row==0 else (v,u)
            length=[P(1),q][row]
            X,Y=vec[0][-p],vec[1][p]
            s,f=squares[row],factors[row]
            s[n]=pair(vec,vec,n)/length
            f[n]=power(s,f,n)
            R=(p*p*conv(f,vec[0],n-p)+force(row,0,n-p))/X
            T=(p*p*conv(f,vec[1],n+p)+force(row,1,n+p))/Y
            b=Q(3*p*p,2)
            A,B=n*(n-2*p)+b,n*(n+2*p)+b
            if n==p:
                answers[n,'reg']=A*T-b*R
                # W_n = 2 w^-_n for n = 1,2. Account for the
                # common factor 1+m without introducing a denominator.
                c0=[P(1),m][row]
                c1=[m,P(1)][row]
                total=c1*pair(other,other,n)+8*m*force(2,0,n)/(n*n)
                Z=-s[n]-total/(c0*length)
                x=(R-b*Z)/(A-b)
                y=Z-x
            else:
                det=n*n*(n*n-p*p)
                assert A*B-b*b==det
                x=(B*R-b*T)/det
                y=(A*T-b*R)/det
            vec[0][n-p]=X*x
            vec[1][n+p]=Y*y
            s[n]=pair(vec,vec,n)/length
            f[n]=power(s,f,n)
            vec[2][n+p]=(p*p*conv(f,vec[2],n+p)+force(row,2,n+p))/(n*(n+2*p))
        answers[n,'trace']=(1+m)*(pair(u,u,n)+m*pair(v,v,n))+4*m*pair(w,w,n)
        for e,b in c:
            s=remote_square[e,b]
            f=remote_factor[e,b]
            s[n]=(pair(w,w,n-2)+(pair(u,u,n-2)+pair(v,v,n-2))/4+
                  e*pair(u,w,n-2)+b*pair(v,w,n-2)+e*b*pair(u,v,n-2)/2)/e
            f[n]=power(s,f,n)
    assert all(isinstance(c,Q) for f in answers.values() for c in f.v.values())
    times_monomial.cache_clear()
    return answers
