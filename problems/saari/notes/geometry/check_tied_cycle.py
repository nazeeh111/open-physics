"""Oppositely grouped binary masses. Run with Python 3.10+ and assertions."""
from binary_series import equations, P, i, r, d, a, E, Q
from math import isqrt
from functools import reduce

if not __debug__:
    raise RuntimeError("Assertions are required")

def signs():
    # Descartes and monotonic interval bounds for the two positive roots.
    s,t=Q(12599210,10**7),Q(12599211,10**7)
    assert s**3<2<t**3 and 2*s*s>Q(5,2)*t
    l=Q(998,1000)
    assert (1+l**3)*(1+Q(5,2)*s*l**5+2*s*s*l**10+l**15)>2*(2+Q(5,2)*t+2*t*t)*l**9
    assert (1+l**6+4*l**3)**3/4 > (1+1/s**2)**2*(1+2*t)/2
    f=equations('A',4)
    assert not f[2,'reg']
    X=i*a**2
    A0=Q(2,3)*d**3+Q(512,3)*d**9+128*r/d-Q(11,30)*r*d**5+Q(640,3)*r**2*d**4
    B0=Q(4096,3)/d**3+Q(169,45)*d**3-Q(100,9)*d**6-Q(7168,3)*d**12+512*r*d**2+Q(44,5)*r*d**8-2048*r**2*d**7
    A=A0+Q(112,45)*d**3*E-Q(7,6)*d**5*X+Q(31,120)*r**2*d**5/X
    B=B0-64*d**6*E+(42*d**8+Q(19,2)*r**2*d**3)*X+(Q(57,20)*r*d**3-Q(23,10)*r**2*d**8)/X
    assert not f[3,'trace']-(1-i)*(1+d**3)*A
    assert not f[4,'trace']-(1+d**3)*B
    def limits(poly):
        low,high=0,0
        for (iv,j,av,p,e,h,k),q in poly.v.items():
            assert iv==av==e==h==k==0
            x=q*s**j*l**max(p,0)
            y=q*t**j*l**min(p,0)
            low+=min(x,y)
            high+=max(x,y)
        return low,high
    assert 640<limits(A0)[0] and limits(A0)[1]<700
    assert -3900<limits(B0)[0] and limits(B0)[1]<-3400
    assert Q(112,45)*l**3>Q(12,5) and Q(112,45)<Q(5,2)
    assert Q(31,120)*s*s*l**5>Q(39,100)
    assert 64*l**6>63 and 42*l**8>41
    assert 0<Q(23,10)*s*l**5-Q(57,20)
    assert t*(Q(23,10)*t-Q(57,20))<Q(7,100)
    # X>0: cancel E. X<0: bound the inverse term in B by one fifth
    # of the corresponding term in A.
    assert 63*640>Q(5,2)*3900 and 41*Q(12,5)>64*Q(7,6)
    assert 63*Q(39,100)>Q(5,2)*Q(7,100)
    assert Q(39,100)>5*Q(7,100)
    print('A: two real equations incompatible for E >= 0')
    f=equations('B',3)
    assert not f[2,'reg']-4*i*d**4*(6*a-r/a)
    imaginary=(1+d**3)*(Q(98,15)*d**2/a+36*a*d**7+Q(146,45)*r*d**7/a+Q(122,15)*r**2*a*d**2)
    assert all(u[0]==u[5]==u[6]==0 for u in (f[3,'trace']-i*imaginary).v)
    print('B: nonzero imaginary part')
    f=equations('C',2)
    assert not f[2,'reg']-4*d**4*(6*a*(i-1)-(1+i)*r/a)

# Polynomial operations, coefficients in a commutative ring.
def trim(f):
    while f and not f[-1]:f.pop()
    return f
def add(f,g):
    return trim([(f[j] if j<len(f) else 0)+(g[j] if j<len(g) else 0)
                 for j in range(max(len(f),len(g)))])
def scale(c,f):return trim([c*x for x in f])
def sub(f,g):return add(f,scale(-1,g))
def mul(f,g):
    if not f or not g:return []
    h=[0]*(len(f)+len(g)-1)
    for j,x in enumerate(f):
        for k,y in enumerate(g):
            h[j+k]+=x*y
    return trim(h)
def mp(*args):return reduce(mul,args,[1])
def pw(f,n):return mp(*([f]*n))

def red(f):return trim([x%prime for x in f])
def divmodp(a,b):
    a=red(a)
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b)
        q[j]=a[-1]*pow(b[-1],-1,prime)%prime
        a=red(sub(a,[0]*j+scale(q[j],b)))
    return q,a

class R:
    """Residue ring modulo p and the angular polynomial. No field assumption."""
    def __init__(self,x):
        if isinstance(x,R):self.co=x.co
        else:self.co=divmodp(x if isinstance(x,list) else [x],modulus)[1]
    def __bool__(self):return bool(self.co)
    def __add__(self,y):return R(add(self.co,R(y).co))
    __radd__=__add__
    def __mul__(self,y):return R(mul(self.co,R(y).co))
    __rmul__=__mul__
    def __neg__(self):return R(scale(-1,self.co))
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return R(y)+(-self)
    def inv(self):
        f,g=modulus,self.co
        v,w=[],[1]
        while g:
            q,h=divmodp(f,g)
            f,g=g,h
            v,w=w,red(sub(v,mul(q,w)))
        assert len(f)==1, ('nonunit',f)
        z=R(scale(pow(f[0],-1,prime),v))
        assert (self*z).co==[1]
        return z

def test_C(sol,p,ii,rr,aa):
    global modulus,prime
    prime=p
    assert all(p%j for j in range(2,isqrt(p)+1))
    assert (ii**2+1)%p==(rr**3-2)%p==(6*aa**2+ii*rr)%p==0
    A=5*rr*pow(2,-1,p)
    B=2*rr*rr
    modulus=red(mul([1,0,0,1],[1]+[0]*4+[A]+[0]*4+[B]+[0]*4+[1]))
    modulus[9]=(-2*(2+A+B))%p
    assert len(modulus)==19 and modulus[0]==1
    dp={0:R(1)}
    def coeff(k):
        if k not in dp:
            dp[k]=R([0]*k+[1]) if k>=0 else coeff(-k).inv()
        return dp[k]
    def terms(n):
        out={}
        for (b,j,s,k,v,h,w),c in sol[n,'trace'].v.items():
            assert (h-w)%2==0 and v+2*(h//2+h%2)+w//2<=n//2-1
            assert h//2+h%2<=(n//2-1)//2
            val=(pow(ii,b,p)*pow(rr,j,p)*pow(aa,s,p)*c.numerator*pow(c.denominator,-1,p))%p
            idx=h//2,h%2,w//2
            out[idx]=add(out.get(idx,[]),[0]*v+[val*coeff(k)])
        return out
    base=terms(4)
    assert set(base)=={(0,0,0),(0,0,1)} and len(base[0,0,1])==1
    K=scale(-base[0,0,1][0].inv(),base[0,0,0])
    def replace(n):
        out={}
        for (h,j,w),f in terms(n).items():
            out[h,j]=add(out.get((h,j),[]),mul(f,pw(K,w)))
        return out
    L,M,N=map(replace,(6,8,10))
    assert set(L)|set(M)=={(0,0),(1,0),(0,1)}
    det=sub(mul(L[1,0],M[0,1]),mul(L[0,1],M[1,0]))
    h=sub(mul(L[0,1],M[0,0]),mul(L[0,0],M[0,1]))
    j=sub(mul(L[0,0],M[1,0]),mul(L[1,0],M[0,0]))
    f=sub(mp(det,h,K),mul(j,j))
    g=[]
    for (s,v),c in N.items():g=add(g,mp(c,pw(h,s),pw(j,v),pw(det,2-s-v)))
    assert len(f)==len(g)==7
    f[-1].inv()
    seq=[]
    while g:
        seq.append(len(g)-1)
        inv=g[-1].inv()
        while len(f)>=len(g):
            f=sub(f,[0]*(len(f)-len(g))+scale(inv*f[-1],g))
        f,g=g,f
    assert seq[-1]==0
    print('C: modulus',p,'images',ii,rr,aa,'unit pivots at degrees',seq)
    print('Angular polynomial',modulus)

if __name__=='__main__':
    signs()
    result=equations('C',10,special=True)
    assert not result[2,'reg'] and not result[1,'reg']
    assert all(isinstance(c,Q) for f in result.values() for c in f.v.values())
    test_C(result,101,10,26,23)
    test_C(result,149,44,70,35)
