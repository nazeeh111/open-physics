"""Polynomial arithmetic for the finite quotient checks in star-rank-one.md.

All polynomial lists are in ascending powers. No factorization or field
assumption is made on the defining polynomial of the quotient.
"""
if not __debug__:
    raise RuntimeError("Assertions are required")

def trim(a):
 while a and not a[-1]:a.pop()
 return a
def divp(a,b,p):
 r=a[:]
 q=[0]*max(0,len(a)-len(b)+1)
 ib=pow(b[-1],-1,p)
 while len(r)>=len(b):
    j=len(r)-len(b); v=ib*r[-1]%p; q[j]=v
    for i,w in enumerate(b):r[j+i]=(r[j+i]-v*w)%p
    trim(r)
 return q,r
def monic(f,p):
 a=pow(f[-1],-1,p)
 return [(x*a)%p for x in f]
def gcdp(a,b,p):
 while b:a,b=b,divp(a,b,p)[1]
 return monic(a,p)
def diff(f,p):return trim([i*x%p for i,x in enumerate(f)][1:])
def plus(a,b,p):
 if len(a)<len(b):a,b=b,a
 return trim([(x+y)%p for x,y in zip(a,b)]+a[len(b):])
def minus(a,b,p):return plus(a,[(-v)%p for v in b],p)
def times(a,b,p):
 if not a or not b:return []
 if min(len(a),len(b))<5:
    t=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):t[i+j]+=x*y
    return trim([x%p for x in t])
 bits=((2*p.bit_length()+min(len(a),len(b)).bit_length()+7)//8)
 assert bits<=12
 def enc(f):return int.from_bytes(b''.join(n.to_bytes(bits,'little')for n in f),'little')
 v=(enc(a)*enc(b)).to_bytes(bits*(len(a)+len(b)-1),'little')
 return trim([int.from_bytes(v[j:j+bits],'little')%p for j in range(0,len(v),bits)])
class R:
 modulus=[]
 @classmethod
 def setup(cls,m,p0):
    global p
    p=p0
    cls.modulus=monic(m,p)
    cls.n=len(m)-1
    cls.rev=divp([0]*(2*cls.n-2)+[1],cls.modulus,p)[0] if cls.n>1 else [1]
 def __init__(self,x):
    if isinstance(x,R):self.a=x.a
    elif isinstance(x,int):self.a=trim([x%p])
    else:self.a=divp(trim([i%p for i in x]),R.modulus,p)[1]
 @staticmethod
 def make(x):
    a=object.__new__(R)
    a.a=x
    return a
 def __bool__(self):return bool(self.a)
 def __add__(self,b):return R.make(plus(self.a,R(b).a,p))
 __radd__=__add__
 def __neg__(self):return R.make([(-u)%p for u in self.a])
 def __sub__(self,b):return R.make(minus(self.a,R(b).a,p))
 def __rsub__(self,b):return R(b)-self
 def __mul__(self,b):
    n=R.n
    c=times(self.a,R(b).a,p)
    if len(c)<=n:return R.make(c)
    q=times(c[n:],R.rev,p)[n-2:]
    a=minus(c,times(q,R.modulus,p),p)
    assert len(a)<=n
    return R.make(a)
 __rmul__=__mul__
 def inv(self):
    c,d=self.a[:],R.modulus[:];x,y=[1],[]
    while d:
        q,r=divp(c,d,p)
        c,d=d,r
        x,y=y,minus(x,times(q,y,p),p)
    assert len(c)==1,('nonunit',len(c)-1)
    v=R.make([(k*pow(c[0],-1,p))%p for k in x])
    assert not self*v-1
    return v
 def __pow__(self,n):
    if n==0:return R(1)
    if n==1:return self
    h=self**(n//2)
    return h*h*(self if n%2 else 1)
def rem(a,b):
 r=a[:];inv=b[-1].inv()
 while len(r)>=len(b):
    c=r[-1]*inv
    for i,v in enumerate(b[::-1]):r[-i-1]-=c*v
    trim(r)
 return r
def solve(g,h,regular=False):
 a,b=[trim([R(r)for r in f]) for f in (h,g)]
 while len(b)>1:
    a,b=b,rem(a,b)
    if regular and len(a)>2:assert len(b)==len(a)-1
 assert not b and len(a)>=2
 v=a[-1].inv()
 return [x*v for x in a]
def val(f,x):
 y=R(0)
 for c in f[::-1]:y=y*x+R(c)
 return y
def char_poly(a):
 # traces of powers using the companion matrix and Newton's identities.
 n=R.n;f=R.modulus[::-1]
 trace=[n]
 for k in range(1,n):
    trace.append((-k*f[k]-sum(f[j]*trace[k-j]for j in range(1,k)))%p)
 m=[1];tr=[0];z=R(1)
 for k in range(1,n+1):
    z=z*a
    tr.append(sum(x*y for x,y in zip(trace,z.a))%p)
    m.append(-sum(m[i]*tr[k-i]for i in range(k))*pow(k,-1,p)%p)
 return m[::-1]
