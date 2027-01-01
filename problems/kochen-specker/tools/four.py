"""Four forced steps. Exact rational inequalities and an extremal configuration."""
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import json,sys
import angles
if not __debug__:raise SystemExit('Assertions required')

def check_grid(q=80):
    # Labels 0=A,1=B,2=C,3=D.  For matching parents of C,D the
    # exceptional pairings can be reordered or sent to the chain case.
    S=angles.S
    a=557*S//1000
    def viaC(lo,hi):
        if lo**2<=a*S<=hi**2:return isqrt(2*a*S*S//(a+S))
        z=hi if hi**2<a*S else lo
        return (z*z+a*S)*S//(z*angles.up(2*S*(S+a)))
    def cell(i):return a+i*(S-a)//q,a+((i+1)*(S-a)+q-1)//q
    pairs=list(combinations(range(4),2))
    test=list(combinations_with_replacement(pairs,2))
    assert len(test)==21
    checked=critical=redirect=0
    for i,j in combinations_with_replacement(range(q),2):
        x,u=cell(i);y,v=cell(j)
        b=a*S//u
        for same in (True,False):
            if same:
                c=a*S//v
                d=max(angles.cone(viaC(x,u),viaC(y,v)),angles.cone(x,y),angles.cone(b,c))
            else:
                c=(a*(2*S*S-v*v)-v*angles.up((S*S-a*a)*(S*S-y*y)))//(v*S)
                d=x*S//v
            G=((S,a,x,y),(a,S,b,c),(x,b,S,d),(y,c,d,S))
            for (r,s),(p,h) in test:
                A,B=G[r][s],G[p][h]
                assert S//3<min(A,B) and max(A,B)<=S
                if same and (r,s,p,h) in [(0,2,1,3),(0,3,1,2),(0,2,2,3),(0,3,2,3),(1,2,2,3),(1,3,2,3)]:
                    redirect+=1;continue
                if not same and (r,s,p,h)==(0,1,1,3):
                    critical+=1;continue
                checked+=1
                if (r,s)==(p,h):continue
                W=G[r][p]+G[r][h]+G[s][p]+G[s][h]
                assert W>angles.limit(A,B),(i,j,same,r,s,p,h)
    assert (checked,critical,redirect)==tuple((q*(q+1)//2)*k for k in (35,1,6))
    print('Cap tests:',checked,'discharged,',redirect,'reordered,',critical,'critical')

# Store c0+c1 X+c2 X^2 modulo 16 X^3 -60 X^2 +33 X -4.
class C:
    __slots__=('z',)
    def __init__(self,z):
        if isinstance(z,C):self.z=z.z;return
        if not isinstance(z,(list,tuple)):z=[z]
        assert all(isinstance(a,(F,int)) for a in z) and len(z)<=3
        self.z=tuple(map(F,z))+(F(0),)*(3-len(z))
    def __add__(self,b):return C([i+j for i,j in zip(self.z,C(b).z)])
    __radd__=__add__
    def __neg__(self):return C([-i for i in self.z])
    def __sub__(self,b):return self+-C(b)
    def __rsub__(self,b):return -self+b
    def __mul__(self,b):
        v=[F(0)]*5
        for i,u in enumerate(self.z):
            for j,w in enumerate(C(b).z):v[i+j]+=u*w
        for i in (4,3):
            for j,r in enumerate((4,-33,60)):v[i+j-3]+=v[i]*r/16
        return C(v[:3])
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        p=C(1)
        for _ in range(n):p=p*self
        return p
    def __truediv__(self,b):
        a=C(b)
        mat=[list(q) for q in zip(*[(a*X**i).z for i in range(3)],self.z)]
        for i in range(3):
            k=next(j for j in range(i,3) if mat[j][i])
            mat[i],mat[k]=mat[k],mat[i]
            mat[i]=[w/mat[i][i] for w in mat[i]]
            for j in range(3):
                if j!=i:mat[j]=[x-y*mat[j][i] for x,y in zip(mat[j],mat[i])]
        value=C([w[-1] for w in mat])
        assert value*a==self
        return value
    def __rtruediv__(self,a):return C(a)/self
    def __eq__(self,b):return self.z==C(b).z
    def lower(self):return sum(k*(lo if k>=0 else hi)**i for i,k in enumerate(self.z))
    def upper(self):return -(-self).lower()
    def show(self):return list(map(str,self.z))
def fun(x):return 16*x**3-60*x*x+33*x-4
X=C([0,1])
lo,hi=F(4633993,10**7),F(4633994,10**7)
assert fun(lo)>0>fun(hi) and 48*hi**2-120*lo+33<0 and fun(X)==0
for _ in range(85):
    mid=(lo+hi)/2
    if fun(mid)>0:lo=mid
    else:hi=mid
assert fun(lo)>0>fun(hi)
T=(16+124*X-16*X**2)/225
Y=T/(1-T)
assert T.lower()>F(55787569565518,10**14)**2 and T.upper()<F(55787569565520,10**14)**2
assert Y.lower()>F(9,20)
def critical_poly():
    # F(Y,x). Compare coefficients in x by interpolation at seven points.
    def f(Y,x):
        h=x*(2*x-1)
        return Y*(4*Y+3*h+1)**3-27*(Y+h)*(Y*(1+x*x-2*h)+x*x-h*h)
    p=[C(0) for _ in range(7)]
    for i in range(7):
        v=[F(1)]
        for j in range(7):
            if i==j:continue
            v=[(x-j*y)/(i-j) for x,y in zip([F(0)]+v,v+[F(0)])]
        k=f(Y,i)
        p=[x+k*y for x,y in zip(p,v)]
    def divide(p):
        v=[p[-1]]
        for a in p[-2:0:-1]:v.insert(0,a+X*v[0])
        assert p[0]+X*v[0]==0
        return v
    q=divide(divide(p))
    assert all(a.lower()>b for a,b in zip(q,[20,-54,206,-180,313]))
    assert 4*313*30>180**2 and 4*176*20>54**2
    print('Critical polynomial divisible by (x-X)^2. Positive quartic verified.')
    # Check a second algebraic description and the projected angles.
    assert 18225*T**3-28674*T*T+10449*T-1024==0
    R=T+(1-T)*X*(2*X-1)
    assert (3*R+1)*X==3*R

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def mul(t,a):return tuple(t*x for x in a)
K=1/Y
g=(K,K*X*(1-X),C(1))
def dot(a,b):return sum(x*y*w for x,y,w in zip(a,b,g))
def perp(a,b):return tuple((a[i-2]*b[i-1]-a[i-1]*b[i-2])/g[i] for i in range(3))
def ray(*a):return tuple(map(C,a))
def make():
    A=ray(0,0,1);B=ray(1,0,1)
    U=ray(X,1,1);D=ray(X*(2*X-1),2*X,1)
    P=add(mul(1+K,A),mul(-1,B))
    Q=add(mul((1+K)/dot(B,D),D),mul(-1,B))
    R=mul(1/(4*X-1),add(mul(2*X,P),mul(-K*X**2,Q)))
    W=mul(1/(4*X-1),add(mul(2*X,Q),mul(-1/(K*X),P)))
    S=add(B,R);V=add(B,W)
    rays=[A,B]
    rows=[(A,B,U),(A,U,D),(A,B,S),(B,D,V)]
    for a,b,r in rows:
        assert dot(r,r)*dot(a,b)==dot(a,r)*dot(b,r)
        rays+=[r,perp(a,r),perp(b,r)]
    assert dot(S,V)==0
    e=[]
    norm=[dot(w,w) for w in rays]
    assert all(z.lower()>0 for z in norm)
    assert dot(A,B)**2==T*norm[0]*norm[1]
    for i,j in combinations(range(len(rays)),2):
        v=dot(rays[i],rays[j])
        assert (norm[i]*norm[j]-v*v).lower()>0,(i,j)
        if v==0:e.append((i,j))
        else:assert v.upper()<0 or v.lower()>0
    t=[k for k in combinations(range(len(rays)),3) if all(q in e for q in combinations(k,2))]
    print(len(rays),'distinct rays,',len(e),'edges,',len(t),'bases',e,t)
    def possible(a):
        if any({i,j}<=a for i,j in e):return False
        m=next((v for v in t if a.isdisjoint(v)),None)
        if m is None:return True
        return any(possible(a|{i}) for i in m if i not in ({0,1}-a))
    assert [possible(z) for z in (set(),{0},{1},{0,1})]==[True,True,True,False]
    result=dict(metric=[x.show() for x in g],rays=[[x.show() for x in w] for w in rays],edges=e,bases=t)
    f=Path('cert/four.json')
    data=json.dumps(result,indent=1)+'\n'
    if '--write' in sys.argv and not f.exists():f.write_text(data)
    assert f.read_text()==data
if __name__=='__main__':
    critical_poly();make();check_grid()
    print('Four-step extremum and witness verified.')
