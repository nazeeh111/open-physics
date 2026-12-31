"""Check the exceptional pair of equal inner lengths. See star-rank-one.md.

Compute all six independent inertial components and both scalar constraints.
The quotient contains ALL roots of the fifth-degree mass equation and both
choices of exterior square root in the specified case. No root is selected.
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError('Assertions are required')

def reduce5(a):
    a=list(a)+[0]*max(0,5-len(a))
    while len(a)>5:
        x=a.pop()*pow(60,-1,p)
        for j,v in enumerate([-347,0,128,-75,0]):
            a[len(a)-5+j]-=v*x
    return tuple(x%p for x in a)

def mul(a,b):
    co=[0]*9
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            co[i+j]+=x*y
    return reduce5(co)

def add(a,b):
    return tuple((u+v)%p for u,v in zip(a,b))

O=(0,)*5

class Ring:
    def __init__(self,v=0,b=O):
        if isinstance(v,Ring):
            self.a,self.b=v.a,v.b
        elif isinstance(v,tuple):
            self.a,self.b=reduce5(v),reduce5(b)
        else:
            assert isinstance(v,(int,Q))
            self.a,self.b=reduce5([v.numerator*pow(v.denominator,-1,p)]),O
    def __bool__(self):return self.a!=O or self.b!=O
    def __neg__(self):return Ring(tuple(-x for x in self.a),tuple(-x for x in self.b))
    def __add__(self,v):
        v=Ring(v)
        return Ring(add(self.a,v.a),add(self.b,v.b))
    __radd__=__add__
    def __sub__(self,v):return self+-Ring(v)
    def __rsub__(self,v):return -self+v
    def __mul__(self,v):
        v=Ring(v)
        ac=mul(self.a,v.a)
        if self.b==v.b==O:return Ring(ac)
        bd=mul(self.b,v.b)
        return Ring(add(ac,mul(bd,constant)),add(add(mul(self.a,v.b),mul(self.b,v.a)),mul(bd,linear)))
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        if n==0:return Ring(1)
        if n==1:return self
        a=self**(n//2)
        return a*a*(self if n%2 else 1)
    def inv(self):
        # Multiplication matrix on basis (1,t,...,t^4,chi,chi*t,...).
        basis=[Ring(O,tuple(int(i==j) for i in range(5))) for j in range(5)]
        basis=[Ring(a.b)for a in basis]+basis
        cols=[self*b for b in basis]
        rows=[list(z)+[int(i==0)] for i,z in enumerate(zip(*(v.a+v.b for v in cols)))]
        for i in range(10):
            j=next(j for j in range(i,10) if rows[j][i])
            rows[i],rows[j]=rows[j],rows[i]
            d=pow(rows[i][i],-1,p)
            rows[i]=[v*d%p for v in rows[i]]
            for l in range(10):
                if l!=i:
                    rows[l]=[(x-rows[l][i]*y)%p for x,y in zip(rows[l],rows[i])]
        v=Ring(tuple(r[-1] for r in rows[:5]),tuple(r[-1] for r in rows[5:]))
        assert not (self*v-1)
        return v
    def __truediv__(self,o):return self*Ring(o).inv()
    def __rtruediv__(self,o):return self.inv()*o

# Edge slopes are 0 and +/-sqrt(Y). Evaluate via pairs A + slope*B.
def check(prime,opposite):
    global p,constant,linear
    p=prime
    assert p>60 and all(p%i for i in range(2,isqrt(p)+1))
    constant=linear=O
    t=Ring((0,1))
    Y=1+t**3
    r=Y*t**2/(4-t**2)
    assert not (165*r-75*Y-272)
    chi=Ring(O,(1,))
    if opposite:
        constant=(-Y*t**9).a
        tau,chi2=chi,Ring()
        assert not (tau**2+Y*t**9)
    else:
        m=1/(1+t**-9)
        constant=(-Y**2*m).a
        linear=(2*Y*m).a
        tau,chi2=Ring(),chi
        assert not ((Y-chi2)**2+chi2**2/t**9)
    # k=0 is the leading term. Series in z^(1/2).
    lead=[Ring(x) for x in (1,0,1,0,0,1)]
    coeff=[lead]
    S=Ring()
    def mult(x,y):return (x[0]*y[0]+Y*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def plus(x,y):return x[0]+y[0],x[1]+y[1]
    def times(a,x):return a*x[0],a*x[1]
    def conv(u,v,k):
        return sum((u[i]*v[k-i]for i in range(k+1)),Ring())
    def equations(n,vec):
        # The exterior strength S is another unknown at n=2.
        amplitude=vec[6] if n==2 else S
        a,b,c,d,h,k=map(list,zip(*(coeff+[vec[:6]])))
        P=[conv(a,c,j)+r*conv(h,h,j)for j in range(n+1)]
        Qv=[conv(b,d,j)+r*conv(k,k,j)for j in range(n+1)]
        W=[(conv(b,c,j)+conv(a,d,j))*Q(1,2)+r*conv(h,k,j)for j in range(n+1)]
        # Relative squared lengths on the two nonzero slopes and the zero slope.
        denom=1/(Y+r)
        edge=[((P[j]*Y+Qv[j])*denom,2*W[j]*denom)for j in range(n+1)]
        other=[(x/r,Ring())for x in Qv]
        def powseries(x,exp):
            out=[(Ring(1),Ring())]
            for j in range(1,n+1):
                val=(Ring(),Ring())
                for l in range(1,j+1):
                    val=plus(val,times(((exp+1)*l-j)/j,mult(x[l],out[j-l])))
                out.append(val)
            return out
        g=powseries(edge,Q(-3,2))
        b0=powseries(other,Q(-3,2))
        L=[u for u,v in g]
        B=[v for u,v in g]
        C=[(u-v)/Y for (u,_),(v,_)in zip(g,b0)]
        ext=ext2=pot=Ring()
        if n>=2:
            if n==2:
                ext,ext2,pot=amplitude,amplitude*tau,amplitude
            if n==3:
                ext=-amplitude*(a[1]+tau*b[1])*Q(3,2)
                ext2=-amplitude*(tau*a[1]+chi2*b[1])*Q(3,2)
                pot=ext*Q(1,3)
            if n==4:
                mean=a[2]+tau*b[2]
                square=a[1]**2+2*a[1]*b[1]*tau+chi2*b[1]**2
                ext=amplitude*(-Q(3,2)*mean+Q(15,8)*square)
                ext2=amplitude*(-Q(3,2)*(tau*a[2]+chi2*b[2])+Q(15,8)*(tau*a[1]**2+2*a[1]*b[1]*chi2+Y*tau*b[1]**2))
                pot=amplitude*(-Q(1,2)*mean+Q(3,8)*square)
        U=((Y+r)*powseries(edge,Q(-1,2))[n][0]-r*powseries(other,Q(-1,2))[n][0])/Y
        j=Q(n,2)
        out=[]
        for m0,m1,q0,F,G in [(a,b,j-2,0,0),(c,d,j+2,ext,ext2),(h,k,j,0,0)]:
            out.extend([q0*q0*m0[n]-4*(conv(L,m0,n)+conv(B,m1,n)+F),
                        q0*q0*m1[n]-4*(conv(B,m0,n)+conv(C,m1,n)+G)])
        return out+[P[n]+Qv[n]+4*pot/(j*j),U+pot]+([W[n]-1]if n==1 else [])
    for n in range(1,5):
        size=7 if n==2 else 6
        b=equations(n,[Ring()]*size)
        cols=[[x-y for x,y in zip(equations(n,[Ring(int(i==j)) for i in range(size)]),b)]for j in range(size)]
        mat=[list(v)for v in zip(*(cols+[b]))]
        piv=[]
        for col in range(size):
            i=len(piv)
            J=next((j for j in range(i,len(mat))if mat[j][col]),None)
            if J is None:continue
            mat[i],mat[J]=mat[J],mat[i]
            z=mat[i][col].inv()
            mat[i]=[x*z for x in mat[i]]
            for j in range(len(mat)):
                if i!=j:
                    mat[j]=[x-mat[j][col]*y for x,y in zip(mat[j],mat[i])]
            piv.append(col)
        print('case',opposite,'prime',prime,'order',n,'pivots',piv,flush=True)
        for v in mat[len(piv):]:
            if v[-1]:
                assert n in (3,4)
                if n==4:
                    assert piv==[0,1,2,3,5]
                    assert all(not (x-2*r*y) for x,y in zip(cols[4],cols[1]))
                else:
                    assert len(piv)==size
                v[-1].inv()
                print('inconsistency',v[-1].a,v[-1].b,flush=True)
                return
        assert len(piv)==size
        sol=[-v[-1] for v in mat[:size]]
        assert not any(equations(n,sol))
        coeff.append(sol[:6])
        if n==2:S=sol[6]
    raise AssertionError('No contradiction')

if __name__=='__main__':
    assert all((60*t**5-75*t**3+128*t*t-347)%19 for t in range(19))
    for opposite in [False,True]:
        check(1009,opposite)
        check(1013,opposite)
