"""Exact noncommuting row coefficients and doubled-layer normalization."""
from fractions import Fraction as F
from itertools import product

def tr(x):
    return x[0][0] + x[1][1]

def transpose(x):
    return tuple(zip(*x))

def mul(x, y):
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in transpose(y))
                 for row in x)

def diag(x,y):
    return ((x,F(0)),(F(0),y))

def power(x,n):
    a=diag(1,1)
    for _ in range(n):
        a=mul(x,a)
    return a

def thermal(x,z):
    return tr(mul(x,z))

def wilson_row():
    count=0
    strict=0
    for e1,e2,ang,h in product([F(1),F(3,4)],[F(1,3),F(2,5)],range(1,4),[1,2]):
        t=diag(e1,e2)
        s=8
        c=F(ang*ang-1,ang*ang+1)
        u=F(2*ang,ang*ang+1)
        x=((c,u),(-u,c))
        assert mul(x,transpose(x))==diag(1,1)
        a=mul(mul(power(t,h),x),power(t,s//2-h))
        b=mul(transpose(a),a)
        k=power(t,s)
        if ang>1:assert mul(b,k)!=mul(k,b)
        for n in [2,4,6,8]:
            for m in range(1,n+1):
                lhs=thermal(power(b,m),power(k,n-m))**n
                rhs=tr(power(b,n))**m * tr(power(k,n))**(n-m)
                assert 0 <= lhs <= rhs
                if m<n:strict+=int(lhs<rhs)
                # Sixteen copies after shortening the four coordinates.
                assert F(16,m)*F(m,n)*F(1,n)**3 * F(n,2)**4==1
                assert tr(power(b,n))<=tr(power(b,2))**(n//2)
                count+=1
    assert strict>0
    print(count,"row cases pass,",strict,"strict")

def doubled_layer():
    failures=0
    for ratio,u in product([F(1,3),F(2,3),F(7,8)],range(1,9)):
        t=diag(F(1),ratio)
        a=power(t,u)
        W=tr(power(t,2*u))
        assert tr(mul(a,transpose(a)))==W
        assert W<=tr(t)
        if W>1:failures+=1
    assert failures==24
    print(failures,"doubled-layer controls require full heat trace")

if __name__=='__main__':
    wilson_row()
    doubled_layer()
