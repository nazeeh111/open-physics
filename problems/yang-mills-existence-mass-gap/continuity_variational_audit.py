"""Rational Gram and smoothing controls in a family of finite spaces."""
from fractions import Fraction as F
from itertools import product

def adj(a):
    return tuple(zip(*a))

def scale(c,a):
    return tuple(tuple(c*x for x in row) for row in a)

def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in adj(b))
                 for row in a)

def add(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def apply(a,x):
    return tuple(dot(row,x) for row in a)

def inv(a):
    (b,c),(d,e)=a
    return scale(F(1)/(b*e-c*d),((e,-c),(-d,b)))

one=((1,0),(0,1))
comp=adjoint=resp=0
for n,m,k in product(range(1,9),range(1,7),range(1,5)):
    b=((m,F(1,n)),(k,-n))
    y=((k,m),(F(-1,m),n))
    w=F(k,k+n)
    mean=add(scale(w,b),scale(1-w,y))
    g=add(one,add(scale(w,mul(adj(b),b)),scale(1-w,mul(adj(y),y))))
    r=inv(g)
    assert mul(r,g)==one
    v=(n,-m)
    u=apply(r,v)
    assert dot(u,u)+w*dot(apply(b,u),apply(b,u))+(1-w)*dot(apply(y,u),apply(y,u))==dot(u,v)
    assert adj(mul(mean,r))==mul(r,adj(mean))
    adjoint+=int(adj(mul(mean,r))!=mul(adj(mean),r))
    comp+=1
    h=((0,0),(0,n))
    a=add(mean,adj(mean))
    d=add(mul(h,a),scale(-1,mul(a,h)))
    j=add(mul(a,d),scale(-1,mul(d,a)))
    assert j[0][0]==2*n*a[1][0]**2
    resp+=1
assert adjoint>0
print(comp,"variational identities,",adjoint,"reversals detected,",resp,"response signs passed")
