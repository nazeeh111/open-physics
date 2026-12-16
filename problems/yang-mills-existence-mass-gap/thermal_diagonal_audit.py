"""Noncommutative plaquette triangle orientation and diagonal quotient tests."""
from itertools import product
from fractions import Fraction as Q

def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

def inv(q):
    return (q[0],-q[1],-q[2],-q[3])

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

basis=[tuple(int(i==j)*s for i in range(4))
       for j,s in product(range(4),(-1,1))]
ngood=nbad=0
for a,b,c,d in product(basis,repeat=4):
    # Bottom x, right t, top x, left t respectively.
    curl=mul(mul(a,b),mul(inv(c),inv(d)))
    # Opposite vertices are (0,1), (1,0) in this order.
    lower=mul(inv(d),a)
    upper=mul(c,inv(b))
    assert dot(lower,upper)==curl[0]
    # Reflection (x,t)->(1-t,1-x) sends x advances to reversed t.
    aa,bb,cc,dd=inv(b),inv(a),inv(d),inv(c)
    assert mul(inv(dd),aa)==upper
    assert mul(cc,inv(bb))==lower
    ngood+=1
    nbad+=dot(mul(a,inv(d)),upper)!=curl[0]
assert nbad>0

def identify(x,t,L):
    n,m=x+t,x-t
    turns,k=divmod(n,L)
    return k,(m-turns*L)%(2*L)

ngrid=0
for L in (4,8,12,16):
    states={identify(x,t,L) for x,t in product(range(L),repeat=2)}
    assert states=={(k,m) for k in range(L) for m in range(2*L)
                    if (k-m)%2==0}
    for x,t in product(range(-L,L+1),repeat=2):
        assert identify(x+L,t,L)==identify(x,t,L)==identify(x,t+L,L)
        n,m=identify(x,t,L)
        # Centre of the xt plaquette has n+1,m, hence opposite parity.
        assert (n+1-m)%2==1
        sx=(m+1-(n+1==L)*L)%(2*L)
        st=(m-1-(n+1==L)*L)%(2*L)
        assert identify(x+1,t,L)==((n+1)%L,sx)
        assert identify(x,t+1,L)==((n+1)%L,st)
        for k in range(3):
            nx,mx=identify(x+k,t+k,L)
            assert nx==(n+2*k)%L
            assert (mx-m+(n+2*k)//L*L)%(2*L)==0
        ngrid+=1

ncovers=0
for q in (1,3,5,7):
    for w in (4,8):
        L=q*w
        # Compare quotient classes in the two presentations of a short cover.
        for x,t in product(range(-2*L,2*L+1),repeat=2):
            tilted=(x+t)%(2*w)==0 and (x-t)%(2*L)==0
            axial=t%w==0 and (x-t)%(2*L)==0
            assert tilted==axial
            ncovers+=1
        # Exact normalization after the time Holder and space CS cuts.
        assert Q(2,2*q)+Q(w,L)==Q(2*w,L)
        assert Q(1,2*q)/2==Q(1,4*q)
print("quaternion triangle and reversed-order failures",ngood,nbad)
print("diagonal grid points and cover vectors",ngrid,ncovers)
