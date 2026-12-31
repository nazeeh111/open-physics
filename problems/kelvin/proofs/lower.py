"""Integer and rational endpoint checks for the contact inequality in contact.md."""
from fractions import Fraction as F
from collections import deque
from math import isqrt,comb
C=F(9,2);K=F(233,100);h=F(77,125);D=F(355,100000)
def cube():
    # Verify [(2C-1)(x+1)+K]^3 - 4 C^3 x(x+3)^2 >= 0 for x>=0.
    a=2*C-1
    p=[comb(3,k)*a**k*(a+K)**(3-k)-4*C**3*v for k,v in enumerate((0,9,6,1))]
    def shift(t):
        return [sum(p[j]*comb(j,k)*t**(j-k) for j in range(k,4)) for k in range(4)]
    assert min(shift(4))>0
    bottom=10**6
    for m in range(40):
        q=shift(F(m,10))
        for i in range(4):
            v=sum(q[k]*F(comb(i,k),comb(3,k)*10**k) for k in range(i+1))
            bottom=min(bottom,v)
    assert bottom>0
    return bottom
def radial(N=10000):
    # Spherical average of a cone of radius h with peak at radius s.
    # Bound the sliding maximum on the entire r-bin using all s-bins in range.
    B=10**16;H=int(h*N)
    assert H==h*N
    def envelope(j):
        if j<2*N-H or j>=2*N+H:return 0
        d=max(0,j-2*N,2*N-j-1)
        # Numerator decreases in |s-2|, and s >= j/N.
        return -((-(H-d)**2*(H+2*d)*B)//(24*j*N*N))
    total=0;queue=deque()
    for j in range(1,4*N+H):
        v=envelope(j)
        while queue and queue[-1][1]<=v:queue.pop()
        queue.append((j,v))
        i=j-N
        if i<0:continue
        while queue[0][0]<i-N:queue.popleft()
        total+=((i+1)**3-i**3)*queue[0][1]
    return F(total,N**3*B)
def sqrt_up(x):
    b=10**13
    return F(isqrt(x.numerator*b*b//x.denominator)+1,b)
def cost(delta=D,N=5000):
    # Split the deficit into bulk and boundary parts. Bound each by its high endpoint.
    a=4*K*sqrt_up(F(1,3))
    extra=h*delta*(2*(1+sqrt_up(F(2)))*C+1)
    top=0
    for j in range(N):
        v=delta*(j+1)/N;t=delta*(N-j)/N
        def phi(b):return 2*v/3+sqrt_up(b*v+4*v*v/9)
        val=a*phi(F(2,3))+2*phi(F(2,5))+2*sqrt_up(2*t*(1+delta))+extra
        top=max(top,val)
    return top
def pi_lower():
    # Machin's formula. Even number of alternating terms gives a lower bound.
    def atan(q,n):return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
    return 16*atan(5,12)-4*atan(239,3)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    b=cube();m=radial();u=cost()
    print('positive Bernstein floor',b)
    print('radial envelope upper',m)
    print('sphere lower',h-m,'bulk + trace + tilt upper',u)
    print('separation (down, 1e-9)',10**9*(h-m-u)//1)
    assert h-m>u
    k=F(48531,10000)
    assert (1+D)**3*36*pi_lower()>k**3
    print('relative deficit at least',D,'full unit-cell lower bound greater than',k)
