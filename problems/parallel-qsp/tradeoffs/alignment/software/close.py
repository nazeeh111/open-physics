"""Independent rational checks of equal-size obstructions. No numerical transcendental evaluations."""
from fractions import Fraction as Q
from math import factorial


def require(ok):
    if not ok:
        raise ArithmeticError("comparison failed")


def exp_bounds(x, d=12):
    a=sum(x**i/factorial(i) for i in range(d+1))
    return a,a+x**(d+1)/factorial(d+1)/(1-x/(d+2))


def check(q,c,W,x,old=False):
    N=2*q-1
    m=q-1
    T=c**N
    v=1-1/T
    eta=m*(c-1)-v
    A=c/W**(N-2)
    B=c*W**2
    require(q>=32 and 1<A<c<B and W>1)
    require(A**2*B**(N-2)==T)
    require(0<eta<1)
    require(5+(N-4)*(1-1/c)>=T)
    require((N-2)*(B-1)<2*(1+A))
    require(2*(1+1/A)+(N-2)*(1-1/B)>T-1)
    Z=v*v/4+(1+1/A)**2/2+(N-2)*(1-1/B)**2/4
    require(Z<3<2*(T-1)<=2*q)
    require(A*B**(m-1)==c**m/W)
    require(A**2*B**(m-2)<A*B**(m-1))
    require(0<x<1 and (1-v*x)*(1+(B-1)*x)**m>W**N)
    require(T/(A*B**(m-1))==c**q*W)
    if old:
        require(T<exp_bounds(Q(8,5))[0])
    return T


def check_formula(q,c):
    """Check the TeX choice of W without reducing million-bit fractions."""
    N=2*q-1
    m=q-1
    T=c**N
    v=1-1/T
    eta=m*(c-1)-v
    W=1+min(Q(1,N*N),eta*eta/(4*N))
    x=eta/2
    require(0<eta<1 and 1<W and W**(N-2)<c)
    B=c*W**2
    require((N-2)*(B-1)<4)
    require(5+(N-4)*(1-1/c)>=T)
    require((N-2)*(1-1/B)**2<3)
    # Clear denominators before raising to large powers.
    y=1-v*x
    z=1+(B-1)*x
    left=y.numerator*z.numerator**m*W.denominator**N
    right=y.denominator*z.denominator**m*W.numerator**N
    require(left>right)


def root(q):
    """Enclose c_* = exp(2 t_q / N) by signs of an integer polynomial."""
    N=2*q-1
    m=q-1
    def positive(c):
        return m*(c-1)>1-1/c**N
    M=1<<180
    lo=M
    hi=M+1+(2*M)//N
    require(not positive(Q(lo,M)) and positive(Q(hi,M)))
    while hi-lo>1:
        mid=(lo+hi)//2
        if positive(Q(mid,M)):
            hi=mid
        else:
            lo=mid
    require((1-m*(Q(lo,M)-1))*Q(lo,M)**N>1)
    require((1-m*(Q(hi,M)-1))*Q(hi,M)**N<1)
    require(Q(N,M)<Q(1,10**50))
    return Q(hi+1,M)


def run():
    require(exp_bounds(Q(79,50))[0]>Q(24,5))
    require(exp_bounds(Q(19,10))[1]<Q(669,100))
    require(exp_bounds(Q(2))[0]>7)
    require(5+59*Q(19,649)>Q(669,100))
    require(Q(62,63)*Q(19,20)>Q(93,100))
    require(Q(62,63)-Q(2*5,24)>Q(1,2))
    require(3*Q(61,60)<4)
    require(Q(9,4)+Q(9,4*63)<3)
    print("global rational bounds passed")
    check(100,Q(100807,100000),1+Q(1,10**9),Q(1,500),True)
    print("supplied q=100, c=100807/100000, W=1+10^-9, x=1/500 passed")
    for q,c in [(32,Q(103,100)),(64,Q(507,500)),(100,Q(100969,100000))]:
        check_formula(q,c)
        # Use small dyadic rational changes W. These concrete witnesses
        # are checked directly, independent of the universal W formula.
        W=1+Q(1,2**20)
        x=Q(1,100)
        T=check(q,c,W,x)
        require(T>exp_bounds(Q(8,5))[1])
        if q==100:
            require(T>exp_bounds(Q(19,10))[1])
        print("above 0.80",q,c,W,x,"verified")
    for q in [32,100]:
        c=root(q)
        W=1+Q(1,1<<400)
        x=Q(1,1<<190)
        check(q,c,W,x)
        print("t_q gap < 10^-50",q,c.numerator,"/2^180", "W=1+2^-400 x=2^-190 verified")


if __name__=="__main__":
    run()
