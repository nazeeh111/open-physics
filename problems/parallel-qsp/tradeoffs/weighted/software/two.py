"""Check the orientation-preserving obstruction at q=2 by exact arithmetic."""
from fractions import Fraction as F
from math import comb


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def logbox(a):
    # Extract powers of two. Bound each positive atanh series geometrically.
    require(a >= 1, "logarithm domain")
    def small(v):
        t=(v-1)/(v+1)
        partial=2*sum(t**j/j for j in range(1,63,2))
        return partial,partial+2*t**63/(63*(1-t*t))
    k=0
    while a>2:
        a/=2
        k+=1
    l,u=small(a)
    c,d=small(F(2))
    return l+k*c,u+k*d


def variation(p,u,v):
    """Count zeros strictly above u/v via a fixed-weight Jacobi sequence.
    Use integer v^j J_j(u/v) for every j. The sign-variation count
    drops once at each zero of J_p, by orthogonality/interlacing.
    The tested endpoints are not zeros of J_p."""
    A=7*p  # weight exponent 2N
    w=1
    x=(A+2)*u-v
    count=int(x<0)
    sign=1 if x>=0 else -1
    for j in range(1,p):
        den=2*(j+1)*(j+A+1)*(2*j+A)
        a=(2*j+A+1)*((2*j+A)*(2*j+A+2)*(2*u-v)+A*A*v)
        b=2*(j+A)*j*(2*j+A+2)*v*v
        z,rem=divmod(a*x-b*w,den)
        require(rem==0,"Jacobi recurrence mismatch")
        if z:
            s=1 if z>0 else -1
            count+=int(sign!=s)
            sign=s
        w,x=x,z
    if p<=64:
        direct=sum(comb(A+p,j)*comb(p,j)*u**j*(u-v)**(p-j) for j in range(p+1))
        require(direct==x,"Jacobi definition mismatch")
    require(x!=0,"interval endpoint root")
    return count

def check():
    t0,t1=F(25,64),F(63,160)
    theta=F(4,9)
    a=(1-2*theta+F(8,27)*theta**2)/(1-theta)
    require(a==F(371,1215) and a*logbox(F(27))[0]>1,"monotonicity margin")
    require(F(4,3)*8*F(8,7)**7>27,"entropy lower")
    require(7*logbox(F(3))[0]>2*(1+logbox(F(40,3))[1]),"entropy upper at 7/2")
    require(8-F(81,4)*t1>F(1,40) and t1-t0==F(1,320),"phase length")
    gamma=F(1001,1000)
    require(27**2>(gamma/t0)**7,"uniform extra gain")
    # pi < 22/7 and sqrt(40)<19/3.
    gain=theta*logbox(gamma)[0]/(320*F(22,7)*F(19,3))
    require(gain>F(697,10**10),"exponential gain")
    print("possible gamma",gamma,"log gap lower per d in 1e-10 (liminf)",gain*10**10//1)
    for p in (4,8,16,32,64,512,8192):
        left=variation(p,25,64)
        right=variation(p,63,160)
        count=left-right
        require((count+1)*320*3*6>=p,"root lower")
        print("p",p,"endpoint variations",left,right,"inside",count)
    print("constants and fixed-weight Jacobi checks passed")

if __name__=="__main__":
    check()
