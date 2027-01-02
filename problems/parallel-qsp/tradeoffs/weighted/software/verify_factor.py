"""Independent checks for the Jacobi derivative comparison and the gap.
No numerical special function values or polynomial root solver are used.
"""
from fractions import Fraction as Q
from math import comb, factorial
from check import read,verify
from study import HERE,CASES


def need(statement):
    if not statement:
        raise ArithmeticError("failed exact arithmetic")


def jacobi(N,r):
    return [(-1)**(r-k)*comb(r,k)*comb(2*N+r+k,k) for k in range(r+1)]


def trial(N,r):
    n,m=N+r,r-1
    y=jacobi(N,m)+[0]
    z=jacobi(N,r)
    gamma=Q(r*(2*n-r),2*n)
    A=n*(n-1)
    # Raising identity, including constant and top terms.
    for k in range(r+1):
        h=k*y[k]-(N+k-1)*y[k-1]
        need(gamma*z[k]==n*y[k-1]-gamma*y[k]-h)
    # Beta integration of the three moments of y^2 under the Jacobi weight.
    coefficients=[0]*(2*r+1)
    for i,x in enumerate(y):
        for j,w in enumerate(y):
            coefficients[i+j]+=x*w
    def moment(k):
        return (2*n-1)*sum(Q(v,(2*N+j+k+1)*comb(2*N+j+k,j+k))
                           for j,v in enumerate(coefficients))
    def offdiag_sq(j):
        return Q((j*(2*N+j))**2,(2*N+2*j)**2*((2*N+2*j)**2-1))
    need(moment(0)==1 and 2*moment(1)==1-Q(N*N,A))
    need(moment(2)-moment(1)**2==offdiag_sq(r)+offdiag_sq(m))
    for j,cap in [(r,Q(1)),(m,1-Q(1,2*r))]:
        need(offdiag_sq(j)*Q(A,2*n-1)**2<=(gamma*cap/4)**2)
    for a in [Q(2),Q(3,2),1+Q(1,1024)]:
        def evaluate(c):
            return sum(t*a**i for i,t in enumerate(c))
        H=(n*a-gamma)*evaluate(y)-gamma*evaluate(z)
        need(H<0 and gamma*evaluate(z)/(-H)<=2+Q(1,6*r)+Q(1,24))
    if r>=2:
        rho=Q(r,2*n-r)
        need((2*n+1)*Q(r*(2*n-r),n*n)<=4*r*(1-rho*rho))


def uniform_checks():
    need(Q(1,8)*Q(8,7)**2*Q(49,24)**4<Q(13,10)**4)
    need(Q(169*85,40**2)<9 and Q(7,16)**2>Q(16,85))
    need(sum(c*Q(factorial(k),4**(k+1))
             for k,c in enumerate([0,1,4,Q(26,3),8,Q(8,3)]))==Q(21,32))
    # Three-site bounds. The only exponentials are bounded by short series.
    def exp_lower(x):
        return sum(x**k/factorial(k) for k in range(4))
    e_upper=sum(Q(1,factorial(k)) for k in range(5))+Q(6,5*120)
    need(e_upper**2<Q(15,2))
    need(Q(16,15)/exp_lower(Q(1,3))<Q(4*239,5*250))
    need(Q(32,27)/exp_lower(Q(3,10))<Q(8*99,9*100))
    need(Q(32,243)*e_upper**2/exp_lower(Q(3,10))<Q(4,5))
    # Fourier identity constants, checked on rational inputs in the allowed range.
    count=0
    for S in [3,4,5,9,44]:
        rho=Q(1,2*S+1)
        for j in range(1,48):
            z=rho*j/48
            B=z*(1+rho)**2/((1-rho*z)*(rho-z))
            t=(1+z)/(1+rho)
            A=2*S+1
            need((A-t)*(1-t)*(1+B)==t*t)
            exp_entropy=(A/(A-t))**A/(1-t)
            need(B/exp_entropy==z*((1-rho*z)/(1+rho))**(2*S))
            count+=1
    print("checked conformal and entropy constants",count)


def records():
    count=0
    for d,q in CASES:
        rows=verify(read(HERE/"records"/f"d{d}q{q}.json"))
        for r,((lower,_),(_,upper)) in enumerate(rows,1):
            if r<2:
                continue
            e=r if r%2==0 else r-2
            need(Q(lower,upper)**(2*d)>=Q(5,4)**((d-r)*e))
            count+=1
    print("weighted rows beating the explicit three-site floor",count)


if __name__=="__main__":
    count=0
    for r in range(1,17):
        for N in [3*r,3*r+1,4*r,17*r+2,2000*r]:
            trial(N,r)
            count+=1
    print("checked Jacobi raising identities and exact variances",count)
    uniform_checks()
    records()
