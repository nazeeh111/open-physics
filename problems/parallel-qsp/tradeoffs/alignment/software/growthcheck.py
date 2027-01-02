"""Compressed checks at growing losses. Integer interval logs in natural units."""
from fractions import Fraction as F
from functools import lru_cache

BITS=380
S=1<<BITS


def check(v):
    if not v:raise ArithmeticError('failed')


@lru_cache(None)
def logunit(y):
    check(1<=y<=2)
    v=(y-1)/(y+1)
    a,b=v.numerator,v.denominator
    u=2*S*a//b
    U=-((-2*S*a)//b)
    lo=hi=0
    for j in range(140):
        lo+=u//(2*j+1)
        hi+=-((-U)//(2*j+1))
        u=u*a*a//(b*b)
        U=-((-U*a*a)//(b*b))
    # Remaining tail <=3^(−280)<2^(−380).
    return lo,hi+1


def log(x):
    check(x>=1)
    j=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**j:j-=1
    a,b=logunit(F(x,2**j))
    c,d=logunit(F(2))
    return a+j*c,b+j*d


def add(x,y):return x[0]+y[0],x[1]+y[1]


def scale(x,f):
    z=x[0]*f,x[1]*f
    return min(z),max(z)


def loss(M,m,dense):
    if not m:return 0,0
    if dense:
        return add(scale(log(F(M+m,M)),M),scale(log(F(M+m,m)),m))
    return add(scale(log(F(M+2*m,M)),F(M,2)),scale(log(F(2*(M+2*m),m)),m))


def bracket(x,y,N=10**8):
    lo,hi=x
    v,w=y
    a=lo*N//w
    b=-((-hi*N)//v)
    check(a>=0 and b-a<=2)
    return a,b


def test(k,t,dense):
    N=t**24
    m=k*t-1
    n=k*N+(1 if dense else 2)*m
    Y=2*n if dense else 4*k*N+4*m
    Z=F(n,4) if dense else k*N+F(m,2)
    D=F(Y,k)
    check(D>=t**20 and t>1)
    check((t-1)*k<m<t*k)
    if dense:
        check(N**4>D and t**4<D)
        labels=[(k-1,N,t),(1,N,t-1)]
    else:
        check(t**4<D and N>=3)
        labels=[(k-2,N,t),(1,N-1,t),(1,N+1,t-1)]
    degree=[a+b*(1 if dense else 2) for r,a,b in labels if r]
    check(sum(r*a for r,a,b in labels)==k*N)
    check(sum(r*b for r,a,b in labels)==m)
    check(max(degree)-min(degree)<=1)
    L=loss(k*N,m,dense)
    K=L
    for repeat,a,b in labels:
        K=add(K,scale(loss(a,b,dense),-repeat))
        # The real maximum of each packet is within 2*t/D
        # up to a fixed factor. Use r <= b/a for both shapes.
        check(D*b<=8*t*a)
    check(K[0]>=0)
    loggap=bracket(K,(S,S))
    ratio=bracket(L,scale(log(2+Z/k),k))
    print('large' if dense else 'aligned', k,t,n,*ratio,*loggap)


if __name__=='__main__':
    print('branch k A n 10^8 L/(kT) lower upper 10^8 logK lower upper')
    for dense in [False,True]:
        for k in [2,3,10**3+1,2**30+1]:
            for t in [2,4,16,64,256]:
                test(k,t,dense)
