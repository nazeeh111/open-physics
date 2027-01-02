"""Integer challenges to the concentration and spread estimates."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as choose
from math import prod, factorial


def require(x):
    if not x:
        raise ArithmeticError("inequality failed")


def union_gap():
    count=0
    for n in range(2,10):
        for row in choose(range(7),n):
            V=sum(row)
            v=max(row)
            gap=V*6**(n-1)-6**n+prod(6-x for x in row)
            pairs=(V*V-sum(x*x for x in row))//2
            require((6+V)*gap>=6**(n-1)*pairs)
            require(2*pairs>=V*(V-v))
            count+=1
    print("multiplicative union defect",count)


def spread():
    count=0
    for N in range(3,13):
        for row in choose(range(6),N):
            for target in set([sum(row),max(0,sum(row)-1),sum(row)//2]):
                P=sum(max(0,N*x-target) for x in row)
                for m in range(1,N//2+1):
                    eps=N*sum(row[-m:])-m*target
                    require(P*min(m,N-m)<=N*eps)
                    require(2*sum(max(0,target-N*x) for x in row[-m:])
                            <=sum(max(0,N*x-target) for x in row[-m:]))
                    count+=1
    print("positive-mass bound and direct comparison",count)


def curve():
    count=0
    for k in range(2,16):
        for q in (3,7,20):
            for j in range(k):
                m=q if j>0 else q-1
                N=k*q+j-1
                omit=N-k*m
                for delta in (1,5,8):
                    values=[((13*i+3*k)%11,((i*i+17*i+31*k+delta)%9)) for i in range(N)]
                    rest=sorted(sorted(values,reverse=True)[:k*m],key=lambda z:-z[1])
                    groups=[rest[i::k] for i in range(k)]
                    x=max(groups,key=lambda group:sum(t for t,_ in group))
                    total=sum(t for t,_ in values)
                    require(N*sum(t for t,_ in x)>=m*total)
                    require(k*sum(d for _,d in x)+8*(k-1+omit)>=sum(d for _,d in values))
                    count+=1
    print("curvature schedule count and range",count)


def exp_bracket(x):
    degree=30
    a=sum(x**i/factorial(i) for i in range(degree+1))
    return a,a+x**(degree+1)/factorial(degree+1)/(1-x/(degree+2))


def more():
    f=Q(79,50)
    require(exp_bracket(f)[0]>1+f+2)
    f=Q(27,10)
    require(exp_bracket(f)[0]>1+f+8)
    require(exp_bracket(f)[0]*Q(9,10)>5)
    z=Q(879,1000)
    T=Q(301,100)
    slope=T-1/(1-z)+4/(2*z-1)
    require(0<slope<Q(3,100))
    require((1-z)*(2*z-1)**2*exp_bracket(T*z+Q(3,100)*(1-z))[1]<1)
    print("derivative constants and k=3 tangent passed")


if __name__=="__main__":
    union_gap()
    spread()
    curve()
    more()
