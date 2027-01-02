"""Exact rational checks for the fixed-width boundaries and packet sizes."""
from fractions import Fraction as F
from math import factorial
from random import Random

def require(test):
    if not test:
        raise ArithmeticError("exact check failed")

def exp_bounds(x, n=24):
    lo=sum(x**j/factorial(j) for j in range(n+1))
    hi=lo+x**(n+1)/factorial(n+1)/(1-x/(n+2))
    return lo, hi

def constants():
    # Positive root of (1-s)*exp(2s)=1.
    a,b=F(796812,10**6),F(796813,10**6)
    require((1-a)*exp_bounds(2*a)[0]>1>(1-b)*exp_bounds(2*b)[1])
    # Coarse lower derivative barriers for k=2 and 3.
    for k in (2,3):
        t=F(79*k,100)
        require(exp_bounds(t)[0] > 1+t+2*(2*k-3))
    # Subsequent lower bounds grow strictly.
    require(exp_bounds(F(237,100))[0]*F(79,100)>F(479,100))
    # Saturated endpoint-cell weight threshold.
    require(exp_bounds(F(1,4))[1]<F(4,3))
    # First failure witness and limiting norm at a fixed x.
    require(exp_bounds(F(8,5))[1]<5)
    t,x=F(799,1000),F(1,1024)
    v_hi=1-1/exp_bounds(2*t)[1]
    require(v_hi<t and (1-v_hi*x)*exp_bounds(t*x)[0]>1)
    # Second failure family.  lambda = log(8)/2.
    a,b=F(31,30),F(21,20)
    require(exp_bounds(2*a)[1]<8<exp_bounds(2*b)[0])
    N=3998
    require(2*b/(1-2*b/N)<3)
    require((a-1)**2/(2*b)==F(1,1890)>2*b/N)
    print("Exact interval signs, both families and threshold anchors passed")

def layout():
    rng=Random(421047)
    tested=uneven=0
    for k in range(2,15):
        for q in (2,3,5,9,71):
            for w in range(k):
                n=k*q+w
                N=n-1
                m=q-1+(w!=0)
                require(0<m and k*m<=N)
                for mode in range(5):
                    # Quantized nonmarker endpoint losses and curvatures.
                    # Including ties, a single large entry and extremal 0/4.
                    p=[rng.randrange(10) for i in range(N)]
                    d=[rng.randrange(5) for i in range(N)]
                    if mode==1: p[1:]=[0]*(N-1)
                    if mode==2: p=[17]*N
                    if mode==3: d=[4 if i % k ==0 else 0 for i in range(N)]
                    if mode==4: d=[0]*N;d[-1]=4
                    rank=sorted(range(N),key=p.__getitem__,reverse=True)
                    total=sum(p)
                    top=sum(p[i] for i in rank[:m])
                    excess=N*top-m*total
                    require(excess>=0)
                    require((N-1)*excess>=(N-m)*(N*max(p)-total))
                    require((N-1)*excess>=m*(total-N*min(p)))
                    tested+=1
                    if not w: continue
                    remaining=rank[:k*q]
                    order=sorted(remaining,key=d.__getitem__,reverse=True)
                    groups=[order[i::k] for i in range(k)]
                    ps=[sum(p[i] for i in row) for row in groups]
                    ds=[sum(d[i] for i in row) for row in groups]
                    best=ps.index(max(ps))
                    require(all(len(row)==q for row in groups))
                    require(q*total<=N*ps[best] and ps[best]<=top)
                    require(max(ds)-min(ds)<=4)
                    require(sum(d)<=k*ds[best]+4*(k-1)+4*(w-1))
                    uneven+=1
    print("Top-sum deviation tests",tested,"uneven omission and curvature tests",uneven)

if __name__=="__main__":
    constants()
    layout()
