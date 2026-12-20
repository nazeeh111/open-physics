"""Exact checks for two mixed states. All logarithms are evaluated on positive intervals."""
from boxes import I, S, exact, require

def near_one(t):
    # 2 atanh((t-1)/(t+1)), through degree 159.
    z=(t-1)/(t+1)
    require(z.abs().hi<=S//2,'log range')
    h=z*z
    r=I(0)
    for k in range(79,-1,-1):
        r=1/I(2*k+1)+h*r
    return (2*z*r).loose(exact(1))

ln2=near_one(I(2))

def logarithm(t):
    require(t.lo>0 and t.hi<=S*2,'log input')
    k=0
    while t.lo<S:
        t=t*2
        k+=1
    return near_one(t)-k*ln2

def entropy(p):
    z=I(0)
    for v in p:
        if v.lo==v.hi==0:
            continue
        z=z-v*logarithm(v)
    return z/ln2

def binary(x):return entropy([(1+x)/2,(1-x)/2])

def band(t,n=12):
    a=t.lo*10**n//S
    b=-((-t.hi*10**n)//S)
    return a,b

def trial(m,p):
    delta=I('1/12')
    t=(1-p)/2
    a=2*delta/(3*I(6).sqrt())
    b=4*delta/(3*I(3).sqrt())
    d=(2*m.sq()*(t/2).sq()+b.sq()).sqrt()
    alpha=[(1+s*I(2).sqrt()*m)/2 for s in [1,-1]]
    vals=[t/2+i*a+j*d for i in [-1,1] for j in [-1,1]]
    require(min(v.lo for v in vals)>I('.045').hi,'plane eigenvalue floor')
    vals.extend(p*z for z in alpha)
    require(sum(v.lo for v in vals)<=S<=sum(v.hi for v in vals),'trace')
    rank=sum(v.lo>0 for v in vals)
    require(all(v.lo>0 or v.lo==v.hi==0 for v in vals),'rank')
    delta0=10*delta/9
    u,v=m+delta0/t,m-delta0/(1-t)
    M=2*(binary(m)-t*binary(u)-(1-t)*binary(v))
    J=entropy(alpha)+entropy([t,t,p])-entropy(vals)
    require((J-M).lo>0,'gap')
    return rank,band(min(vals[:4],key=lambda w:w.lo)),band(M),band(J),band(J-M)

if __name__=='__main__':
    results=[
        (4,4896434756),(6,11255448396),(4,5519625960),(6,12194390413)]
    for m in ['593933/1450000','9/20']:
        for p in ['0','1/10']:
            rank,low,M,J,gap=trial(I(m),I(p))
            expected,n=results.pop(0)
            require(rank==expected and gap==(n,n+1),'reported interval')
            print(m,p,'rank',rank,'entropy gap times 10^12',gap)
