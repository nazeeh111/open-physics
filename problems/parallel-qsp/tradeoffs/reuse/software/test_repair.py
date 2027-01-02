"""Exhaust all subset sizes using their two linear extremes and exact arithmetic."""
from fractions import Fraction as Q
from random import Random
from packets import allocate, example, validate


def need(cond,label):
    if not cond:
        raise ArithmeticError(label)


def trial(roots,d):
    name,out=allocate(roots,d,"repair")
    need(name=="repair","dispatch")
    n=len(roots)
    need(sorted(i for js in out for i in js)==list(range(n)),"partition")
    need(all(len(js)==n//d for js in out),"size")
    def wh(z):
        a,b=map(Q,z)
        r=a*a+b*b
        if r<=4: return Q(),Q(1)
        return -a/(r+abs(a)),1/r
    w,h=zip(*(wh(z) for z in roots))
    for js in out:
        need(4*sum(h[i] for i in js)<=5,"load")
        need(sum(h[i]==1 for i in js)<=1,"markers")
    sums=sorted(sum(w[i] for i in js) for js in out)
    need(max(sums)-min(sums)<=Q(2,3),"post-repair spread")
    W=sum(w)
    E=sum((v-W/n)**2 for v in w)
    budget=16*sum(h)/15
    lo=hi=Q()
    for p in range(1, d//2+1):
        lo+=sums[p-1]
        hi+=sums[-p]
        sharp2=4*(1-Q(p,d))**2*p/(1-Q(p,n))
        for T in (lo,hi):
            need(max(0,2*abs(T-p*W/d)-budget)**2<=sharp2*E,"all p")


if __name__=="__main__":
    rng=Random(170229)
    checked=0
    sizes=0
    for d in (96,169,256,320):
        for q in (2,4,8,16):
            # Zero slopes force ties. Packing a marker at the same column
            # in consecutive rows starts with a collision, requiring a swap.
            xs=[(0,10**5)]*(d*q)
            xs[0],xs[d]=(1,0),(0,0)
            if q>=4:
                xs[2*d],xs[3*d]=(0,-1),(2,0)
            for k in range(5):
                if k:
                    rng.shuffle(xs)
                    for j in rng.sample(range(d*q),d*q//4):
                        if xs[j][0]!=0 or abs(xs[j][1])<3:
                            continue
                        xs[j]=(rng.choice([-60,-30,-7,0,7,30,60]),rng.choice([100,1000]))
                trial(xs,d)
                checked+=1
                sizes+=d//2
    print(checked,"rational inputs including forced repairs and coincident points.")
    print(sizes,"selection sizes using exact signed extrema, all packet loads checked.")
    # Verify the sufficient condition at equality and on either side.
    edge=[("4","0")]*16
    need(allocate(edge,16)[0]=="repair","load threshold")
    bad=[
        ([("3","0")]*16,16,"repair"),
        ([("1","0")]*16,16,"auto"),
        ([(0.3,0)]*8,4,"ld"),
        ([(0,0)]*7,4,"repair"),
        (example(d=5,q=3,B=4),5,"sites"),
        (example(d=5,q=3,B=5,C=2),5,"sites"),
    ]
    for config in bad:
        try:
            allocate(*config)
        except ValueError:
            continue
        raise ArithmeticError(("invalid input accepted",config))
    for d in range(5,13):
        xs=example(d=d,q=4)
        xs=[(x,y if i%2 else -y) for i,(x,y) in enumerate(xs)]
        rng.shuffle(xs)
        mode,result=allocate(xs,d)
        need(mode=="sites","conjugates")
        validate(result,d,len(xs))
    print("Load boundary, six input rejections and eight conjugated families passed.")
