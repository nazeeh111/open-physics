"""Primitive positions, repeated letters, retained prefixes and rotational invariance."""
from math import gcd
from itertools import combinations_with_replacement
from random import Random

def require(val,*context):
    if not val:
        raise ValueError(context)

def partitions(d,w=(0,)):
    if len(w)==d:
        if max(w)>0:
            yield w
        return
    for j in range(max(w)+2):
        yield from partitions(d,w+(j,))

def grouped(x,w):
    out=[0]*(max(w)+1)
    for a,j in zip(x,w):
        out[j]+=a
    return tuple(out)

def delays(w):
    d,k=len(w),1+max(w)
    p=[w.count(j) for j in range(k)]
    t=[0]*k
    delay=t.copy()
    for i in w:
        for j in range(k):
            t[j]+=p[j]
        t[i]-=d
        for j in range(k):
            delay[j]=max(delay[j],t[j])
    require(not any(t))
    return tuple(delay)

def vertex(d,r):
    return tuple(d*int(i<r)-r for i in range(d))

def words():
    tests=rotations=vertices=repeat=sharp=unsafe=0
    for d in range(2,9):
        vs=[vertex(d,r) for r in range(d)]
        for w in partitions(d):
            tests+=1
            repeat+=int(1+max(w)<d)
            a=delays(w)
            p=[w.count(j) for j in range(len(a))]
            pays=sum(d-gcd(pk,d) for pk in p)
            require(2*sum(a)>=pays,w)
            sharp+=int(2*sum(a)==pays)
            for r,v in enumerate(vs):
                q=grouped(v,w)
                require(all(g>=-a0 for g,a0 in zip(q,a)))
                neg=grouped([-min(0,t) for t in v],w)
                unsafe+=int(any(g>a0 for g,a0 in zip(neg,a)))
                ar=delays(w[r:]+w[:r])
                require(ar==tuple(x+y for x,y in zip(a,q)),w,r,a,q,ar)
                rotations+=1
                vertices+=len(q)
    print("canonical words",tests,"with repetitions",repeat,"rotations",rotations,
          "vertex-letter bounds",vertices,"sharp mean inequalities",sharp,
          "premature negative-part failures",unsafe,flush=True)

def twocolour():
    cnt=points=0
    for d in range(2,176):
        for p in range(1,d):
            if gcd(p,d)>1: continue
            for ceil in (0,1):
                lengths=[(s*p+ceil*(d-1))//d for s in range(d+1)]
                w=tuple(1-(j-i) for i,j in zip(lengths,lengths[1:]))
                a=delays(w)
                require(a==((0,d-1) if ceil else (d-1,0)),d,p,w)
                cnt+=1
                points+=len(lengths)
    print("two-letter schedules",cnt,"prescribed prefixes",points,flush=True)

def counts():
    rng=Random(193223)
    states=moves=wraps=orderone=0
    for d in range(2,10):
        for N in range(1,8):
            for small in combinations_with_replacement(range(N+1),d-1):
                initial=(*reversed(small),0)
                rank=sorted(range(d),key=lambda i:(initial[i],i))
                current=list(initial)
                w=tuple([0,1]+[rng.randrange(2) for _ in range(d-2)])
                a=delays(w)
                states+=1
                for pos,idx in enumerate(rank):
                    current[idx]+=1
                    moves+=1
                    m=sum(current)
                    q=tuple(d*x-m for x in current)
                    require(sum(q)==0 and q[0]-q[-1]<=d*N and
                            all(x>=y for x,y in zip(q,q[1:])),d,N,initial,rank,current)
                    # Barycentric coordinates over the prefix simplex.
                    weight=[(q[i]-q[i+1])//d for i in range(d-1)]
                    require(sum(weight)<=N)
                    require(all(q[i]==d*sum(weight[i:])-sum(u*j for j,u in
                                enumerate(weight,1)) for i in range(d)))
                    if N==1:
                        require(q==vertex(d,m%d))
                        orderone+=1
                    require(all(g>=-N*aa for g,aa in zip(grouped(q,w),a)))
                require(tuple(x-1 for x in current)==initial)
                bins=[rng.randrange(7*d+1) for _ in range(9)]
                steps=sum(bins)
                short=sum(h%d for h in bins)
                require(short%d==steps%d)
                full=tuple(initial[i]+steps//d+int(i in rank[:steps%d])
                           for i in range(d))
                kept=list(initial)
                turns=0
                for h in bins:
                    for _ in range(h%d):
                        kept[rank[turns%d]]+=1
                        turns+=1
                    for i in range(d):
                        kept[i]+=h//d
                require(tuple(kept)==full)
                wraps+=sum(h//d for h in bins)
    print("initial count states",states,"additions",moves,
          "omitted cycles",wraps,"order-one prefixes",orderone,flush=True)

def cycles():
    # Row sums and column counts at marks and terminal boxes. Each
    # packet is physical, so no fractional vector replaces an occurrence.
    rng=Random(9037)
    pairs=tests=0
    for d in range(2,17):
        w=tuple([0,1]+[rng.randrange(2) for _ in range(d-2)])
        for _ in range(30):
            charges=[0]*d
            actual=[0]*d
            costs=[0]*d
            halfsum=[0]*d
            for a in range(d-1):
                load=[rng.randint(-1,1) for i in range(21)]
                load+=[-1 if sum(load)>0 else 1]*abs(sum(load))
                rng.shuffle(load)
                for t in load:
                    # Each t is half the signed total of one pair.
                    packet=list(range(d))
                    if t==1: packet[-1]=a
                    elif t==-1: packet[a]=d-1
                    g=rng.randrange(-10**4,10**4)
                    for i in packet:
                        actual[i]+=1
                        costs[i]+=g
                    for i in range(d):
                        charges[i]+=1
                        costs[i]-=g
                    halfsum[a]+=t*g
                    halfsum[-1]-=t*g
                    pairs+=1
            require(actual==charges and costs==halfsum and sum(costs)==0)
            require(sum(grouped(costs,w))==0)
            tests+=1
    print("physical colour packet assignments",pairs,"global checks",tests)

if __name__=="__main__":
    words()
    twocolour()
    counts()
    cycles()
