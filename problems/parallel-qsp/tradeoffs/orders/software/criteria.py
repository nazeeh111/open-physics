"""Exhaustively test the finite delay criterion against enumerated schedules."""
from itertools import product
from math import gcd
from words import require,delays
from schedule import options,optimal

def orders(counts,prefix=()):
    for j,x in enumerate(counts):
        if x:
            used=list(counts)
            used[j]-=1
            yield from orders(tuple(used),prefix+(j,))
    if not any(counts):
        yield prefix

def cases():
    for d in range(2,9):
        # One representative per sorted multiplicity vector on up to three letters.
        for k in range(2,4):
            for p in product(range(1,d),repeat=k):
                if sum(p)==d and sorted(p)==list(p):
                    yield p
    yield (1,1,2,2)
    yield (1,1,1,3)

def test():
    examined=positive=prefixes=schedules=0
    for p in cases():
        d=sum(p)
        seen={}
        for word in orders(p):
            schedules+=1
            a=delays(word)
            for r in range(d):
                u=tuple(word[:r].count(j) for j in range(len(p)))
                seen.setdefault((r,u),set()).add(a)
        for (r,u),answers in seen.items():
            prefixes+=1
            result=optimal(p,u)
            require(result["scaled_sum"]==min(map(sum,answers)),p,r,u,result)
            grid=[range(0,j*(d-j)+1,gcd(j,d)) for j in p]
            for t in product(*grid):
                w=options(p,t,r,u)
                examined+=1
                possible=any(all(v<=h for v,h in zip(a,t)) for a in answers)
                require(possible==(w is not None),p,t,r,u)
                if possible:
                    require(all(w[:r].count(j)==u[j] for j in range(len(p))))
                    require(all(x<=h for x,h in zip(delays(w),t)))
                    positive+=1
    print("unconstrained-period orders",schedules,"prescribed prefixes",prefixes,
          "bound vectors",examined,"feasible",positive)

if __name__=="__main__":
    test()
