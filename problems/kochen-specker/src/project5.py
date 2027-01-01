"""The arithmetic parameters of the five-base projection at a private normal."""
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
from math import comb
import sys
# u_i is a pair of opposite compass directions. Each occurrence in an
# outside basis is either alone, paired to another such occurrence or
# paired with a new ray. Pure pairs are counted but not labelled.
def configs(s,double,j):
    axes=[r for r in range(s-int(double)) if r%2==j]
    def rec(wait,pairs):
        if not wait:
            cost=sum(-1 in p for p in pairs)
            for added in range(1 if not axes else 0,1+(12+int(double)-cost)//2):
                yield (len(pairs)+added,cost+2*added,len(axes),pairs,added)
            return
        x,*other=wait
        yield from rec(other,pairs)
        yield from rec(other,pairs+[(x,-1)])
        for y in other:
            if y%4!=x%4:
                yield from rec([i for i in other if i!=y],pairs+[(x,y)])
    yield from rec(axes,[])
def parts(n,top=100):
    if not n:yield ();return
    for j in range(1,min(top,n)+1):
        for tail in parts(n-j,j):
            yield (j,)+tail
def cost(s,merged,n0=30,all_padded=False):
    for E,F in product(*(list(configs(s,merged,j)) for j in [0,1])):
        r=18-int(merged)+E[1]+F[1]
        if r>n0:continue
        for count in range((n0-r)//2+1):
            for p in parts(count):
                m=r+len(p)+2*count
                if all_padded:
                    if n0-1<=m<=n0:yield E,F,p,m
                    continue
                if m>n0 or m<22:continue
                for X,Y in ((E,F),(F,E)):
                    # X is the group whose normal is marked and whose
                    # axes therefore cannot be marked. Y remains binary.
                    b=5+Y[0]+count
                    n=m-1-X[1]
                    if b<8 or n<20 or n==20 and b!=11:break
                    if X[2]==0:
                        if b<9 or n-1<22:break
                        if p and (b-p[0]<=7 or n-1-2*p[0]-1<19):break
                else:
                    yield E,F,p,m
def ways(s,p):
    from math import factorial
    top=1
    for i in range(len(p)):top*=15-s-i
    for r in Counter(p).values():top//=factorial(r)
    return top
if __name__=='__main__':
    counts=Counter(int(row.split()[0]) for row in Path("scratch/seams.txt").read_text().splitlines())
    for limit in map(int,sys.argv[1:]):
        ans=0;print('Up to',limit)
        for s in range(6):
            for m in range(1+int(s==5)):
                a=list(cost(s,m,limit));nc=Counter()
                for E,F,p,n in a:nc[(len(p),n)]+=ways(s,p)*counts[s]
                print('frame',s,'duplicate',m,len(a),'types',sum(nc.values()),'roots',dict(sorted(nc.items())))
                ans+=sum(nc.values())
        print('total',ans)
