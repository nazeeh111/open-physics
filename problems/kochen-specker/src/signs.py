"""Find parity split trees for determinant sign constraints on a sparse graph."""
from itertools import combinations,combinations_with_replacement
from collections import Counter
from graphs import *
from time import monotonic
import json,sys
def make(A,extra=False):
    n=len(A)
    # bit 0 negates a sign, each other bit names an arbitrary sign.
    def dotmask(x,y):
        if x==y:return 0
        return 1<<(1+max(x,y)*(max(x,y)-1)//2+min(x,y))
    def D(x,y,z):
        i,j,k=sorted((x,y,z))
        return (1<<(1+n*(n-1)//2 + k*(k-1)*(k-2)//6+j*(j-1)//2+i)) ^ (x>y)^(x>z)^(y>z)
    rays=range(n)
    paths=[[False]*n for _ in rays];facts=[]
    for q,r in pairs(A):
        for x in bits(A[q]^(1<<r)):
            for y in bits(A[r]^(1<<q)):
                if x!=y:
                    paths[x][y]=paths[y][x]=True
                    facts.append(dotmask(x,y)^D(x,q,r)^D(q,r,y))
    pair=[[(dotmask(x,y),0 if (A[x]>>y)&1 else 2 if paths[x][y] or x==y else 1) for y in rays] for x in rays]
    fans=[(i,j,k,D(j,k,i)) for i in rays for j,k in combinations(bits(A[i]),2)]
    triples=set()
    def relation(terms):
        # signs of products that could be nonzero, with at least one known nonzero
        if max(m for t,m in terms)<2:return
        active=[x for x,b in terms if b]
        if len(active)==3:
            a,b,c=active;triples.add(tuple(sorted([a^b,a^c,b^c])))
        elif len(active)==2:facts.append(active[0]^active[1]^1)
        else:facts.append(1)
    for (i,j,k,l),(p,q,r,s) in combinations(fans,2):
        a,a0=pair[i][p];b,b0=pair[j][q];c,c0=pair[k][r];d,d0=pair[j][r];e,e0=pair[k][q]
        relation(((a^l^s,a0),(b^c^1,min(b0,c0)),(d^e,min(d0,e0))))
    for p in rays:
        for a,b,c,d in combinations(bits(A[p]),4):
            x=D(a,b,p)^D(c,d,p)
            y=D(a,c,p)^D(b,d,p)^1
            z=D(a,d,p)^D(b,c,p)
            triples.add(tuple(sorted([x^y,x^z,y^z])))
    for tri in triangles(A):
        for i,j in pairs(A):
            relation([(pair[i][v][0]^pair[j][v][0],min(pair[i][v][1],pair[j][v][1])) for v in tri])
    if extra:
        from extended import cramer
        cramer(A,D,pair,relation,facts,triples)
    return facts,triples

class OutOfBudget(Exception):pass
def prove(A,limit,extra=False):
    facts,constraints=make(A,extra)
    counter=0
    def rec(basis,rows,clauses):
        nonlocal counter
        counter+=1
        if counter>limit:raise OutOfBudget
        # A row encodes XOR=0. A clause requires a nonzero pairwise difference.
        def reduce(x):
            y=0
            while x>1:
                i=x.bit_length()
                if i in basis:x^=basis[i]
                else:
                    v=1<<(i-1);y|=v;x^=v
            return x|y
        while rows:
            for m in rows:
                while m>1:
                    i=m.bit_length()
                    if i in basis:m^=basis[i]
                    else:basis[i]=m;break
                if m==1:return []
            rows=[]
            new=set()
            for x,y,z in clauses:
                a=reduce(x);b=reduce(y)
                if a==1 or b==1 or a^b==1:continue
                if not a or not b or a==b:
                    if not (a|b):return []
                    rows.append((a|b)^1)
                else:new.add(tuple(sorted((a,b,a^b))))
            clauses=new
        if not clauses:return None
        freq=Counter()
        for f in clauses:
            for t in f:freq[t&~1]+=1
        var=max(freq,key=lambda x:(freq[x],-x.bit_count(),-x))
        l=rec(basis.copy(),[var],clauses)
        if l is None:return None
        r=rec(basis.copy(),[var^1],clauses)
        if r is None:return None
        return [format(var,'x'),l,r]
    try:return rec({},facts,constraints),counter
    except OutOfBudget:return 'budget',counter
def main():
    lines=Path('ref/library/recovered.tsv').read_text().splitlines()
    done={i for i,x in map(json.loads,Path('cert/library/product.jsonl').read_text().splitlines()) if x}
    seen=Counter();start=monotonic()
    first,last,lim=map(int,sys.argv[1:4])
    for i,line in enumerate(lines,1):
        if i<first or i>last or i in done:continue
        name,k,s=line.split('\t')
        pf,c=prove(g6(s),lim)
        tag='ok' if type(pf)==list else str(pf)
        seen[tag]+=1
        print(json.dumps([i,pf],separators=(',',':')),flush=True)
        if sum(seen.values())%25==0 or c>20:print(i,c,tag,round(monotonic()-start,2),seen,file=sys.stderr,flush=True)
    print(seen,file=sys.stderr)
if __name__=='__main__':main()
