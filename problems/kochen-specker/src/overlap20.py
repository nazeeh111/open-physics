"""Use squared cosines modulo a prime as necessary tests for overlapping copies."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from example20 import example
def firstfield():
    for p in range(1009,2000):
        if all(p%d for d in range(2,int(p**.5)+1)):
            for x in range(1,p):
                if not (x**4+2*x*x-1)%p:yield p,x
def table(p,t):
    R=example()['rays']
    M=[[sum(x*t**d for d,x in enumerate(v))%p for v in w] for w in R]
    D=[[sum(a*b for a,b in zip(u,v))%p for v in M] for u in M]
    assert all(v[i] for i,v in enumerate(D))
    return [[d*d*pow(D[i][i]*D[j][j],-1,p)%p for j,d in enumerate(V)] for i,V in enumerate(D)]
def candidates(p,t,d):
    a=table(p,t)
    M=range(20)
    edges=[sum(1<<(20*h+k) for h in M if h!=i for k in M if j!=k and a[i][h]==a[j][k]) for i in M for j in M]
    def search(taken,left,rejected):
        if len(taken)+left.bit_count()<d:return
        if not left:
            if not rejected:yield [divmod(i,20) for i in taken]
            return
        X=left|rejected;best=-1
        while X:
            k=(X&-X).bit_length()-1;X&=X-1
            deg=(edges[k]&left).bit_count()
            if deg>best:pivot=k;best=deg
        H=left&~edges[pivot]
        while H:
            v=H&-H;H^=v;u=v.bit_length()-1
            yield from search(taken+[u],left&edges[u],rejected&edges[u])
            left^=v;rejected|=v
            if left.bit_count()+len(taken)<d:break
    return list(search([],(1<<400)-1,0))
if __name__=='__main__':
    p,t=next(firstfield());print(p,t,file=sys.stderr)
    res=candidates(p,t,int(sys.argv[1]))
    print(Counter(map(len,res)),file=sys.stderr)
    for r in res:print(json.dumps(sorted(r),separators=(',',':')))
