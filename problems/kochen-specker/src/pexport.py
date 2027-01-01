from poleextra import *
from pathlib import Path
def special(order):
    i=2
    a,b,c=ratios(order)[i]
    z=P[order[2]];q=Q[order[2]]
    out=[diff(z,q),diff(a,b),diff(mul(a,q),mul(c,z)),diff(mul(b,q),mul(c,z)),
         diff(prod(a,b,q,q),sq(mul(c,z)))]
    for j in order[:2]:
        v=mul(P[j],z)
        out.append(diff(at(v,v),mul(q,Q[j])))
    return [normalize(t) for t in out]
def dump(order):
    A=[transitions(order,k,s) for k,s in CUTS]
    names={():0}
    names.update({f:i+1 for i,f in enumerate(sorted(set(q for B,U in A for a,b,q,v,w in B if q)|set(special(order))))})
    p=''.join(map(str,order))
    with Path(f'scratch/x{p}.txt').open('w') as out:
        print(len(names)-1,file=out)
        for q,i in names.items():
            if not i:continue
            deg,R=bern(q)
            print(i,*deg,len(R),file=out)
            for (x,y,z),c in R:print(x,y,z,c,file=out)
        print(*(names[q] for q in A[0][1]),file=out)
        print(*(names[q] for q in special(order)),file=out)
        for edges,_ in A:
            print(len(edges),file=out)
            for i,j,q,m,pays in edges:
                print(i,j,names[q],*[2*m.count(t) for t in range(4)],*[pays.count(t) for t in range(3)],file=out)
    mul.cache_clear()
    print(p,len(names),flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:dump(tuple(map(int,p)))
