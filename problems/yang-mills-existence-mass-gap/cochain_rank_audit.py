"""Cycle spaces and finite Fourier transfer checks over F₂."""
from itertools import product, combinations
from math import prod


def rank(vectors):
    basis={}
    for v in vectors:
        while v:
            k=v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v^=basis[k]
    return len(basis)


def graph(lengths):
    d=len(lengths)
    points=list(product(*[range(x) for x in lengths]))
    ids={u:i for i,u in enumerate(points)}
    def adv(u,i):
        w=list(u)
        w[i]=(w[i]+1)%lengths[i]
        return tuple(w)
    def e(u,i):
        return 1<<(d*ids[u]+i)
    edges=[(1<<ids[u])^(1<<ids[adv(u,i)]) for u in points for i in range(d)]
    faces=[e(u,i)^e(u,j)^e(adv(u,j),i)^e(adv(u,i),j)
           for u in points for i,j in combinations(range(d),2)]
    lines=[]
    for i in range(d):
        for u in points:
            if u[i]==0:
                lines.append((i,sum(e(v,i) for v in points
                                if v[:i]+v[i+1:]==u[:i]+u[i+1:])))
    return points,edges,faces,lines


def control():
    n=f=0
    for d in range(1,5):
        for sizes in product((2,3,4),repeat=d):
            V=prod(sizes)
            points,edges,faces,lines=graph(sizes)
            c=d*V-rank(edges)
            assert c==(d-1)*V+1
            assert rank(faces)==(d-1)*(V-1)
            assert rank(faces+[s for _,s in lines])==c
            assert len(lines)==sum(V//l for l in sizes)
            own=[next(s for j,s in lines if i==j) for i in range(d)]
            assert rank(faces+own)==c
            n+=1
            if len(lines)<=12:
                # Evaluate the winding characters on all allowed collections
                # of lines at x=1/2, clearing the common denominator 2^(dV).
                for signs in product((-1,1),repeat=d):
                    t=0
                    for flags in product((0,1),repeat=len(lines)):
                        w=0
                        sign=1
                        for bit,(i,mask) in zip(flags,lines):
                            if bit:
                                w^=mask
                                sign*=signs[i]
                        t+=sign*2**(d*V-w.bit_count())
                    assert t==prod((2**l+sign)**(V//l)
                                   for l,sign in zip(sizes,signs))
                    assert t>0
                    f+=1
    return n,f


if __name__=="__main__":
    print("Cycle ranks and nonzero character sums",control())
