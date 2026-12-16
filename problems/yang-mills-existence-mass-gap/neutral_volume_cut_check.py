"""Exact cochain and time-averaged cuts on two space directions and an interval."""
from itertools import combinations,product
from random import Random


def case(H,stats):
    vertices=list(product(range(H),range(H),range(H+1)))
    M=H*H
    def shift(p,i):
        u=list(p)
        u[i]=(u[i]+1)%H if i<2 else u[i]+1
        return tuple(u)
    edges={(p,i):(p,shift(p,i)) for p in vertices for i in range(3) if i!=2 or p[2]<H}
    stars={p:[] for p in vertices}
    for e,(x,y) in edges.items():
        stars[x].append((e,y))
        stars[y].append((e,x))
    squares=[]
    for p in vertices:
        for i,j in combinations(range(3),2):
            if j==2 and p[2]==H:continue
            squares.append(((p,i),(shift(p,i),j),(shift(p,j),i),(p,j)))
    neighbors={e:set() for e in edges}
    for square in squares:
        for e in square:
            neighbors[e].update(square)
    R=Random(517+H)
    first=[p for p in vertices if p[2]==0]
    for trial in range(22):
        if trial==0:
            B={p for p in vertices if p[0]<H//2}
        elif trial==1:
            B={p for p in vertices if p[2]==0 and p[0]<H//2}
        else:
            B={p for p in vertices if R.randrange(9)<trial%8+1}
        boundary={e for e,(x,y) in edges.items() if (x in B)!=(y in B)}
        remaining=set(boundary)
        if trial>1:
            remaining.update(e for e in edges if R.randrange(19)==0)
        union=set()
        odd=False
        cost=0
        while remaining:
            root=remaining.pop()
            comp={root}
            todo=[root]
            while todo:
                e=todo.pop()
                adjacent=neighbors[e]&remaining
                comp.update(adjacent)
                remaining-=adjacent
                todo.extend(adjacent)
            if not any(p[2]==0 and i<2 for p,i in comp):continue
            cost+=len(comp)
            cut=comp&boundary
            assert all(sum(e in cut for e in sq)%2==0 for sq in squares)
            stats["closed"]+=1
            z={vertices[0]:0}
            queue=[vertices[0]]
            winding=False
            while queue:
                x=queue.pop()
                for e,y in stars[x]:
                    v=z[x]^(e in cut)
                    if y in z:
                        winding|=z[y]!=v
                    else:
                        z[y]=v
                        queue.append(y)
            if winding:
                assert len(cut)>=H*(H+1)
                odd=True
                stats["winding"]+=1
            else:
                a={p for p in first if z[p]}
                if len(a)>M//2:
                    a=set(first)-a
                assert len(a)<=3*len(comp)
                union^=a
                stats["primitive"]+=1
        if not odd:
            err=(set(first)&B)^union
            assert len(err) in (0,M)
        b=len(B&set(first))
        assert min(b,M-b)<=3*cost
        stats["balanced"]+=1
        if trial==0:
            # Opposite parallel edges on a cut plaquette can be isolated if
            # adjacency is incorrectly defined by shared vertices only.
            one=next(iter(boundary))
            assert any(one in sq and sum(e==one for e in sq)==1 for sq in squares)
            stats["vertex_failure"]+=1


def main():
    stats=dict(closed=0,winding=0,primitive=0,balanced=0,vertex_failure=0)
    for H in (4,6,8):case(H,stats)
    assert min(stats.values())>0
    print(stats)


if __name__=="__main__":
    main()
