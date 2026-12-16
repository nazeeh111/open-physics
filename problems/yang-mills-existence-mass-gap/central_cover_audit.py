"""Boundary cochain ranks and dyadic walk budgets independently of the sweep."""
from itertools import combinations,product
from math import comb


def boundary_cube(d,n):
    cells=[]
    for k in range(d):
        choices=[]
        for axes in combinations(range(d),k):
            for x in product(*(range(n+int(i not in axes)) for i in range(d))):
                if any(i not in axes and x[i] in (0,n) for i in range(d)):
                    choices.append((axes,x))
        cells.append(choices)
    return cells


def coboundary(cells,q):
    small={c:i for i,c in enumerate(cells[q])}
    for axes,x in cells[q+1]:
        row={}
        for j,a in enumerate(axes):
            rem=axes[:j]+axes[j+1:]
            y=x[:a]+(x[a]+1,)+x[a+1:]
            row[small[rem,y]]=(-1)**j
            row[small[rem,x]]=-(-1)**j
        yield row


def rank(rows,p):
    basis={}
    for row in rows:
        v={i:x%p for i,x in row.items() if x%p}
        while v:
            k=min(v)
            if k not in basis:
                inv=pow(v[k],-1,p)
                basis[k]={j:c*inv%p for j,c in v.items()}
                break
            t=v[k]
            for j,c in basis[k].items():
                v[j]=(v.get(j,0)-t*c)%p
                if not v[j]:
                    del v[j]
    return len(basis)


def sphere(d,n):
    c=boundary_cube(d,n)
    maps=[list(coboundary(c,q)) for q in range(d-1)]
    for a,b in zip(maps,maps[1:]):
        for row in b:
            total={}
            for i,co in row.items():
                for j,w in a[i].items():
                    total[j]=total.get(j,0)+co*w
            assert not any(total.values())
    for p in [2,3,5,7]:
        ranks=[rank(mat,p) for mat in maps]
        h2=len(c[2])-ranks[1]-(ranks[2] if d>3 else 0)
        assert h2==int(d==3)
    print("dimension",d,"side",n,"cell counts",list(map(len,c)),"H² dimension",h2)


def walk_panels():
    checks=0
    for budget,m in product([2,7,17,63,513],[1,2,4,16]):
        slots=4*m
        increments=2**slots*comb(slots*(1+budget),slots)
        assert increments <= (6*(1+budget))**slots
        checks+=1
    for K in range(1,514):
        allowance=sum(4*(2**j)*K for j in range(K.bit_length()))
        assert allowance<8*K*K
    print(checks,"placement bounds and 513 dyadic sums pass")


for d,n in product((3,4),(1,2,3)):
    sphere(d,n)
walk_panels()
