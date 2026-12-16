"""Exact twisted Hodge moments for small free boxes and shortest cycle walks."""
from collections import defaultdict
from itertools import product


def gram(columns):
    m = defaultdict(lambda:defaultdict(int))
    for z in columns:
        for i,a in z.items():
            for j,b in z.items():
                m[i][j] += a*b
    return {i:{j:val for j,val in row.items() if val} for i,row in m.items()}


def moments(m, order):
    x = {i:{i:1} for i in m}
    out = []
    for _ in range(order):
        z = {}
        for i, row in x.items():
            a = defaultdict(int)
            for k, u in row.items():
                for j,v in m[k].items():
                    a[j] += u*v
            z[i] = {j:v for j,v in a.items() if v}
        out.append(sum(row.get(i,0) for i,row in z.items()))
        x=z
    return out


def grid(sides, phase):
    origin = list(product(*(range(n) for n in sides)))
    steps = {}
    for x in origin:
        for j, n in enumerate(sides):
            wrap = x[j]+1==n
            if wrap and j != len(sides)-1:
                continue
            y=x[:j]+((x[j]+1)%n,)+x[j+1:]
            steps[x,j]=(y,phase if wrap else 1)
    return origin, steps


def curl(sides, phase):
    origin, steps = grid(sides, phase)
    for x in origin:
        for i in range(len(sides)):
            for j in range(i+1,len(sides)):
                if (x,i) in steps and (x,j) in steps:
                    y,a=steps[x,i]
                    z,b=steps[x,j]
                    face = defaultdict(int)
                    face[x,i]+=1
                    face[y,j]+=a
                    face[z,i]-=b
                    face[x,j]-=1
                    yield face


def scalar(sides, phase, edge=-1):
    lengths = [n-(j==edge) for j,n in enumerate(sides)]
    origin, steps = grid(lengths,phase)
    for (x,j),(y,a) in steps.items():
        col = defaultdict(int)
        col[x]-=1
        col[y]+=a
        yield col
    if edge>=0:
        for x in origin:
            if x[edge]==0:
                yield {x:1}
            if x[edge]==lengths[edge]-1:
                yield {x:1}


def verify():
    count = 0
    for r,sides,phase in product((1,2,3,4),((2,2),(2,3),(3,4),(2,2,2)),(1,-1)):
        nn=sides+(r,)
        actual=moments(gram(curl(nn,phase)),4)
        expected=[0]*4
        for direction in range(len(sides)):
            terms=moments(gram(scalar(nn,phase,direction)),4)
            expected=[a+b for a,b in zip(expected,terms)]
        assert actual==expected
        count += len(actual)
    print("free-box twisted Hodge trace moments", count)
    for r in range(1,13):
        periodic=moments(gram(scalar((r,),1)),r)
        twisted=moments(gram(scalar((r,),-1)),r)
        assert periodic[:-1]==twisted[:-1]
        assert periodic[-1]-twisted[-1]==(-1)**r*4*r
    print("shortest winding trace controls including loops and digons",12)


if __name__=="__main__":
    verify()
