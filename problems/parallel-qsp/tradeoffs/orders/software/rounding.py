"""Exact tests for unbiased moment, cycle and degree restoration moves."""
from words import require, grouped, delays
from fractions import Fraction as F
from random import Random
from itertools import product
from functools import cache
from math import comb

rng=Random(195347)
D=6

def moments(z):
    x,y=z
    return (1,x,y,x*x,x*y,y*y)

def chart(d):
    points=[]
    rows=[]
    for _ in range(2):
        for i in range(d):
            for t in range(4):
                # The second copy includes coincident points in each square.
                points.append(moments((t,i)))
                v=[0]*d
                v[i]=v[(i+1)%d]=3
                rows.append(v)
    return points,rows

def data(rows,points):
    return [[sum(r[k]*p[j] for (r,p) in zip(rows,points)) for j in range(6)]
            for k in range(len(rows[0]))]

def nullmove(rows,d,i):
    # Row and column preserving increments. The x stencil annihilates
    # all six bivariate moments in this first chart at fixed y.
    v=[(4*i+l,i,c) for l,c in enumerate((1,-3,3,-1))]
    return v+[(j,(i+1)%d,-z) for j,_,z in v]

def cycle(rows):
    vertices={}
    for i,r in enumerate(rows):
        for j,x in enumerate(r):
            if 0<x<D:
                vertices.setdefault(i,[]).append(-1-j)
                vertices.setdefault(-1-j,[]).append(i)
    if not vertices: return []
    require(all(len(nb)>1 for nb in vertices.values()))
    v=rng.choice(list(vertices))
    seen={}
    path=[]
    while v not in seen:
        seen[v]=len(path)
        options=[x for x in vertices[v] if not path or x!=path[-1]]
        path.append(v)
        v=rng.choice(options)
    path=path[seen[v]:]
    require(len(path)%2==0 and len(path)>2)
    direction=[]
    for idx,(a,b) in enumerate(zip(path,path[1:]+path[:1])):
        direction.append((max(a,b),-1-min(a,b),(-1)**idx))
    return direction

def move(rows,v):
    n=len(rows)
    a=min((D-rows[i][j])//g if g>0 else rows[i][j]//(-g)
          for i,j,g in v)
    b=min(rows[i][j]//g if g>0 else (D-rows[i][j])//(-g)
          for i,j,g in v)
    require(a>=1 and b>=1)
    # Verify both endpoints even where the realized choice uses just one.
    flip=(rng.randrange(a+b)<b)
    for i,j,g in v:
        x=rows[i][j]
        require(0<x<D)
        xp,xm=x+a*g,x-b*g
        require(0<=xp<=D and 0<=xm<=D)
        require(b*xp+a*xm==(a+b)*x)
        rows[i][j]=xp if flip else xm
    require(all(sum(r)==D for r in rows))
    require(all(sum(r[i] for r in rows)*len(rows[0])==D*n for i in range(len(rows[0]))))

def roundtest():
    charts=cycles=stencils=long=0
    for d in range(2,11):
        for _ in range(16):
            pt,r=chart(d)
            full=[]
            original=[]
            for chart_id in range(2):
                pt,rows=chart(d)
                mm=data(rows,pt)
                for i in range(d):
                    move(rows,nullmove(rows,d,i))
                    require(data(rows,pt)==mm)
                    stencils+=1
                require(sum(any(0<x<D for x in row) for row in rows)==6*d)
                full.extend(rows)
                original.append(mm)
                charts+=1
            while v:=cycle(full):
                move(full,v)
                cycles+=1
                long+=int(len(v)>4)
            require(all(sum(x==D for x in row)==1 for row in full))
            mult=(1,3,d-1,9,3*(d-1),(d-1)**2)
            for i in range(2):
                mm=data(full[i*8*d:(i+1)*8*d],pt)
                for old,new in zip(original[i],mm):
                    require(all(abs(a-b)<=D*6*d*M for a,b,M in zip(old,new,mult)))
    print("charts",charts,"moment stencil moves",stencils,"cycle moves",cycles,
          "cycles length above four",long,flush=True)

if __name__=="__main__":
    roundtest()
