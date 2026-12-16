"""Exact Dirichlet slab controls with repeated links and noncommuting transports."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

rng = Random(20261215)
zero = (0,0,0)
axes = range(4)


def rotset():
    for i,j,k in permutations(range(3)):
        parity = -1 if (i>j)+(i>k)+(j>k) in (1,3) else 1
        for a,b in product((1,-1),repeat=2):
            yield (a*(i+1),b*(j+1),a*b*parity*(k+1))


rotations = list(rotset())


def rot(p,x):
    return tuple(x[i-1] if i>0 else -x[-i-1] for i in p)


def back(p,x):
    out=[0]*3
    for i,q in enumerate(p):
        out[abs(q)-1] = x[i] if q>0 else -x[i]
    return tuple(out)


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sq(x):
    return sum(a*a for a in x)


def slab(h,r,n):
    shape=(h,h,r,n+1)
    sites=list(product(*(range(m) for m in shape)))
    interior=[x for x in sites if 0<x[-1]<n]
    temporal=[x for x in sites if x[-1]<n]
    def step(x,i,sign=1):
        return x[:i]+((x[i]+sign)%shape[i],)+x[i+1:]
    def active(x,i):
        return x[-1]<n if i==3 else 0<x[-1]<n
    D={(x,i):rng.choice(rotations) for x,i in product(sites,axes) if i<3 or x[-1]<n}
    X={(x,i):tuple(rng.randint(-3,3) for _ in range(3)) if active(x,i) else zero
       for x,i in product(sites,axes)}
    count=sum(active(x,i) for x,i in X)
    assert count==h*h*r*(4*n-3)
    assert all(back(p,rot(p,X[e]))==X[e] for e,p in D.items())
    pins=set(interior[::5])
    trial=0
    for i in axes:
        strip=temporal if i==3 else interior
        for x in strip:
            for j in axes:
                if j==3 and x[-1]==strip[-1][-1]:
                    trial+=sq(X[x,i])
                else:
                    trial+=sq(sub(X[x,i],rot(D[x,j],X[step(x,j),i])))
            if x[-1]==strip[0][-1]:
                trial+=sq(X[x,i])
    boundary=sum(sq(X[x,3]) for x in temporal if x[-1] in (0,n-1))
    values=[]
    wrong=[]
    clipped=[]
    for sign in product((1,-1),repeat=4):
        A={(x,i):tuple(sign[i]*y for y in a) for (x,i),a in X.items()}
        faces=0
        for i in range(3):
            for j in range(i+1,4):
                for x in temporal if j==3 else sites:
                    a=plus(A[x,i],rot(D[x,i],A[step(x,i),j]))
                    b=plus(A[x,j],rot(D[x,j],A[step(x,j),i]))
                    faces+=sq(sub(a,b))
        cost=bad=removed=0
        for x in interior:
            div=div_bad=zero
            for i in axes:
                y=step(x,i,-1)
                div=plus(div,sub(A[x,i],back(D[y,i],A[y,i])))
                div_bad=plus(div_bad,sub(A[x,i],rot(D[y,i],A[y,i])))
            cost+=sq(div)
            bad+=sq(div_bad)
            if x in pins:
                removed+=sq(div)
        values.append(faces+cost)
        wrong.append(faces+bad)
        clipped.append(faces+cost-removed)
    assert sum(values)==16*(trial-boundary)
    assert sum(clipped)<=sum(values)
    assert len(set(values))>1 and boundary
    return sum(wrong)!=sum(values),count


def determinant():
    count=0
    for lam,a in product((0,1,2,3,4,6,8,11),range(1,30)):
        prev,current=1,lam+2
        pivot=F(lam+2)
        det=pivot
        for _ in range(1,a):
            prev,current=current,(lam+2)*current-prev
            pivot=(lam+2)-1/pivot
            det*=pivot
        assert det==current
        if lam==0:
            assert current==a+1
        count+=1
    return count


if __name__=="__main__":
    results=[slab(h,r,n) for h,r,n in product((2,3),(1,2,3),(2,3,4))]
    wrong,count=map(sum,zip(*results))
    assert wrong>0
    print("noncommuting slabs",len(results),"orientation sign assignments",16*len(results))
    print("integrated links",count,"wrong incoming transports rejected",wrong)
    print("Dirichlet determinant controls",determinant())
