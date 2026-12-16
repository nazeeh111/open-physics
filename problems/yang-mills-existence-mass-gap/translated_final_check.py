"""Exact checks on adaptive jump recovery and local slab swap geometry."""
from fractions import Fraction as Q
from itertools import product


def test_signs():
    scales=wrong=0
    for H in range(5,24,2):
        for exponent in range(1,9):
            d=Q(1,2**exponent)
            e=d*d/H**4
            def weight(j,a):
                return 1 if j==0 else (d if j==a else e)
            n=1+d+(H-2)*e
            err=Q(0)
            omitted=Q(0)
            for a,b in product(range(-(H//2),H//2+1),repeat=2):
                mass=weight(a,-1)*weight(b,1)/(n*n)
                pred=-1 if (a+b)%H==H-1 else 0
                if a in (0,-1) and b in (0,1):
                    assert (pred!=a)==(a==-1 and b==1)
                if pred!=a:
                    err+=mass
                if a:
                    omitted+=mass
            assert err<=d*d+2*H*e
            assert omitted>=d/2
            wrong+=omitted>d*d+2*H*e
            scales+=1
    return scales,wrong


def slab():
    checks=0
    for H in (4,5,7):
        for T in (6,9):
            sites=list(product(range(H),repeat=3))
            for a in (0,1,2):
                chosen=set(t for t in range(T) if t%3==a)
                R={(x,t,i) for x in sites for t in chosen for i in range(4)
                    if (sum(x)+t+i)%5}
                def shift(x,t,i):
                    return (tuple((v+(j==i))%H for j,v in enumerate(x)),(t+(i==3))%T)
                plaques=[]
                for x,t,i,j in product(sites,range(T),range(4),range(4)):
                    if i>=j:
                        continue
                    p=R.intersection([(x,t,i),(x,t,j),(*shift(x,t,i),j),(*shift(x,t,j),i)])
                    if len(p)>=2:
                        plaques.append(p)
                for k in range(H):
                    prefix={e for e in R if e[0][0]<k or (
                        e[0][0]==k and (e[2]+sum(e[0]))%2)}
                    cross=sum(bool(p & prefix) and bool(p-prefix) for p in plaques)
                    assert cross<=36*H**2*len(chosen)
                    checks+=1
    return checks


if __name__=="__main__":
    print("jump estimators and omissions:",*test_signs())
    print("irregular slab cuts:",slab())
