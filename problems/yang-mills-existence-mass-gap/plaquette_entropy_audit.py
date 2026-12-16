"""Exact cellular and sharpness checks for the based plaquette comparison.

The small binary complexes are tests of the cellular algebra. The explicit
central shifts are also tested on periods meeting the geometric hypotheses.
"""
from itertools import combinations, product
from random import Random

axes=range(4)
pairs=list(combinations(axes,2))
triples=list(combinations(axes,3))

def add(x,i,key):
    y=list(x)
    y[i]=(y[i]+1)%key[i]
    return tuple(y)

def dx(f,x,i,key):
    return f(add(x,i,key))-f(x)

def rank(rows):
    pivots={}
    for row in rows:
        while row:
            j=row.bit_length()
            if j not in pivots:
                pivots[j]=row
                break
            row^=pivots[j]
    return len(pivots)

def period_rank(lens,inside):
    # Dimension over the binary field of period vectors on supported cocycles.
    sites=list(product(*map(range,lens)))
    ix={(x,i,j):6*k+b for k,x in enumerate(sites) for b,(i,j) in enumerate(pairs)}
    def basis(x,i,j):
        return 1<<ix[x,i,j] if inside(x) else 0
    def d(x,i,j,k):
        return basis(x,j,k)^basis(add(x,i,lens),j,k)
    cub=[d(x,i,j,k)^d(x,j,i,k)^d(x,k,i,j) for x in sites for i,j,k in triples]
    periods=[sum(basis(x,i,j) for x in sites if not any(x[k] for k in axes if k!=i and k!=j))
             for i,j in pairs]
    return rank(cub+periods)-rank(cub)

def pair_check():
    key=(3,3,3,3)
    sites=list(product(*map(range,key)))
    rng=Random(17351)
    signs={(i,j):(-1)**(i+j-1) for i,j in pairs}
    dual={(i,j):tuple(k for k in axes if k not in (i,j)) for i,j in pairs}
    changes=wrong=0
    for mod in (2,3,4,5,6,8,9,10,12):
        for _ in range(9):
            def test():
                periods={(i,j):rng.randrange(mod) for i,j in pairs}
                link={(x,i):rng.randrange(mod) for x in sites for i in axes}
                def form(x,i,j):
                    return ((periods[i,j] if not x[i] and not x[j] else 0)
                            +dx(lambda y:link[y,j],x,i,key)-dx(lambda y:link[y,i],x,j,key))%mod
                return periods,{(x,i,j):form(x,i,j) for x in sites for i,j in pairs}
            a,f=test()
            b,g=test()
            ans=sum(signs[p]*a[p]*b[dual[p]] for p in pairs)%mod
            calc=control=0
            for x in sites:
                for i,j in pairs:
                    k,l=dual[i,j]
                    y=add(add(x,i,key),j,key)
                    calc+=signs[i,j]*f[x,i,j]*g[y,k,l]
                    control+=signs[i,j]*f[x,i,j]*g[x,k,l]
            assert calc%mod==ans
            wrong+=control%mod!=ans
            changes+=1
    return changes,wrong

def sharpness():
    key=(18,12,12,12)
    u=(0,2,3,5)
    def h(x,j):
        return u[j]*int(1<=x[0]<=9 and x[j]==0)
    active=0
    for x in product(*map(range,key)):
        for i,j in pairs:
            v=dx(lambda y:h(y,j),x,i,key)-dx(lambda y:h(y,i),x,j,key)
            exp=(u[j]*(int(x[0]==0)-int(x[0]==9))*int(x[j]==0) if i==0 else 0)
            assert v==exp
            active+=v!=0
    assert active==2*3*12**2
    return active

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("cup pairings and failures without offsets",pair_check())
    for radius in (3,4):
        m=2*radius+3
        dims=(2*m,3,3,3)
        sec=lambda x:min(x[0],2*m-x[0])<=radius
        other=lambda x:abs(x[0]-m)<=radius
        values=[period_rank(dims,t) for t in (sec,other,lambda x:True)]
        assert values==[3,3,6]
        print("radius",radius,"period ranks",values)
    print("full-size central shifts",sharpness(),"of",6*18*12**3,"faces")
