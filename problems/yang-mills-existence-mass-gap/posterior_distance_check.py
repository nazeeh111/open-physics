"""Exact finite positive expansion and exchange tests.

There is a local chain r-u-v-e with distant additive interaction r-v.
A first-stage activation freezes v. We sum out every remaining free
variable, then expand the effective orientation weight. The example
tests the algebra only, without a continuum or Wilson assumption.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def run(k,a):
    states=list(product([0,1],repeat=4))
    def local(x):
        r,u,v,e=x
        return (1+k*(r==u))*(1+k*(u==v))*(1+k*(v==e))
    def extra(x):
        return 1+a*(x[0]==x[2])
    def weight(x):
        return local(x)*extra(x)
    direct=defaultdict(F)
    split=defaultdict(F)
    total=0
    for x,y in product(states,repeat=2):
        w=weight(x)*weight(y)
        total+=w
        direct[x[0],x[3],y[0],y[3]]+=w
        pre=extra(x)*extra(y)-1
        assert pre>=0 and pre/(1+pre)<=2*a
        # After expanding, only the active term reads r and v together.
        split[False,(x[0],x[3]),(y[0],y[3])]+=local(x)*local(y)
        split[True,(x[0],x[2],x[3]),(y[0],y[2],y[3])]+=local(x)*local(y)*pre
    assert sum(split.values())==total
    assert sum(v for (on,_,_),v in split.items() if on)<=2*a*total
    # The second orientation change must flip v together with r
    # whenever the first interaction is active.
    repaired=defaultdict(F)
    connected=defaultdict(F)
    errors=0
    for (on,x,y),value in split.items():
        flipx=y[:-1]+x[-1:]
        flipy=x[:-1]+y[-1:]
        other=split[on,flipx,flipy]
        baseline=min(value,other)
        active=value-baseline
        assert baseline>=0 and active>=0
        assert min(other,value)==baseline
        repaired[x[0],x[-1],y[0],y[-1]]+=value
        connected[x[0],x[-1],y[0],y[-1]]+=active
        if value!=other:
            errors+=1
    assert direct==repaired
    assert errors>0
    # After the paired reversal all discrepancies can come only from
    # final active weights, including an active probability on null rows.
    tv=sum(abs(w-direct[y,e,x,f]) for (x,e,y,f),w in direct.items())/2
    assert 0 < tv < sum(connected.values())
    return len(split),errors

if __name__=="__main__":
    results=[run(F(i,9),F(1,j)) for i,j in product(range(1,5),range(3,11))]
    print(sum(n for n,_ in results),'integrated orientations in',len(results),
          'models,',sum(n for _,n in results),
          'failures if the second expansion is omitted')
