"""Exact arithmetic of a uniform dyadic comparator and independent thermal sheet tests."""
import json, math
from itertools import product
import numpy as np
from scipy.special import expit
from thermal import ROOT

def height(a,m):
    l=1<<m; t=a%l
    return (t&-t).bit_length()-1 if t else m

def five(x,y,m):
    return tuple(height(z,m)&1 for z in [x,y,x+y,2*x+y,x+2*y])

def read(a,b,c,d,e):
    # Equal-color but inconsistent damaged words are mapped deterministically.
    return np.where(a!=b,np.where(a==c,-1,1),np.where(a!=d,-1,np.where(a!=e,1,0)))

def field(L):
    m=L.bit_length()-1; assert 1<<m==L
    h=np.array([height(i,m) for i in range(L)],dtype=np.int16)
    x,y=np.ogrid[:L,:L]
    u=np.broadcast_arrays(*[h[v%L]&1 for v in (x,y,x+y,2*x+y,x+2*y)])
    exact=np.sign(h[:,None]-h[None,:])
    assert np.array_equal(read(*u),exact)
    return np.stack(u),exact

def enumerate_ising(beta):
    L=4;n=L*L
    profiles=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int8).reshape(-1,L,L)
    walls=sum((profiles!=np.roll(profiles,1,i)).sum((1,2)) for i in (1,2))
    k=profiles.sum((1,2))
    mass=np.exp(-beta*walls)*(k<=8)
    mass/=mass.sum()
    spin=mass@k/n
    # Given the phase, distinct tape species at one coordinate are independent.
    inputs,exact=field(L)
    err=sum(spin**sum(w)*(1-spin)**(5-sum(w))*
            np.mean(read(*(inputs^np.array(w)[:,None,None]))!=exact)
            for w in product(range(2),repeat=5))
    return dict(betaJ=beta,spin=float(spin),tie=float(mass[k==8].sum()),
                comparison=float(err),normalizer=float(np.exp(-beta*walls).sum()))
def snap(L,beta,sweeps,seed):
    # Record the z=0 slice. On each sheet, u is y if coefficient of x is one,
    # and x otherwise. The other in-sheet coordinate is z.
    rng=np.random.default_rng(seed)
    words,exact=field(L)
    x,y=np.meshgrid(np.arange(L),np.arange(L),indexing='ij')
    a=np.zeros((5,L,L,L),dtype=np.int8) # error bits at (species,sheet,u,z)
    mask=np.indices((L,L)).sum(axis=0)%2
    look=expit(-beta*(4-2*np.arange(5)))
    def sample():
        bits=np.stack([a[i,t%L,u,0] for i,(t,u) in enumerate(
            [(x,y),(y,x),(x+y,y),(2*x+y,x),(x+2*y,y)])])
        detected=read(*(words^bits))
        return dict(wrong=int(np.count_nonzero(detected!=exact)),minority=float(a.mean()),
                    weak=int(np.count_nonzero(a.sum((2,3))>=L*L//2)),
                    rows=[''.join('l=g'[v+1] for v in row) for row in detected])
    out=[]
    for i in range(sweeps+1):
        if i in (0,1,4,16,sweeps):
            out.append(dict(sweep=i,**sample()))
        if i==sweeps:break
        for p in [0,1]:
            k=sum(np.roll(a,s,ax) for s in (-1,1) for ax in (2,3))
            b=(mask==p)
            a[:,:,b]=rng.random((5,L,L**2//2))<look[k[:,:,b]]
    return dict(L=L,betaJ=beta,seed=seed,frames=out)
def main():
    count=0
    for m in range(1,12):
        L=2**m;field(L);count+=L*L
    # Exact high-bit edge cases and random shifts beyond finite images.
    rng=np.random.default_rng(2362)
    truth=['l','e','g']
    for m in [13,17,28,48]:
        for _ in range(200):
            x,y=map(int,rng.integers(1<<m,size=2))
            assert int(read(*five(x,y,m)))==int(np.sign(height(x,m)-height(y,m)))
            count+=1
    out=dict(pairs=count,exact4=[enumerate_ising(b) for b in (.5,.8,1.,1.2,1.6,2.)],
             images=[snap(64,b,40,7610+i) for i,b in enumerate([.7,1.,1.3,1.6])])
    print(count,out['exact4'],[[item['wrong'] for item in row['frames']] for row in out['images']])
    (ROOT/'runs'/'tapes.json').write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main()
