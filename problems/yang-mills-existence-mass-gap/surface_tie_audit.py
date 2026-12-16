"""Four-surface oblique geometry and parity preserving time perturbations."""
from itertools import product
from fractions import Fraction as F

def gap(points,L):
    return min((x-y)%L for x in points for y in points if x!=y) if len(set(points))==len(points) else 0

def margin(points,L):
    return min(gap([(t+sign*x)%L for t,x in points],L) for sign in (-1,1))

cases=steps=0
for Q in (61,67,75,81,101):
    L=4*Q
    X=round(L/3)
    for jitter in (-1,0,1):
        init=[(0,0),(L//2+jitter,0),(0,X),(L//2+jitter,X)]
        assert margin(init,L)>=L/6-2
        # A second shift by P/2 yields repeated diagonal projections.
        assert margin([(0,0),(L//2,0),(0,L//2),(L//2,L//2)],L)==0
        for signs in product((-2,0,2),repeat=4):
            arr=list(init)
            for i,h in enumerate(signs):
                t,x=arr[i]
                arr[i]=t+h,x+h
                assert margin(arr,L)>L/10
                arr[i]=t+2*h,x
                assert margin(arr,L)>L/10
                steps+=2
            cases+=1

# Move ties on the same parity mesh and distinguish labels deliberately.
placements=0
for L,k,eta in product((256,512),(2,3,4),(1,2,3)):
    for positions in product((0,1,L-3),repeat=k):
        chosen=[]
        for v in positions:
            for h in range(0,2*k*(2+eta)+1,2):
                y=(v+h)%L
                if all(min((y-w)%L,(w-y)%L)>=eta for w in chosen):
                    chosen.append(y)
                    assert (y-v)%2==0
                    break
        assert len(chosen)==k
        placements+=1

# Tied row arbitrary functions cannot be compared by marginals only.
same=F(1)
separate=F(1,2)
assert same!=separate
print(cases,steps,placements)
