"""Arithmetic checks on cell availability, double limits and support-point passage."""
from fractions import Fraction as F
from itertools import product


def choose(L, D, j, x):
    if not (1 <= x <= D[j]):
        raise ValueError("out of range")
    if j == 0:
        return 1
    d = D[j-1]
    l = L[j-1]
    if x<=d:
        return choose(L,D,j-1,x)
    if x<l:
        return d
    return l*choose(L,D,j-1,x/l)


def schedule():
    cases = unusual = 0
    # Include jumps where x lies above D_j but below L_j.
    for L in [(3,)*11,(3,101,5,17,7,3,9),(9,3,1009,3,5,17,9)]:
        D=[1]
        for l in L:
            D.append(D[-1]*l)
        C=max(F(l,d) for l,d in zip(L,D))
        for j in range(len(D)):
            for u in range(257):
                x=1+F(u,256)*(D[j]-1)
                z=choose(L,D,j,x)
                assert D[j]%z==0 and x/C<=z<=x
                unusual += j>0 and D[j-1]<x<L[j-1]
                cases += 1
        for P,H0 in product((4,8,12,28,404,4096), (F(1,3),F(2),F(7,4))):
            if P<4*H0:
                continue
            x=P/(4*H0)
            j=next(i for i,d in enumerate(D) if d>=x)
            m=choose(L,D,j,x)
            hp=F(P,4*m)
            assert H0<=hp<=C*H0
            for d in D[j:]:
                side=P*d
                b=side//(2*m)
                assert b%2==0 and 2*m*b==side
                assert F(b,2*d)==hp
    assert unusual
    print(f"Divisor bounds passed for {cases} arguments, including {unusual} overshoots")


def moment_roots():
    # Uniform character in [0,1], exact phase moments x^(4n).
    # This includes a support point x=1 with zero probability.
    roots = []
    for n in range(1,81):
        z0,z1,z2=(F(1,4*k+1) for k in (n-1,n,n+1))
        assert z1*z1 < z0*z2
        root = float(z1)**(1/(4*n))
        if roots:
            assert root>roots[-1]
        roots.append(root)
        assert z1>=F(1,10)*F(9,10)**(4*n)
    assert roots[0]<.7 and roots[-1]>.98
    print("80 mixed moment inequalities passed, including a null support point")


def placements():
    for n in range(1,40):
        # Profile extends 1/8 of h about each center, so tube separation is 7h/4.
        pts=[(2*k+1,2*d+1) for k,d in product(range(2*n),range(2))]
        assert min(max(abs(a-x),abs(b-y)) for (a,b) in pts for (x,y) in pts
                   if (a,b)!=(x,y)) - F(1,4) == F(7,4)
        assert sum(k%2 for k in range(2*n) for _ in range(2))==2*n
        assert all(F(1,8)<a<4*n-F(1,8) for a,b in pts)
    # For the array z_{P,N}=1_{N>P}, all iterated limits are one,
    # yet the diagonal N=P gives zero. Replacing the lower limits by
    # that diagonal would contradict the valid row estimate.
    z=lambda p,n:int(n>p)
    assert all(z(p,p+1)==1 and z(p,p)==0 for p in range(1,401))
    print("39 separated row placements and 400 invalid diagonal controls passed")


if __name__ == "__main__":
    schedule()
    moment_roots()
    placements()
