"""Exact finite controls for the fractional-feedback gauge."""
from fractions import Fraction as Q
from itertools import product

def abel():
    blocks = wrong_sign = modes = 0
    for n in (2,4,8,16,32):
        for s in (1,2,4,8,16,32):
            if s>n:
                continue
            for j, c in product(range(1,n+1),(Q(1,24),Q(1,37))):
                r = 1-c/s
                lam = Q(1,s*s)
                variance = lam*sum(r**(2*i) for i in range(n))
                assert variance <= Q(1,s)/c
                modes += 1
                v = [Q(((i+13)**3 % 29) - 14, 7) for i in range(j)]
                full = sum(r**i*v[i] for i in range(j))
                split = 0
                for start in range(0,j,s):
                    stop = min(start+s,j)
                    pre = [sum(v[start:i+1]) for i in range(start,stop)]
                    tail = r**(stop-1)*pre[-1]
                    adj = sum((r**i-r**(i+1))*pre[i-start] for i in range(start,stop-1))
                    wrong_sign += (tail-adj != tail+adj)
                    split += tail + adj
                    assert abs(tail+adj) <= r**start * max(map(abs,pre))
                    blocks += 1
                assert split == full
    assert wrong_sign > 0
    return modes,blocks,wrong_sign

def profiles():
    cases = 0
    for a in range(1,15):
        # beta=2^(128a), b=beta^(-1/2), n<=beta^(1/2), q<=beta^(3/4)
        b = Q(1,2**(64*a))
        for i in range(6*a+1):
            root = 2**(8*i)
            eta = Q(1,2**i)
            assert (b*root/eta)**2 <= b*root
            cases+=1
    return cases

def identity():
    cases = reversed_sign = 0
    for H in (5,6,7):
        T = H+2
        A = lambda x,t: ((1+(x%H)*7+t*11)**2)%17
        V = lambda x,t: ((1+(x%H)*3+t*8)**3)%19
        F = lambda x,t: A(x,t+1)-A(x,t)+V(x,t)-V(x+1,t)
        for x,t,s,l in product(range(H),range(T),range(1,H),range(1,T)):
            if t+l>T:
                continue
            rect = sum(F(x+i,t+j) for i in range(s) for j in range(l))
            a = sum(A(x+i,t+l)-A(x+i,t) for i in range(s))
            v = sum(V(x,t+j)-V(x+s,t+j) for j in range(l))
            assert rect == a+v
            reversed_sign += (rect != a-v)
            cases+=1
    assert reversed_sign>0
    return cases,reversed_sign

if __name__=="__main__":
    print("linear scalar modes, Abel blocks, wrong signs detected",*abel())
    print("dyadic cutoff profiles",profiles())
    print("rectangle identities, wrong signs detected",*identity())
