"""Controls on the variable evaluation point and left-to-right truncation."""
from fractions import Fraction as Q
from math import factorial, comb
from random import Random

def falling(n,j):
    return comb(n,j)*factorial(j)

def jet(n,k,v):
    return falling(n,k)*v**(n-k) if k <= n else Q(0)

def term(n,k,v,x):
    return jet(n,k,v)*(x-v)**k/factorial(k)

njet = rec = 0
for n in range(1,15):
    for k in range(1,11):
        y = Q(1,20*k)
        v = 3*y/4
        for m in range(11):
            x = y*m/10
            derivative = sum((-k1*(x-v)**(k1-1)*jet(n,k1,v)
                    if k1 else Q(0))/factorial(k1)
                    +(x-v)**k1*jet(n,k1+1,v)/factorial(k1) for k1 in range(k))
            assert derivative == (x-v)**(k-1)*jet(n,k,v)/factorial(k-1)
            njet += 1
            if x <= y/2:
                assert abs(x-v) <= v and abs(x-y/2) <= y/2
            else:
                assert x <= y
            if k>n:
                assert sum(term(n,k1,v,x) for k1 in range(k)) == x**n
                rec += 1

def mag2(x):
    return sum(t*t for t in x)

def act(Y,x):
    return [x[j]*Y[0][j] for j in Y[1]]

def adj(Y,x):
    return [x[Y[1].index(j)]*Y[0][j] for j in range(len(x))]

def cut(Y,K):
    return [a if abs(a)<= K else 0 for a in Y[0]], Y[1]

rng = Random(179)
tests = wrong = 0
for n in range(2,9):
    for k in range(2,7):
        for _ in range(18):
            Ys = [([rng.randint(-8,8) for _ in range(n)],rng.sample(range(n),n))
                    for _ in range(k)]
            Ks = [rng.randint(2,7) for _ in Ys]
            x = [Q(rng.randint(-4,4),5) for _ in range(n)]
            for j in reversed(range(k)):
                Y = Ys[j]
                y = act(Y,x)
                z = act(cut(Y,Ks[j]),x)
                e = [u-v for u,v in zip(y,z)]
                h = mag2(adj(Y,y))/(Ks[j]**2)
                factor = 1
                for i in reversed(range(j)):
                    e = act(cut(Ys[i],Ks[i]),e)
                    factor *= Ks[i]
                assert mag2(e) <= h*factor**2
                wrong += mag2(e)>h
                tests+=1
                x=y
print("Taylor identities, exact reconstructions",njet,rec)
print("prefix clipping and missing-prefix failures",tests,wrong)
