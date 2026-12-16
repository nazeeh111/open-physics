"""Auxiliary orientation-chain and variable-length count controls."""
from fractions import Fraction as Q
from itertools import product


def check():
    ok=wrong=0
    for w in range(1,9):
        p=Q(1,4*w+2)
        rho=1-2*p
        for theta in (-1,1):
            prob={theta:Q(1),-theta:Q(0)}
            expected=[]
            for j in range(2*w):
                prob={z:(1-p)*prob[z]+p*prob[-z] for z in (-1,1)}
                if j%2==0:
                    expected.append(prob[1]-prob[-1])
            assert rho**(2*w)>=Q(1,4)
            for a in product((-1,1), repeat=w+1):
                D=[a[j]-a[j+1] for j in range(w)]
                true=theta*(a[0]-a[-1])
                estimate=sum(d*m/rho**(2*j+1) for j,(d,m) in enumerate(zip(D,expected)))
                assert estimate==true
                wrong+=sum(d*m for d,m in zip(D,expected))!=true
                ok+=1
    return ok,wrong


def counts():
    total=0
    for k in range(4,200):
        colors=(k+1)*sum((2*(1<<i)+1)**2 for i in range(k.bit_length()))
        assert colors <=20*k**3
        beta=k**4
        n=beta**6
        r=beta**2*k**9
        m=Q(n,beta*k**6)
        assert r*m/k**3==beta*n
        assert r*n/k**5>=beta*n
        total+=1
    return total


if __name__=="__main__":
    print("oriented tests and omitted corrections:",*check())
    print("scale counts:",counts())
