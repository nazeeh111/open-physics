"""Integer tests for lifted time words and effective pin box scales."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

def heights(word):
    a=lo=hi=0
    for x in word:
        a+=(x==1)-(x==-1)
        hi=max(a,hi)
        lo=min(a,lo)
    return lo,hi,a

def compress(word):
    if len(word)==1:
        return (list(word) if word[0] else []),0
    m=len(word)//2
    left,ns=compress(word[:m])
    right,nt=compress(word[m:])
    inversions=0
    lo,hi,t=heights(word)
    z=left+right
    while True:
        where=next((i for i in range(1,len(z))
                    if abs(z[i-1])>abs(z[i]) or z[i-1]==-z[i]),None)
        if where is None:
            break
        i=where
        if z[i-1]==-z[i]:
            del z[i-1:i+1]
        else:
            z[i-1],z[i]=z[i],z[i-1]
            inversions+=1
        l,h,end=heights(z)
        assert lo<=l and h<=hi and end==t
    assert inversions<=len(left)*len(right)
    assert len(z)==sum(abs(word.count(k)-word.count(-k)) for k in (1,2,3,4))
    return z,ns+nt+inversions

def words():
    n=0
    swaps=0
    for J in range(1,6):
        for w in product((0,1,-1,2,-2,3,-3),repeat=J):
            _,s=compress(w)
            swaps+=s
            n+=1
    return n,swaps

def sizes():
    cases=0
    for p in range(2,15):
        beta=2**(4*p)
        for H,R in product((2**p,2**(p+1),beta),(1,2,3,2**p,beta)):
            chi=beta//(4*p)
            count=lambda t:t*min(t,H)**2*min(t,R)
            lo,hi=1,beta
            while lo+1<hi:
                t=(lo+hi)//2
                if count(t)<=chi:
                    lo=t
                else:
                    hi=t
            l=lo
            assert count(l)<=chi<count(l+1)<=16*count(l)
            assert l*(4*p)<=16*isqrt(beta)
            assert Q(l,H*H*R)<=1
            assert Q(l*l,4*p*H**4)<=1
            assert Q(l*l,1)*(Q(1,l)+Q(1,H))**2*(Q(1,l)+Q(1,R))*Q(1,l)<=16
            J=min(beta,H*H)
            assert Q(1,J*J)+Q(1,J*isqrt(J)*R)<=2*Q(1,beta)+Q(1,H**4)+Q(1,R*H**3)
            cases+=1
    return cases

if __name__=="__main__":
    print("time-preserving words and merge swaps",*words())
    print("anisotropic pin and diagonal profiles",sizes())
