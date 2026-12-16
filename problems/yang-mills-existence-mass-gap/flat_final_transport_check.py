"""Exact weak norm and diagonal seam transport controls."""
from fractions import Fraction as Q
from itertools import product

def weak2_sq(a):
    order=sorted((abs(x) for x in a),reverse=True)
    total=Q(0)
    ans=Q(0)
    for i,x in enumerate(order,start=1):
        total+=x
        ans=max(ans,total*total/i)
    return ans

def transform():
    n=wrong=0
    for q,H in product(range(2,15),range(2,23)):
        phases=tuple((i+1)%q for i in range(q-1))
        phases+=(-sum(phases),)
        assert sum(phases)==0
        for x,a in product(range(H),phases):
            seam=H*a if x==H-1 else 0
            val=-x*a+seam+((x+1)%H)*a
            assert val==a
            wrong+=x*a+seam-((x+1)%H)*a!=a
            n+=1
    return n,wrong
def smooth():
    n=0
    fixed=0
    for m in range(1,9):
        z=[Q(2**j) for j in range(m) for _ in range(4**(m-1-j))]
        threshold=weak2_sq(z)
        assert threshold<=4**m
        if m>=7: fixed+=sum(x*x for x in z)>threshold
        for u in (1,2,5):
            out=[(z[i]+2*z[(i+u)%len(z)]+z[(i+u+1)%len(z)])/4 for i in range(len(z))]
            assert weak2_sq(out)<=threshold
            n+=1
    assert fixed>0
    return n,fixed
if __name__=='__main__':
    print('constant root phases and reversed gauge failures',transform())
    print('weak endpoint averages and stronger norm failures',smooth())
