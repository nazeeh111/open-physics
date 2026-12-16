from math import comb
from fractions import Fraction as Q
angles=0
for m in range(1,15):
    v=[Q(1)]+[Q()]*m
    for n in range(48):
        for i,theta in enumerate(v):
            assert theta==1-Q(sum(comb(n,j) for j in range(i)),2**n)
            if i:
                assert v[i-1]>=theta
            angles+=1
        v=[Q(1)]+[(v[i]+v[i+1])/2 for i in range(m)]
children=0
for m in range(2,11):
    P=Q(32*m)
    for t in range(m-1):
        g=[Q(1+(i+2*t)%4,4) for i in range(m-1)]
        left=sum(g[:t])
        right=sum(g[t+1:])
        a=P/2-g[t]/2-left
        b=P/2-g[t]/2-right
        assert min(a,b)>0
        assert a+b==P-sum(g)
        assert 2*(left+a)+g[t]==P==2*(right+b)+g[t]
        if left!=right:
            assert 2*left+(a+b)+g[t]!=P
        assert 2*(t+1)+2*(m-t-1)==2*m
        children+=1
print(angles,"dyadic angle tests and",children,"exact cyclic seam duplications")
