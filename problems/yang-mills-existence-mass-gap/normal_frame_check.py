"""Discrete bounds for the direct and balanced temporal expansions."""
from math import ceil,sqrt,log2
from fractions import Fraction as F

def run():
    counts=dict(binary_levels=0, buffers=0, direct=0, longer=0, lost_divisor=0)
    for n in range(1,801):
        lengths=[n]
        total=0
        depth=0
        while max(lengths)>1:
            total+=sum(x for x in lengths if x>1)
            lengths=[u for x in lengths if x>1 for u in (x//2,(x+1)//2)]
            depth+=1
        assert total<=n*ceil(log2(n))
        counts["binary_levels"]+=1
        x=n
        width=0
        while x>1:
            width+=ceil(sqrt(x))
            x=(x+1)//2
        assert width<=10*sqrt(n)
        counts["buffers"]+=1
    for k in range(101,511):
        eta=F(1,k)
        n=F(1,2)-4*eta
        b=F(-1,2)+eta
        B=F(-1,2)+2*eta
        assert n+B<0 and n+2*B<b
        assert 6*n-11 <= -8
        counts["direct"]+=1
        for j in (7,8,10,16):
            x=1-j*eta
            assert x/2+B<0 and x/2+2*B<b
            assert 6*x+3-17 < -7
            counts["lost_divisor"]+=x+2*B>=b
            counts["longer"]+=1
    assert counts["lost_divisor"]>0
    print(counts)

if __name__=="__main__":
    run()
