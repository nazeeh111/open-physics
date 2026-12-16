"""Exact adaptive shift rules on paired skeleton paths, with two collars."""
from collections import Counter
from itertools import product


def test():
    h = 4
    iunit = 1j
    weights = (5,4,1,2)
    count = Counter()
    wrong = 0

    def edge(a,b):
        return weights[(b-a)%h]

    def density(x):
        return edge(x[0],x[1])*edge(x[1],x[2])*edge(x[2],x[3])*edge(x[3],x[4])

    def sign(a,b):
        return 1 if edge(a,b+1)>=edge(a,b-1) else -1

    def f(x,j,k=0):
        if j not in (1,2):
            return 0
        return iunit**x[j] * (1 + 2*j + ((x[j+1]+k-x[j])%h)**2)

    def W(x):
        return f(x,1) + f(x,2)

    def shift(x,j,s,suffix):
        return tuple((v+s)%h if k==j or (k>j and suffix) else v
                     for k,v in enumerate(x))

    def H(x,j,s):
        return f(x,j,1) if s>0 else (1+iunit)*f(x,j)-iunit*f(x,j,-1)

    for x in product(range(h), repeat=5):
        total = 0
        assert W(shift(x,0,1,True)) == iunit*W(x)
        for j in (1,2,3):
            a,b = sign(x[j-1],x[j]),sign(x[j],x[j+1])
            A = H(x,j-1,a)-f(x,j-1)+iunit*f(x,j)-H(x,j,b)
            total += A
            u = shift(x,j,a,a==b)
            v = shift(x,j+1,a,True) if a==b else x
            assert u[:j]+u[j+1:] == v[:j]+v[j+1:]
            assert 4*density(u)>=density(x) and 4*density(v)>=density(x)
            diff = W(u)-W(v)
            assert A==(diff if a>0 else -iunit*diff)
            wrong += (a<0 and A!=diff)
            count[a,b] += 1
        assert total == (iunit-1)*W(x)
    assert len(count)==4 and wrong>0
    return sorted(count.items()),wrong


if __name__ == "__main__":
    print("sign branches and wrong-factor detections:",test())
