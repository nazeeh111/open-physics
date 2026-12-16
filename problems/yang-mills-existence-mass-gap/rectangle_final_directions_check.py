"""Integer threshold and coloring checks for separated thin rectangles."""
from math import isqrt

def geometry():
    total=0
    false_bound=0
    for exp in range(8,35):
        for delta in (-1,0,1,17):
            ell=2**exp+delta
            if ell<256: continue
            R=2**((isqrt(ell)//16).bit_length()-1)
            for S in (ell,2*ell+3,16*ell,4096*ell):
                assert 256*R**2<=ell<1024*R**2
                assert 4*R<S
                assert ell+2*R<=2*ell
                assert ell*(R**2+S)<=1025*S*R**2
                false_bound+=S>1024*R**2
                assert S+12*R<=2*S
                total+=1
    return total,false_bound

def spacing():
    tests=0
    for ell in range(1,240):
        r=isqrt(4*ell-1)+3
        N=isqrt(16*ell-1)+1
        for x in range(N,N+12):
            labels=[]
            for j in range(x):
                forbidden={c for i,c in enumerate(labels) if min(j-i,x-j+i)<r}
                labels.append(next(k for k in range(2*r) if k not in forbidden))
            assert len(set(labels))<=2*r
            assert max(labels.count(v) for v in set(labels))*r<=2*x
            for j,v in enumerate(labels):
                for i in range(j):
                    if v==labels[i]:
                        assert min(j-i,x-j+i)>=r
                        assert (min(j-i,x-j+i)-2)**2>=4*ell
            tests+=1
    return tests
if __name__=='__main__':
    print('aspect-ratio comparisons and false absolute middle-cost caps',geometry())
    print('greedy circular spacings incl. rounding',spacing())
