"""Rational support and parity controls for the crossed seam estimates."""
from fractions import Fraction as Q
from itertools import product
count=0
for P,d,delta in product((4,8,12,32),(Q(1,8),Q(1,4),Q(1,2),Q(2,3)),(Q(1,8),Q(1,7),Q(1,6))):
    delta*=d
    w=P-2*delta
    h=d/4
    assert 2*P-w>=w>0 and h<w
    for t in (0,d/128,-d/128):
        xs=(d,(d+P-d)/2,P-d)
        for x in xs:
            n=x+t
            m=x-t
            assert delta+d/2<n<P-delta-d/2
            assert delta+d/2<m<P-delta-d/2
            V=(delta-t,delta-x)
            assert V[0]-V[1]==m and V[0]+V[1]==2*delta-n
            Hp=(2*delta-x,-t)
            Vp=(delta+t,x-delta)
            for R,L in ((Hp,V),(Vp,(x,t))):
                assert R[0]+R[1]==L[0]+L[1]
                assert R[0]-R[1]==2*delta-(L[0]-L[1])
            assert w+d<=Hp[0]%(2*w)<=w+P-d
            assert -h/2<t<h/2 and -h/2<Hp[1]<h/2
            assert h/2< V[1]+w < w-h/2
            assert h/2< Vp[1] < w-h/2
            assert V[0]+w > Vp[0]+d
            # Projecting V to ordinary time without the x shift
            # would create a common x layer when t=0.
            if t==0:
                assert V[0]==Vp[0]
            count+=1
print("oblique support and twisted seam",count)
count=0
for P,delta in product(range(96,320,4), range(2,10,2)):
    w=P-2*delta
    for a,b in product((0,1,2,3),repeat=2):
        n=a+b
        m=a-b
        assert (n-m)%2==0
        for x,y in ((n+2*w,m),(n,m+2*P),(2*delta-n,m),(n,2*delta-m)):
            assert (x-y)%2==0
        assert w%2==0 and (2*P-w)%2==0
        count+=1
print("grid parities",count)
