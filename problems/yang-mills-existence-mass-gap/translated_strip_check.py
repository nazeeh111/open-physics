"""Exact tests of the sharp cyclic examples and paired geometric comparison.

For a primitive root e and u=|e(1)-1|, the lower energy test retains
neighbor pairs, for which |e(j)-e(j+1)|^2=u^2 exactly. The upper one
bounds |e(j)-e(k)| by u times the cyclic distance. No approximation of a
complex root is used.
"""
from fractions import Fraction as Q
from itertools import product


def dist(h,j):
    return min(j%h,(-j)%h)


def sharp(h,d,adaptive,counts):
    delta=Q(1,d)
    if adaptive:
        # eta=delta^2/H^4 is a rational choice below the manuscript ceiling.
        w=[d*d*h**4,d*h**4]+[1]*(h-2)
    else:
        w=[d**(h//2-dist(h,i)) for i in range(h)]
    W=sum(w)
    t=[w[-i] for i in range(h)]
    assert all(w[(i+1)%h]+w[i-1]>=w[i]*delta for i in range(h))
    if not adaptive:
        assert all(w[(i+1)%h]>=w[i]*delta for i in range(h))
    else:
        counts["directed_failure"] += w[2]<w[1]*delta
    # Rows condition the independent increments on their sum s.
    lower,upper=Q(0),Q(0)
    for s in range(h):
        row=[w[i]*t[(s-i)%h] for i in range(h)]
        low=sum(row[i]*row[i-1] for i in range(h))
        lower += Q(low,sum(row)*W*W)
        pred=1 if adaptive and s==1 else 0
        upper += Q(sum(m*dist(h,i-pred)**2 for i,m in enumerate(row)),W*W)
        counts["conditional_rows"] += 1
    target=delta**(2 if adaptive else 1)
    assert target/16 <= lower <= upper <= 16*target
    # Upper bound on one minus the squared Fourier modulus, divided by u^2.
    assert Q(sum(z*dist(h,i)**2 for i,z in enumerate(w)),W)<=16*delta
    counts["sharp_pairs"] += 1


def paired(h,counts):
    # Two spatial types and a common translation orbit in each.
    rows=[]
    for a,b in product(range(2),repeat=2):
        if a==b:
            r=[(a+2)**(h//2-dist(h,i)) for i in range(h)]
        else:
            r=[2+((i if a<b else -i)%h)**2 for i in range(h)]
        for i in range(h):
            rows.append((r[i],r[(i+1)%h],r[i-1]))
    delta=min(Q(2*p*m,z*z) for z,p,m in rows)
    assert delta==min(Q(p*r+m*s,z*w) for (z,p,m),(w,r,s) in product(rows,repeat=2))
    counts["paired_tests"]+=len(rows)**2
    # With the sum condition on each row alone the two-component claim fails.
    a=[h*h,h*h]+[1]*(h-2)
    assert all(a[(i+1)%h]+a[i-1]>=a[i] for i in range(h))
    assert 2*a[1]*a[-1]<a[0]**2
    counts["single_row_failure"]+=1


def lift(h,d,counts):
    central=range(-h//2+1,h//2+1)
    v={i:(2*d)**(h//2-abs(i)) for i in central}
    z=sum(v.values())
    S={0:1}
    for length in range(1,10):
        new={}
        for i,w in S.items():
            for j,t in v.items():
                new[i+j]=new.get(i+j,0)+w*t
        S=new
        assert sum(w for w in S.values())==z**length
        assert sum(w*i for i,w in S.items())==0
        assert sum(w*i*i for i,w in S.items()) == length*z**(length-1)*sum(w*i*i for i,w in v.items())
        assert d*sum(w*i*i for i,w in S.items())<=16*length*z**length
        if length>=2:
            assert sum(w for i,w in S.items() if abs(i)*2>h)>0
            counts["signed_wrap"]+=1
        counts["lift_moments"]+=1


def main():
    stats=dict(sharp_pairs=0,conditional_rows=0,directed_failure=0,
               paired_tests=0,single_row_failure=0,lift_moments=0,signed_wrap=0)
    for h in (5,7,9,11,13):
        paired(h,stats)
        for d in (2,3,9,53,256):
            sharp(h,d,True,stats)
            sharp(h,d,False,stats)
            lift(h,d,stats)
    assert stats["directed_failure"]>0
    print(stats)


if __name__=="__main__":
    main()
