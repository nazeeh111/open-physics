"""Independent rational packet and smooth chord checks across all remainders."""
from fractions import Fraction as F
from random import Random
from itertools import combinations_with_replacement

def need(flag,why):
    if not flag:
        raise ArithmeticError(why)

def setup():
    # Build achieved complex root geometry rather than arbitrary vectors.
    # Each row has t=(15/16)^h, D in [0,4t]. Thus inverse squared norm
    # c=D+(1-t)^2. For a root favoring 1 choose distances (t M,M).
    out=[]
    counts=0
    for h in range(10):
        t=F(15,16)**h
        for j in range(6):
            d=F(4*j,5)*t
            c=d+(1-t)**2
            if c==0:continue
            norm2=1/c
            a=(1-norm2*(1-t*t))/2
            y2=norm2*t*t-a*a
            need(y2>=0,'negative height')
            for reflect in (True,False):
                real=1-a if reflect else a
                x0,x1=(1,t) if reflect else (t,1)
                b=(x0/x1)-1-d/(2*x1*x1)
                derivative=-(1-real)/((1-real)**2+y2)
                need(derivative==b,'signed derivative')
                for s in (F(0),F(1,13),F(1,2),F(8,11),F(1)):
                    square=((real-s)**2+y2)/norm2
                    need(square==((1-s)*x0+s*x1)**2-d*s*(1-s),'chord identity')
                    need(square>=0 and square<=1,'squared distance')
                    counts+=1
                out.append((0 if reflect else h,1-x1,d))
    print(counts,'realizable complex chord and endpoint derivative checks',flush=True)
    return out

def order(roots):
    rng=Random(243)
    tried=0; classes=0; pairs=0
    for k in range(2,14):
        for q in [2,3,6,13]:
            for w in range(k):
                n=k*q+w; N=n-1; Q=q+bool(w)
                m=Q-1; j=N-k*m
                need(j==(k-1 if w==0 else w-1) and k*m<=N,'size margin')
                theta=F(m,N)
                need(0<theta<=F(1,k),'theta')
                classes+=1
                for trial in range(5):
                    r=[rng.choice(roots) for _ in range(n-1)] + [(0,F(9,10),0)]
                    # Four tie forms. Compare p_z via integer h, v_z and
                    # d_z by the exact rationals from the previous test.
                    indices=list(range(n)); rng.shuffle(indices)
                    ranked=sorted(indices, key=lambda i:(-r[i][0],-r[i][1]))
                    packets=[ranked[jj::k] for jj in range(k)]
                    need(sorted(map(len,packets))==[q]*(k-w)+[q+1]*w,'cyclic sizes')
                    for idx in [0,1]:
                        S=[sum(r[i][idx] for i in packet) for packet in packets]
                        need(max(S)-min(S)<=max(a[idx] for a in r),'packet range')
                    marker=max(indices,key=lambda i:r[i][1])
                    pool=sorted((i for i in indices if i!=marker),key=lambda i:-r[i][0])
                    best=sum(r[i][0] for i in pool[:m])
                    total=sum(a[0] for a in r)
                    retained=sorted(pool[:N-j],key=lambda i:-r[i][2])
                    windows=[retained[a::k] for a in range(k)]
                    need(all(len(x)==m for x in windows),'m rows')
                    P=[sum(r[i][0] for i in packet) for packet in windows]
                    D=[sum(r[i][2] for i in packet) for packet in windows]
                    need(max(D)-min(D)<=4,'curvature range')
                    for group,ps in enumerate(P):
                        if ps!=max(P):continue
                        need(m*total<=N*ps<=N*best,'winner p interval')
                        need(sum(r[i][2] for i in pool)<=k*D[group]+4*(k-1+j),'winner d bound')
                        chosen={marker,*windows[group]}
                        sizes=sorted(map(len,packets))
                        sizes.remove(Q)
                        need(len(chosen)==Q and sum(sizes)==n-len(chosen),'completion')
                        tried+=1
                    for a in range(k):
                        for b in range(a+1,k):
                            need(not set(packets[a]).intersection(packets[b]),'two packet overlap')
                            pairs+=1
    print(classes,'remainder classes',tried,'curvature choices including ties',pairs,'legal pairs',flush=True)

def chord_loss():
    # Direct H_x comparison on exp(p)=r^h with r=17/16.
    # n=2q-1 > 2m. Integer slope j with sum h>=nj models the
    # threshold c=j log r. Compare rational exponentiated products.
    R=F(17,16)
    test_count=0
    for N in [3,5,7,9]:
        m=(N-1)//2
        for x in [F(0),F(1,4),F(9,10),F(1)]:
            H=[R**h/(1+x*(R**h-1)) for h in range(6)]
            for h in combinations_with_replacement(range(6),N):
                threshold=sum(h)//N
                prod=F(1)
                for index in h[-m:]:
                    prod*=H[index]
                need(prod>=H[threshold]**m,'exact top-m chord')
                test_count+=1
    print(test_count,'direct exact chord-product comparisons',flush=True)

if __name__=='__main__':
    order(setup())
    chord_loss()
