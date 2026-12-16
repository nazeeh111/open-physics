"""Exact reflection words, disjoint forward copies and displaced time coloring."""
from collections import Counter

def walk(H,n):
    p,a=divmod(H,2*n)
    out=[0]
    for stop in [n]*p+[a//2]:
        out+=list(range(1,stop+1))+list(range(stop-1,-1,-1))
    if a%2: out.append(0)
    assert len(out)==H+1
    assert max(Counter(out[:-1]).values())*n<=4*H
    forward=[set(range(2*n*j,2*n*j+n+1)) for j in range(p)]
    assert len(set.union(*forward))==len(forward)*(n+1)
    assert p*4*n>=H
    return out[:-1]

def test(H,n):
    v=walk(H,n)
    cnt=0
    neg=zero=0
    s=1
    while s<=n//2:
        for t in range(H):
            a=v[t]
            end=v[(t+s)%H]
            steps=[]
            for j in range(t,t+s):
                x,y=v[j%H],v[(j+1)%H]
                if x==y: continue
                nxt=(min(x,y),y-x)
                if steps and steps[-1]==(nxt[0],-nxt[1]): steps.pop()
                else: steps.append(nxt)
            direct=([(j,1) for j in range(a,end)] if end>=a
                     else [(j,-1) for j in range(a-1,end-1,-1)])
            assert steps==direct
            assert a-s<=end<=a+s
            neg+=int(end<a)
            zero+=int(end==a)
            cnt+=1
        assert 4*s+4-2*s>=2
        s*=2
    return cnt,neg,zero

if __name__=='__main__':
    tests=[test(H,n) for n in range(2,21) for H in range(4*n,7*n+2)]
    print('schedules, lifted words, negative shifts, zero shifts',len(tests),
          *(sum(x[i] for x in tests) for i in range(3)))
