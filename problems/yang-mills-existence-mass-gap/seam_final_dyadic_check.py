"""Endpoint n=1 and multiple-layer slab controls."""
from collections import Counter

def reflected(n,H):
    p,a=divmod(H,2*n)
    u=[0]
    for b in [n]*p+[a//2]:
        u+=list(range(1,b+1))+list(range(b-1,-1,-1))
    u+=([0] if a%2 else [])
    assert u[-1]==u[0] and len(u)==H+1
    v=u[:-1]
    rows=neg=zero=wrapped=0
    for s in [1,2,4,8,16,32,64]:
        if s*4>H: continue
        for a in range(n+1):
            copies=[t for t,x in enumerate(v) if x==a]
            assert n*len(copies)<=4*H
            for t in copies:
                end=v[(t+s)%H]
                bits=[]
                for j in range(t,t+s):
                    x=v[j%H]
                    y=v[(j+1)%H]
                    if x==y: continue
                    if bits and bits[-1]==(y,x): bits.pop()
                    else: bits.append((x,y))
                assert len(bits)==abs(end-a)
                assert abs(end-a)<=min(s,n)
                rows+=1
                neg+=end<a
                zero+=end==a
                wrapped+=t+s>=H
    return rows,neg,zero,wrapped

def pooled():
    count=0
    for n in [1,2,3,7,31,63]:
        for marks in [1,2,7,13]:
            for H in [256,271,553]:
                D=n*H**2*marks
                N=H**3*marks
                assert n*N==H*D
                assert (3*n+2)*H**2*marks<=5*D
                for q in (1,2,4,8,16,32,64):
                    for s in [u for u in [1,2,4,8,16,32,64] if u<=q]:
                        # Squared ratio of raw to desired rate with a<=1/q^2.
                        for b in (q*q,q*q+1,4*q*q-1):
                            # b=1/a and q=largest dyadic <=sqrt(b).
                            assert (b*b*s)/(q*s**4)>=(q**3)/(s**3)
                        assert D>=q*q
                        count+=1
    return count
if __name__=='__main__':
    z=[reflected(n,H) for H in [64,65,128,131,256,267] for n in (1,2,3,5,7,8,15)]
    print('all reflected starts and reversed, zero, wrap cases',*(sum(row[i] for row in z) for i in range(4)))
    print('pooled schedules',pooled())
