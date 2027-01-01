"""Independent interval verification of the three azimuth tables.

Use monotonicity with a direct lower slope bound on each dyadic
interval. No second derivative or point sampling of the probabilities.
"""
from pathlib import Path
from functools import cache
from math import isqrt
from shares import S, PI, as_i, atan, sqrt

if not __debug__:
    raise SystemExit("Run without -O.")
N=48


@cache
def separation(i,B,q):
    """Lower endpoints for D(c,d) at the start and for a linear minorant
    at the end of the interval c=i/N, B/(Nq) <= d <= (B+1)/(Nq).
    """
    if i==0:
        return S//2,S//2
    A=i*q
    L=N*q
    rem=L-A-B
    assert rem>=1 and A>0
    if B==0:
        left=S//2
    elif A*B>L*rem:
        left=S-(atan(sqrt(as_i(L*rem)/(A*B)))/PI).h
    else:
        left=S//2+(atan(sqrt(as_i(A*B)/(L*rem)))/PI).l
    # Overestimate separately the three factors of the derivative's
    # denominator. The right endpoint is used only for the d factor.
    gain=isqrt((S*S*A*L)//((B+1)*rem))*S//(2*PI.h*(L-B))
    return left,left+gain


def verify(number):
    raw=(Path("scratch/zero-arcs")/f'arcs{number}.txt').read_text().splitlines()
    size,count=map(int,raw[0].split())
    assert size==N and count>0 and len(raw)==count+N//2+2
    rows=[]
    U=[0]*(N+1)
    P=0
    for record in raw[1:1+count]:
        e,p,*w=map(int,record.split())
        assert 0<=e<=N and p>=0 and len(w)==N-e+1
        assert all(0<=x<=p for x in w) and (not e or w[0]==0)
        vec=[0]*e+w
        rows.append((e,p,vec))
        P+=p
        U=[x+y for x,y in zip(U,vec)]
    assert P>0
    Q={}
    for i,r in enumerate(raw[1+count:]):
        line=list(map(int,r.split()))
        assert len(line)==N-2*i+1 and min(line)>=0
        for j,h in enumerate(line,i):
            Q[i,j]=Q[j,i]=h
    passed=depth=0
    for i in range(N):
        for j in range(N-i):
            # Only the active rows on this edge of the two-dimensional grid.
            rates=[(p,w[i]+w[j],w[j+1]-w[j]) for e,p,w in rows if e<=min(i,j)]
            def within(q,r,d):
                # Twice the numerator in units 1/(S q).
                left=0
                for p,u,v in rates:
                    s=(u*q+v*r)*S
                    left+=max(0,s-p*q*d,2*(s-p*q*S))
                return left<=2*S*((q-r)*Q[i,j]+r*Q[i,j+1])
            def cell(q,r):
                nonlocal passed,depth
                a,b=separation(i,q*j+r,q)
                assert within(q,r,a), (number,i,j,q,r)
                if within(q,r+1,b):
                    passed+=1
                    depth=max(depth,q.bit_length()-1)
                    return
                assert q<2**96
                cell(q*2,r*2)
                cell(q*2,r*2+1)
            cell(1,0)
    C=max(Q.values())
    B=min(U[i]+U[N-i]-Q[i,N-i] for i in range(N+1))
    L=min(U[i]+U[j]+U[k]-Q[i,j]-Q[j,k]-Q[k,i]
          for i,j in Q for k in [N-i-j])
    assert 0<B<=P and 0<L<=P and 0<C<P
    print('Table',number,'P L B C',P,L,B,C,'checked intervals',passed,'depth',depth,flush=True)
    return P,L,B,C


if __name__=='__main__':
    tables=[verify(v) for v in (3,4,5)]
    least=[]
    for b in range(9):
        m=next((m for m in range(29) if all((8-b)*L+b*B-m*C<=7*P for P,L,B,C in tables)),29)
        least.append(m)
    print('Minimum contacts (29 means more than available)',least)
    assert all(least[b]>28 for b in (0,1,2,6,7,8))
    assert least[3]>=27 and least[4]>=26 and least[5]>=27
    print('The only possibilities after the four-pair test are 3 or 4 pairs.')
