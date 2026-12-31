"""Exact volume transport and area bounds on every bi-infinite binary sequence."""
from layers import *
B=10**12
def extended(q):
    return 2*q['a'][0]+q.get('z',(0,None))[0]
def transfer(data):
    # l(current) is total volume loss of the plane to the preceding interstitial site.
    base=(0,)*6;L={base:extended(data[base+(0,)])/2}
    todo=[base]
    for u in todo:
        for k in range(2):
            bits=u+(k,);q=data[bits];v=bits[1:]
            h=L[u]-extended(q)-q['i'][0]
            if v in L:assert L[v]==h
            else:L[v]=h;todo.append(v)
    assert len(L)==64
    return L
def faces(data,L,bits):
    q=data[bits]
    d=L[bits[:-1]]-extended(q)/2
    names='ab' if bits[3] else 'abz'
    for k in names:
        delta,O=q[k]
        total=0
        for j in (-1,0):
            F0=[(r,P,V) for r,(h,P,V,t) in O.items() if h==(j,'i')]
            assert len(F0)==2
            h=(delta/2+(-1 if j==0 else 1)*d/len(names))/2
            for r,P,V in F0:
                total+=h
                yield h,r,P,V
        assert delta==total
def magnitude(V):
    a=dot(V,V)*B**2/256**2
    assert isinstance(a,F) and a>0
    return isqrt(a.numerator//a.denominator)
@lru_cache(None)
def normals(a):
    # Integer approximation at scale 10^12, coordinate error at most one unit.
    m=dot(a,a)
    return tuple((1 if t>=0 else -1)*isqrt((B*t)**2//m) for t in a)
@lru_cache(None)
def imbalance(A):
    sides=defaultdict(list)
    for r,P in A:
        for x,y in zip(P,P[1:]+P[:1]):sides[tuple(sorted((x,y)))].append(r)
    assert len(sides)==3*len(A)-6
    u=0
    for (x,y),(r,s) in sides.items():
        p=add(add(normals(r),normals(sub(s,r))),normals(mul(-1,s)))
        # Three unit vectors, error norm <= 3 sqrt(3) units.
        residual=isqrt(dot(p,p))+7
        v=sub(y,x)
        length=isqrt(dot(v,v)*B**2//256)+1
        u+=(-(-2*length*residual//(3*B)))
    return u

def cost(data,L,bits):
    q=data[bits]
    base=sum(magnitude(V) for d,A in q.values() for r,(tag,P,V,t) in A.items())
    n=sum(len(A) for d,A in q.values())
    m=base;error=n;worst=F()
    for h,r,P,V in faces(data,L,bits):
        c=mul(F(1,len(P)),tuple(map(sum,zip(*P))))
        apex=(0,0,0) if h>=0 else r
        a=3*h/dot(V,sub(c,apex))
        assert 0<=a<1,(bits,r,h,float(a))
        worst=max(worst,a)
        x=add(c,mul(a,sub(apex,c)))
        s=0
        for u,v in zip(P,P[1:]+P[:1]):
            W=mul(F(1,2),cross(sub(u,x),sub(v,x)))
            assert dot(W,x)>0 and dot(W,sub(r,x))>0
            s+=magnitude(W)
        m+=2*(s-magnitude(V))
        error+=2*len(P)
        m-=2
        error+=2
    loss=sum(imbalance(tuple((r,t[1]) for r,t in A.items())) for d,A in q.values())
    return (base,n),(m,error),worst,loss
def cycle(A):
    start=(0,)*7
    a,n=A[start]
    # Price minus the same number of ordinary cells, multiplied by four.
    E={u:(0 if u==start else 4*b-(4-u[3])*(a+n)) for u,(b,e) in A.items()}
    def check(m):
        p={u[:-1]:0 for u in E}
        for _ in range(len(p)):
            changed=False
            for w,r in E.items():
                b=p[w[:-1]]+r-4*m*w[3]
                if p[w[1:]]>b:changed=True;p[w[1:]]=b
            if not changed:return p
    lo=-B;hi=B
    while lo+1<hi:
        m=(hi+lo)//2
        if check(m):lo=m
        else:hi=m
    p=check(lo)
    assert p and all(E[b]+p[b[:-1]]-p[b[1:]]>=4*lo*b[3] for b in E)
    print('reference full mean x 4 in trillionths',a,a+n,'per missing site >=',lo,'trillionths')
    return a,lo,max(map(abs,p.values()))
def run():
    data=library()
    print('binary windows',len(data),'distinct ordered inputs',poly.cache_info().misses,flush=True)
    L=transfer(data)
    print('potential states',len(L),'largest volume transport at a cut below',1+max(abs(v) for v in L.values())//1,flush=True)
    C={bits:cost(data,L,bits) for bits in data}
    print('maximum cone fraction below',(max(v[2] for v in C.values())*10000)//1+1,'/ 10000',flush=True)
    a,d,h=cycle({k:u[0] for k,u in C.items()})
    b,e,g=cycle({k:u[1] for k,u in C.items()})
    assert min(a,b)>4*5296000000000 and min(d,e)>0
    print('average traction x 4 in trillionths',C[(0,)*7][3],'largest four-site total',max(q[3] for q in C.values()))
    # With displacement rho and length ratio <= 6/5 the charge is 1.1 rho per length.
    assert b>21187802312000 and e>146000000000
    for j in [6,7]:
        def adjust(q):
            (x,g),_,_,loss=q
            return x-(11*j*loss+9999)//10000,g
        print('radius',j,'/1000',end=' ')
        m,k,r=cycle({i:adjust(q) for i,q in C.items()})
        if j==6:assert m>4*5288900000000 and k>=125160000000
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    run()
