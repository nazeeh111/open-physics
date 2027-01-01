"""Convert verified endpoint samples into bounds on whole edge segments."""
from fractions import Fraction as Q
from collections import defaultdict
from material import high,display

LABEL=("12","24","b","2","a","flat12","flat24","8")
FAMILY=(0,1,0,1,0,2,2,1)
D=10**10
R=Q(".14")
B=(Q(".149"),Q(".225"))

def group_samples(path,knots):
    raw=defaultdict(list)
    for line in path.read_text().splitlines():
        i,*nums=map(int,line.split())
        assert 0<=i<8 and i not in (5,6) and len(nums)==12
        row=[(Q(x,D),Q(y,D)) for x,y in zip(nums[::2],nums[1::2])]
        assert all(0<=y-x<=Q(3,D) for x,y in row)
        (a,b),*fields=row
        if i==0:a,b=1-b,1-a
        # Recover the unique mesh dyadic in the outward decimal interval.
        exact=set()
        for l,h in zip(knots,knots[1:]):
            step=(h-l)/(1<<20)
            z=max(0,-((l-a)//step))
            while z<=1<<20 and l+step*z<=b:
                exact.add(l+step*z)
                z+=1
        assert len(exact)==1,(i,a,b)
        x=exact.pop()
        raw[i].append((x,*fields))
        if i<2:
            l,h=fields[3]
            raw[i+5].append((x,*fields[:3],(-2*h,-2*l),fields[4]))
    assert set(raw)==set(range(8))
    rows={}
    for i,v in raw.items():
        v.sort()
        a=0 if i in (0,5,7) else 1
        if i==7:
            # On the last piece up to the regular endpoint continue the
            # Hessian norm by the third-derivative bound. No point solve
            # or assumption on a tabulated value is made at this endpoint.
            x,h,*_=v[-1]
            assert knots[18]<x<knots[19]
            d=Q(".159")*(1-knots[19])
            bound=h[1]+Q(".160")*(knots[19]-x)*Q(".11")*high(d,-34)
            v.append((knots[19],(Q(),bound),None,None,(Q(),Q()),None))
        assert v[0][0]==knots[a] and v[-1][0]==knots[19]
        assert all(y[0]>x[0] for x,y in zip(v,v[1:]))
        known={x[0] for x in v}
        assert set(knots[a:20])<=known
        for k in range(a,19):
            rows[i,k]=[x for x in v if knots[k]<=x[0]<=knots[k+1]]
    return rows

def rates(arc,i,k):
    if i==7:return Q(".159"),Q(".160")
    return arc[LABEL[i],k][2:]

def distance(i,x,y):
    if i in (0,5):return min(R,Q(".292")*(1-y))
    if i in (1,6):return min(R,Q(".327")*x,Q(".327")*(1-y))
    if i==7:return min(R,Q(".159")*(1-y))
    return min(R,Q(".47")*x,Q(".47")*(1-y))

def make(path,cert):
    knots=list(map(Q,cert["knots"]))
    arcs={tuple(k):tuple(map(Q,v)) for k,v in cert["robin"]}
    rows=group_samples(path,knots)
    envelope={}
    length=[Q(),Q()]
    for (i,k),v in sorted(rows.items()):
        f=FAMILY[i]
        slow,fast=rates(arcs,i,k)
        assert 0<slow<=fast
        q=arcs[LABEL[i],k][0] if i!=7 else Q()
        data=[]
        for left,right in zip(v,v[1:]):
            x,h0,_,_,q0,v0=left
            y,h1,_,_,q1,v1=right
            assert all(r is None or (r[0]<=fast and r[1]>=slow) for r in (v0,v1))
            d=distance(i,x,y)
            assert 0<d<=R
            z=high(d,-9)
            step=fast*(y-x)
            C=Q(".243")*z/d**2
            T=Q(".11")*z/d
            H=Q(".23")*z
            err=(C+3*H*T)*step*step/8
            upper=max(h0[1],h1[1])+err
            if f<2:
                upper=min(B[f]*z,upper)
                length[f]+=step*min(B[f]*z,(h0[1]+h1[1])/2+Q(2,3)*err)
            qerr=Q("1.16")*(C+30*H*T+168*H**3)*step*step/8
            if f==2:qerr*=2
            qmin=max(q,min(q0[0],q1[0])-qerr)
            data.append((x,y,upper,qmin))
        assert data[0][0]==knots[k] and data[-1][1]==knots[k+1]
        envelope[LABEL[i],k]=data
    for f,V in enumerate(((Q(".30"),Q(".51"),Q(".51"),Q(".51"),Q(".51")),
                          (Q(".16"),Q(".51"),Q(".51"),Q(".51"),Q(".51")))):
        for u in V:
            length[f]+=B[f]*high(Q(".97"),-9)*high(u*knots[1],16)/Q(".64")
        length[f]=Q("1.000001")*(2*length[f]+Q("2e-7"))
    k=[l/Q("12.56") for l in length]
    print("Boundary lengths in the curvature metric <=",*[display(x) for x in length])
    print("Lengths divided by 4 pi <=",*[display(x) for x in k],flush=True)
    return envelope,k
