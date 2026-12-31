"""Independent symbolic SU(2) checks for the continuous-time band.

No use of tensor-product Clebsch--Gordan tables. On the graph of two
squares sharing an edge, gauge-fix a spanning tree. Start both loops with
the common edge. Their two remaining holonomies are independent unit
quaternions x,y. Invariant polynomials are evaluated at A=x_0, B=y_0,
C=vec(x).vec(y). C has degree two. Three private edges per loop give
the individual Laplacians, and the common edge differentiates both by
simultaneous left quaternion multiplication. All calculations except
the reported Fourier samples are rational.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import comb,pi,cos,exp
import json

Z=(0,0,0)
A=(1,0,0)
B=(0,1,0)

def check(ok,why):
    if not ok:raise ArithmeticError(why)

def plus(p,*terms):
    y=p.copy()
    for f,q in terms:
        if f:
            for e,c in q.items():
                y[e]=y.get(e,0)+f*c
                if not y[e]: del y[e]
    return y

def vecsum(u,v):return tuple(a+b for a,b in zip(u,v))
def prod(p,q):
    r={}
    for u,a in p.items():
        r=plus(r,(a,{vecsum(u,v):b for v,b in q.items()}))
    return r

@lru_cache(None)
def m1(i,k):
    # E[A^i(1-A^2)^k], A the first coordinate of Haar S^3.
    if i%2:return Q(0)
    if k:return m1(i,k-1)-m1(i+2,k-1)
    h=i//2
    return Q(comb(2*h,h),4**h*(h+1))

@lru_cache(None)
def moment(e):
    i,j,l=e
    if l%2:return Q(0)
    k=l//2
    return m1(i,k)*m1(j,k)/(l+1)

def ip(p,q):
    return sum((a*b*moment(vecsum(u,v)) for u,a in p.items()
                for v,b in q.items()),Q(0))

@lru_cache(None)
def base(e,common):
    # -2(Delta_x+Delta_y) - sum_i L_i^x L_i^y
    i,j,k=e
    out={}
    def add(v,x,y,z):
        if not v:return
        key=(i+x,j+y,k+z)
        check(min(key)>=0,"invalid monomial")
        out[key]=out.get(key,Q(0))+v
        if not out[key]: del out[key]
    add(2*((i+k)*(i+k+2)+(j+k)*(j+k+2)),0,0,0)
    add(-2*i*(i-1),-2,0,0)
    add(-2*j*(j-1),0,-2,0)
    add(-4*k*(k-1),0,0,-2)
    add(2*k*(k-1),2,0,-2)
    add(2*k*(k-1),0,2,-2)
    if common:
        add(-i*j,-1,-1,1)
        add(i*k,-1,1,-1)
        add(-i*k,1,1,-1)
        add(j*k,1,-1,-1)
        add(-j*k,1,1,-1)
        add(-k*(k-1)-3*k,1,1,-1)
        add(-k*(k-1)-2*k,0,0,0)
        add(k*(k-1),0,0,-2)
        add(-k*(k-1),2,0,-2)
        add(-k*(k-1),0,2,-2)
        add(k*(k-1),2,2,-2)
    return out

def electric(p,common):
    y={}
    for u,c in p.items():y=plus(y,(c,base(u,common)))
    return y

def basis(n):
    return [(i,l-i-2*k,k) for l in range(n+1)
            for k in range(l//2+1) for i in range(l-2*k+1)]

def solve(src,n,e0,common):
    L=basis(n)
    cols=[]
    null=({Z:Q(1)},) if e0==0 else ({A:Q(2)},{B:Q(2)})
    for v in L:
        t={v:Q(1)}
        col=plus(base(v,common),(-e0,t),*((ip(t,g),g) for g in null))
        check(set(col).issubset(L),"electric closure")
        cols.append(col)
    M=[[c.get(v,Q(0)) for c in cols]+[src.get(v,Q(0))] for v in L]
    for i in range(len(L)):
        j=next(t for t in range(i,len(L)) if M[t][i])
        M[i],M[j]=M[j],M[i]
        d=M[i][i]
        M[i]=[z/d for z in M[i]]
        for j,row in enumerate(M):
            if j!=i and row[i]:
                d=row[i]
                M[j]=[a-d*b for a,b in zip(row,M[i])]
    answer={v:row[-1] for v,row in zip(L,M) if row[-1]}
    check(plus(electric(answer,common),(-e0,answer),(-1,src))=={},"exact inverse")
    for g in null:check(ip(g,answer)==0,"null leakage")
    return answer

def expansion(V,u,e0,common,n):
    # Normalize by <u,u(J)>=<u,u>. Solve one more energy coefficient
    # than the order of the last eigenvector.
    U=[u];E=[Q(e0)]
    check(electric(u,common)==plus({},(e0,u)),"free eigenvector")
    for j in range(1,n+1):
        b=prod(V,U[-1])
        E.append(-ip(u,b)/ip(u,u))
        if j==n: break
        src=plus(b,*((E[l],U[j-l]) for l in range(1,j+1)))
        U.append(solve(src,j+int(e0>0),e0,common))
    return E

def controls():
    g={Z:Q(1)}
    V={A:Q(1),B:Q(1)}
    single={A:Q(1)}
    n=6
    def modes(common):
        vac=expansion(V,g,0,common,n)
        def wave(sign):
            e=expansion(V,{A:Q(2),B:Q(2*sign)},6,common,n)
            return [a-b for a,b in zip(e,vac)]
        return wave(1),wave(-1)
    e0=expansion(single,g,0,True,n)
    e1=expansion(single,{A:Q(2)},6,True,n)
    one=[a-b for a,b in zip(e1,e0)]
    check(one[2]==Q(7,120),"single loop")
    s,t=modes(True)
    d,f=modes(False)
    check(d==f==one,"two disjoint graphs")
    for x in (s,t,d,f,one):check(not any(x[1::2]),"odd orders")
    addition=(s[2]+t[2])/2-one[2]
    hop=(s[2]-t[2])/2
    check(addition==hop==Q(-1,168),"shared edge")
    diag=one[2]+12*addition
    check(diag==Q(-11,840) and diag+12*hop==Q(-71,840),"cubic coefficient")
    check(-Q(8,3)*hop==Q(1,63),"minimum curvature")
    edges=basis(4)
    for u,v in product(edges,repeat=2):
        check(ip(base(u,True),{v:1})==ip({u:1},base(v,True)),"symmetric generator")
    return {"independent_hamiltonian":"common left rotation of two Haar quaternions",
            "symmetry_checks":len(edges)**2, "one_loop":list(map(str,one)),
            "adjacent_even":list(map(str,s)),"adjacent_odd":list(map(str,t)),
            "disjoint_even":list(map(str,d)),"disjoint_odd":list(map(str,f)),
            "extra_diagonal_per_neighbor":str(addition),"hopping":str(hop),
            "bottom_second_order":str(diag+12*hop)}

def geometry(N):
    origin=(0,0,0)
    def step(v,i,d=1):return tuple((x+d*int(i==j))%N for j,x in enumerate(v))
    axes=[(0,1),(0,2),(1,2)]
    # List all non-backtracking four-step cycles through 0.
    def walk(v,seen,edges):
        if len(edges)==4:
            return [frozenset(edges)] if v==origin else []
        out=[]
        for i,j in product(range(3),(-1,1)):
            u=step(v,i,j)
            if u in seen and not (u==origin and len(edges)==3):continue
            out.extend(walk(u,seen|{u},edges+[(v if j>0 else u,i)]))
        return out
    def face(v,ij):
        i,j=ij
        return frozenset([(v,i),(v,j),(step(v,i),j),(step(v,j),i)])
    keys=list(product(product(range(N),repeat=3),axes))
    p={k:face(*k) for k in keys}
    check(set(walk(origin,{origin},[]))=={s for (v,ij),s in p.items() if
        any(origin in (x,step(x,i)) for x,i in s)},"minimal cycles")
    total=0
    for ij in axes:
        root=p[origin,ij]
        nb=[k for k in keys if len(p[k]&root)==1]
        check(len(nb)==12 and all(len(p[k]&root)<=1 for k in keys
              if k!=(origin,ij)),"adjacency")
        for k in product(range(N),repeat=3):
            a=[2*pi*i/N for i in k]
            for jl in axes:
                value=0j
                for v,o in nb:
                    if o!=jl:continue
                    z=sum(a[i]*(v[i]+.5*((i in o)-(i in ij))) for i in range(3))
                    from cmath import exp as cexp
                    value+=cexp(1j*z)
                if ij==jl:expected=2*sum(cos(a[i]) for i in ij)
                else:
                    m,n=set(ij)^set(jl)
                    expected=4*cos(a[m]/2)*cos(a[n]/2)
                check(abs(value-expected)<2e-12,"Fourier orientation")
                total+=1
    return total

def constants():
    def bound(n):
        return sum(Q(1,1)/factorial(k) for k in range(n))+Q(n+1,n*factorial(n))
    from math import factorial
    check(20*bound(9)<60 and 32**2*bound(9)<56**2,"absolute majorants")
    check(Q(960,2048)<Q(1,2) and Q(60,2048)<Q(1,16),"contraction")
    # Extended a free excitation with a single edge must fail gauge
    # averaging. A noncompact boundary example is deliberately excluded.
    return {"sites":"3D cubic", "max_contraction":str(Q(960,2048)),
            "relative_at_endpoint":str(Q(56,2048))}

if __name__=='__main__':
    print(json.dumps(dict(quaternion=controls(),fourier_checks=sum(geometry(n) for n in (5,6,8)),
                     fixed_point=constants()),indent=2,sort_keys=True))
