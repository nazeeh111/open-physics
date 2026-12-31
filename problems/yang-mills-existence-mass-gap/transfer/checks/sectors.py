"""Exact diagnostics for the translation and square bounds in sectors.tex.

Run from the research folder with python3 -IB checks/sectors.py.
All pass/fail comparisons use integers or rational numbers.
"""
from fractions import Fraction as Q
from itertools import permutations,product,combinations
from math import factorial
from random import Random
import json


def check(cond, why):
    if not cond: raise ArithmeticError(why)


def rational_overlaps():
    # Machin's identity and alternating sums enclose pi independently.
    def at(x,k):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(k))
    pl=Q(31415926535,10**10)
    pu=Q(31415926536,10**10)
    check(pl<16*at(Q(1,5),10)-4*at(Q(1,239),5),"pi lower")
    check(pu>16*at(Q(1,5),11)-4*at(Q(1,239),4),"pi upper")
    n=512
    a=Q(1,128)
    def cosine(x,j):
        return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(j+1))
    lo,hi=cosine(pu/n,3),cosine(pl/n,4)
    c=1-Q(1,n-1)
    V,J=Q(n**4,16),(n-1)**4
    W=lambda r: ((1+r)/(1-r))**2
    A=lambda r: V+2*a*W(r)+a*a*J
    t=lambda r: 1-a*a*J/A(r)
    p=lambda r: r*(1+2*r)**3/27
    d=lambda r: (1-r)*(1+2*r)**3
    check(Q(1,2)<c<lo<hi<1,"cosine order")
    # Conservative bounds with all denominators rounded outwards.
    p_min=t(lo)*p(lo)+(1-t(hi))*p(c)
    d_max=t(hi)*(1-lo)*(1+2*hi)**3+(1-t(lo))*d(c)
    k2_max=(V*(1-2*(1-Q(1,n))*(1-hi**2))+2*a*W(hi)*(2*hi**2-hi)
               +a*a*J*(2*c-1))/A(lo)
    u_min=(W(lo)+a*J)/A(hi)
    check(p_min-k2_max>Q(15,10**6),"distant correction")
    check(u_min>Q(264,100) and d_max<Q(557,10**6),"local correction")
    check(u_min/4096-d_max>Q(1,16384),"gap above kernel")
    for r in (lo,hi,c):
        for j in range(5):
            value=d(r)+p(r)*(-1)**j*3**(4-j)-(1-2*r)**j*(1+2*r)**(4-j)
            check(value>=0,"Fourier correction corner")
    return {"p_minus_k2_min":float(p_min-k2_max),"d_max":float(d_max),
            "U_over_A_min":float(u_min),"coercive_margin_min":float(u_min/4096-d_max)}


def projections():
    # Ground sector bit and four independent fluctuating bits. Projections
    # refresh one fluctuating bit. Test the weighted square on every Walsh mode.
    w=[Q(1,128),Q(1,17),Q(1,4),Q(13,16)]
    spectrum=[sum(w[i] for i in range(4) if mode>>i&1)
              for mode in range(32)]
    check(spectrum.count(0)==2,"two ground sectors expected")
    check(all(x*x>=x/4096 for x in spectrum),"square bound")
    # A shift preserving all components makes the static difference zero.
    # A swap acting on the sector bit gives a nonzero static difference.
    f=[1 if i&16 else -1 for i in range(32)]
    d=[Q(0),Q(0)]
    for i in range(32):
        d[0]+=Q(f[i]*(f[i]-f[i^1]),32)
        d[1]+=Q(f[i]*(f[i]-f[i^16]),32)
    check(d==[0,2],"static distinction")
    return {"walsh_modes":32,"component_dimension":2,"same_component_difference":0,
            "wrong_shift_difference":2}


def gauge_paths():
    # A 4D flat S3 field is a pure gauge transform of commuting holonomies.
    # Check every step of the constructive translation path, including
    # the eight-link star flips and wrap-around. The boxes are small tests.
    rng=Random(2251109)
    group=list(permutations(range(3)))
    mul={(g,h):tuple(g[h[i]] for i in range(3)) for g,h in product(group,repeat=2)}
    inv={g:tuple(g.index(i) for i in range(3)) for g in group}
    ident=group[0]
    n=4
    vertices=list(product(range(n),repeat=4))
    def step(v,i,t=1):return tuple((y+t*(j==i))%n for j,y in enumerate(v))
    edges=list(product(vertices,range(4)))
    def face(field,v,i,j):
        return mul[field[v,i],field[step(v,i),j]]==mul[field[v,j],field[step(v,j),i]]
    def test(field):
        return all(face(field,v,i,j) for v in vertices for i,j in combinations(range(4),2))
    nstars=0
    for iteration in range(4):
        gauge={x:rng.choice(group) for x in vertices}
        links={}
        a=(1,2,0) if iteration%2==0 else (1,0,2)
        for v,i in edges:
            h=a if (v[i]==0 and i%2==0) else ident
            links[v,i]=mul[mul[gauge[v],h],inv[gauge[step(v,i)]]]
        check(test(links),"flat initial data")
        for i in range(4):
            target={(v,j):links[step(v,i),j] for v,j in edges}
            out={(v,j):mul[mul[links[v,i],target[v,j]],inv[links[step(v,j),i]]]
                for v,j in edges}
            check(out==links,"parallel translation")
            order=vertices.copy()
            rng.shuffle(order)
            for v in order:
                u=inv[links[v,i]]
                for j in range(4):
                    out[v,j]=mul[u,out[v,j]]
                    prev=step(v,j,-1)
                    out[prev,j]=mul[out[prev,j],inv[u]]
                # All incident plaquettes at the vertex preserve flatness.
                for j,k in combinations(range(4),2):
                    for dx,dy in product((0,-1),repeat=2):
                        x=step(step(v,j,dx),k,dy)
                        check(face(out,x,j,k),"incident face changed")
                nstars+=1
            check(out==target and test(out),"translation target")
    return {"group":"S3","site_changes":nstars,"changed_plaquettes_tested":24*nstars}


def moving():
    # Circulant, symmetric, strictly positive transfer with Fourier group Z2^3.
    # Characters have absolute value one. A nontrivial character permutes
    # the energy labels. Expand the period-p opposite pairing in both bases.
    states=range(8)
    char=lambda i,x: (-1)**((i&x).bit_count())
    eig=[Q(1),Q(5,23),Q(1,9),Q(1,9),Q(1,11),Q(1,31),Q(1,43),Q(1,101)]
    cnt=0
    for h in range(1,7):
        K=[[sum(char(x,i)*char(y,i)*eig[i]**h for i in states)/8 for y in states] for x in states]
        check(min(min(row) for row in K)>0,"strictly positive power")
        for p in range(1,8):
            num=sum(K[x][y]**2*char(x,p)*char(y,p) for x in states for y in states)
            direct=sum(eig[i]**h * eig[i^p]**h for i in states)
            check(num==direct and num>=eig[p]**(2*h),"phase lower")
            check(sum(char(x,p) for x in states)==0,"moving character")
            cnt+=1
    return cnt


def support():
    cases=0
    for K in (1,3,8,53):
        for b in (16*(K+4),16*(K+4)+1):
            for origin in range(0,2*b,b//9):
                intervals=[(origin,origin)]
                for j in range(1,17):
                    q=(3*b)//4
                    active=[]
                    for ctr in range(-20,21):
                        if ctr%2!=j%2:continue
                        if any(right>=ctr*b-q and left<=ctr*b+q for left,right in intervals):
                            active.append(ctr*b)
                    for centre in active:
                        check(4*abs(centre-origin)<=4*(j-1)*b+3*b,"excessive light cone")
                        intervals.append((centre-q-K-3,centre+q+K+3))
                        cases+=1
    return cases


if __name__=="__main__":
    print(json.dumps({"arithmetic":"exact comparisons, decimal summaries",
        "bounds":rational_overlaps(),"local_spectrum":projections(),"translations":gauge_paths(),
        "moving_phases":moving(),"active_centers":support()},sort_keys=True,indent=2))
