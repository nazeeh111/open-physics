"""Exact finite regressions for paper/walls.tex. Python 3.11+, stdlib only.

The samples check algebra and concrete kernels. No asymptotic Yang--Mills
measurement or independent formal verification is implied by this program.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod
from collections import defaultdict
import json

def check(cond, why):
    if not cond:
        raise ArithmeticError(why)

def mul(A,B):
    Bt=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in Bt] for row in A]

def eye(n):
    return [[Q(i==j) for j in range(n)] for i in range(n)]

def power(A,n):
    check(n>=0,"negative matrix exponent")
    B=eye(len(A))
    while n>0:
        if n%2: B=mul(B,A)
        n//=2
        if n: A=mul(A,A)
    return B

def trace(A):
    return sum(row[i] for i,row in enumerate(A))

def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b,strict=True))/2

def tridiagonal(rhs,c):
    n=len(rhs)
    v=[Q(1)]*n
    a=rhs.copy()
    for i in range(1,n):
        check(v[i-1]>0,"nonpositive elimination pivot")
        v[i]-=c*c/v[i-1]
        a[i]+=c*a[i-1]/v[i-1]
    y=[Q(0)]*n
    for i in reversed(range(n)):
        y[i]=(a[i]+(c*y[i+1] if i+1<n else 0))/v[i]
    ext=[0]+y+[0]
    for i in range(n):
        check(y[i]==rhs[i]+c*(ext[i]+ext[i+2]),"wrong barrier")
    return y

def transport(left,right,cost):
    """Maximize cost, using residual shortest paths, then certify the dual."""
    L=list(left)
    R=list(right)
    n=len(L)
    m=len(R)
    src,sink=n+m,n+m+1
    size=sink+1
    graph=[[] for _ in range(size)]
    def add(i,j,cap,price):
        rev=[i,0,-price,None]
        edge=[j,cap,price,rev]
        rev[3]=edge
        graph[i].append(edge)
        graph[j].append(rev)
        return edge
    for i,x in enumerate(L): add(src,i,left[x],Q(0))
    for j,y in enumerate(R): add(n+j,sink,right[y],Q(0))
    arcs={(i,j):add(i,n+j,Q(2),-cost(x,y))
          for i,x in enumerate(L) for j,y in enumerate(R)}
    def paths(start):
        dist=[None]*size if start is not None else [Q(0)]*size
        if start is not None: dist[start]=Q(0)
        prev=[None]*size
        for step in range(size):
            changed=False
            for i,edges in enumerate(graph):
                if dist[i] is None: continue
                for edge in edges:
                    j,cap,price,_=edge
                    if cap<=0: continue
                    value=dist[i]+price
                    if dist[j] is None or dist[j]>value:
                        dist[j]=value
                        prev[j]=(i,edge)
                        changed=True
            if not changed: return dist,prev
        raise ArithmeticError("negative cycle")
    sent=Q(0)
    while sent<1:
        dist,prev=paths(src)
        check(dist[sink] is not None,"no augmenting path")
        here,path=sink,[]
        while here!=src:
            here,edge=prev[here]
            path.append(edge)
            check(len(path)<size,"augmenting cycle")
        flow=min(e[1] for e in path)
        for e in path:
            e[1]-=flow
            e[3][1]+=flow
        sent+=flow
    check(sent==1,"unbalanced transport")
    opt=-sum(e[2]*e[3][1] for e in arcs.values())
    prices,_=paths(None)
    dual=sum(prices[i]*left[x] for i,x in enumerate(L))-sum(prices[n+j]*right[y] for j,y in enumerate(R))
    for (i,j),arc in arcs.items():
        check(prices[i]-prices[n+j]>=-arc[2],"dual feasibility")
    check(opt==dual,"transport duality")
    return opt

def four_letters():
    """Two nearly shared classes, plus a separate short-lived letter."""
    c=Q(2,5)
    steps=6
    one=Q(1)
    t=Q(3,4)
    f=Q(1,6)
    sites=range(4)
    def equiv(i,j): return i//2==j//2
    A=[[one/4+t*(Q(equiv(i,j),2)-one/4)+f*(Q(i==j)-Q(equiv(i,j),2))
            for j in sites] for i in sites]
    powers=[power(A,k) for k in range(steps+1)]
    Z=trace(powers[-1])
    check(Z==1+t**steps+2*f**steps,"spectrum of 4-state bridge")
    pairs=list(product(sites,repeat=2))
    mid={(i,j):[A[i][z]*A[z][j]/powers[2][i][j] for z in sites] for i,j in pairs}
    err={(u,v):tv(mid[u],mid[v])-c*((u[0]!=v[0])+(u[1]!=v[1])) for u in pairs for v in pairs}
    def pair_given(j,x):
        ans={}
        for i,k in pairs:
            p=powers[j-1][x][i]*powers[2][i][k]*powers[steps-j-1][k][x]/powers[-1][x][x]
            if p: ans[i,k]=p
        check(sum(ans.values())==1,"conditional pair weights")
        return ans
    # Symmetry reduces the initial ordered pairs to three orbits.
    results=[]
    for j in range(1,steps):
        first=pair_given(j,0)
        results.append([transport(first,pair_given(j,i),lambda u,v:err[u,v]) for i in (0,1,2)])
    check(results==results[::-1],"time-reversal of transportation cost")
    summary=[]
    for g,prob in ((1,[one/4,one/4,one/2]),(2,[one/2,one/2,Q(0)])):
        e=[sum(a*b for a,b in zip(row,prob,strict=True)) for row in results]
        rhs=e.copy()
        rhs[0]+=1*c*(1-prob[0])
        rhs[-1]+=c*(1-prob[0])
        limit=tridiagonal(rhs,c)[steps//2-1]
        marg=[[4*powers[steps//2][i][z]**2/Z for z in sites] for i in sites]
        lower=sum(weight*tv(marg[0],marg[j]) for j,weight in enumerate(prob))
        tail=((t**steps if g==1 else 0)+2*f**steps)/Z
        check(0<tail<=lower<=limit,"bridge upper bound")
        summary.append({"rank":g,"thermal_tail":str(tail),"opposite_TV":str(lower),
            "bound":str(limit),"rounded_upper":float(limit),"fractional_sources":[str(x) for x in e]})
    check(any(d>0 for d in err.values()),"test should exercise a positive local excess")
    return summary

def exact_profiles():
    ncases=0
    for m,q in product(range(2,18),[Q(1,17),Q(1,2),Q(17,19),Q(4999,5000)]):
        c=q/(1+q*q)
        rhs=[Q(0)]*(2*m-1)
        rhs[0]=rhs[-1]=c/2
        sol=tridiagonal(rhs,c)
        expected=[(q**i+q**(2*m-i))/(2*(1+q**(2*m))) for i in range(1,2*m)]
        check(expected==sol,"closed tridiagonal Green solution")
        check(q**(2*m)/(1+q**(2*m))<=sol[m-1],"two-state spectral tail")
        ncases+=1
    return ncases

def sphere(exps):
    """Haar on SU(2) in four quaternion coordinates."""
    if any(k%2 for k in exps): return Q(0)
    num=prod(prod(range(1,k,2)) for k in exps)
    den=prod(range(4,4+sum(exps),2))
    return Q(num,den)

def su2_wilson():
    """The conditional Wilson law on a periodic column of spatial links.

    Pin every other spatial and all temporal links to identity on a 4D
    torus with spatial side at least 3. Each retained link has four
    spatial plaquettes and one temporal neighbor in each direction.
    D=4 after identifying the unit sphere with SU(2).
    """
    zero=(0,0,0,0)
    coord=[tuple(int(i==j) for i in range(4)) for j in range(4)]
    beta=Q(1,8192)
    # After dropping common exponential constants, all entries are rational.
    def pmul(A,B):
        C=defaultdict(Q)
        for x,a in A.items():
            for y,b in B.items():
                C[tuple(i+j for i,j in zip(x,y,strict=True))]+=a*b
        return dict(C)
    def integral(A): return sum(a*sphere(x) for x,a in A.items())
    def gram(poly,weight):
        return [[integral(pmul(pmul(x,y),weight)) for y in poly] for x in poly]
    weight={zero:Q(1)}
    for _ in range(4):
        weight=pmul(weight,{zero:1+beta,coord[0]:beta})
    h=[{zero:Q(1)}]+[{zero:Q(2,128),v:Q(s,128)} for v in coord for s in (-1,1)]
    count=gram(h,weight)
    # Independent construction on the basis 1,x_1,x_2,x_3,x_4.
    raw=gram([{v:Q(1)} for v in [zero]+coord],weight)
    diag=[1+16*beta]+[beta]*4
    direct=[[x*diag[i] for x in row] for i,row in enumerate(raw)]
    check(all(x>0 for row in count for x in row),"nonnegative gram factors")
    for t in (1,2,3,4,7,8):
        check(trace(power(count,t))==trace(power(direct,t)),"SU(2) Haar trace")
    # A deliberately wrong gauge projection on the pinned column would
    # erase the three independent spatial vector modes.
    reduced=[r[:2] for r in direct[:2]]
    check(trace(power(reduced,4))<trace(power(count,4)),"pinned gauge negative control")
    original=count
    # Same eight-step physical circumference, first at unit wall spacing
    # and then at two steps per wall. Only the latter is used to certify.
    def tilt(A):
        return max((max(a/b for a,b in zip(x,y,strict=True))/
                    min(a/b for a,b in zip(x,y,strict=True))-1)/4
                   for x,y in product(A,repeat=2))
    c1=tilt(original)
    count=power(original,2)
    c=Q(0)
    for x,y in product(count,repeat=2):
        ratios=[a/b for a,b in zip(x,y,strict=True)]
        # tanh(log(R)/4) <= (R-1)/4, for the ratio range R.
        c=max(c,(max(ratios)/min(ratios)-1)/4)
    check(0<c<Q(1,2),"one-neighbor comparison")
    # Verify against every pair with just the first neighbor changed.
    sq=power(count,2)
    bridge={(i,j):[count[i][k]*count[k][j]/sq[i][j] for k in range(9)]
            for i,j in product(range(9),repeat=2)}
    actual=max(tv(bridge[i,j],bridge[k,j]) for i,k,j in product(range(9),repeat=3))
    check(0<actual<=c,"tilt comparison")
    degree=1
    # Exact first omitted factorial-moment bound, without the coarse 2^-2.
    error=8*((17*beta)**2/2+4*(2*beta)**2/2)
    unit_bound=2*c1**4/(1-4*c1*c1+2*c1**4)+error
    check(unit_bound>Q(1,32768),"first tilt estimate should be inconclusive")
    bound=2*c*c/(1-2*c*c)+error
    check(bound<Q(1,32768),"finite conditional rank bound")
    return {"beta":str(beta),"degree":degree,"letters_per_link":len(h),
            "trace_power_8_without_common_exponent":str(trace(power(count,4))),
            "one_step_tilt_upper_inconclusive":str(unit_bound),
            "used_wall_spacing_in_steps":2,
            "one_neighbor_TV_max":str(actual),"one_neighbor_bound":str(c),
            "count_loss_bound":str(error),"total_tail_upper":str(bound),
            "rounded_tail_upper":float(bound)}

def cauchy_filter():
    # Unit energy is log 2. Low levels 0 and 2 create a spurious small
    # positive transition, levels 4 and 5 create a distinct negative term.
    P,w,s,h=24,1,1,1
    E=[0,2,4,5,8]
    n=len(E)
    z=[Q(1,2**v) for v in E]
    Z=sum(v**P for v in z)
    r=Q(1,8)
    # b=(7/2)log 2 is a tail rate, b'=3 log 2.
    check(sum(v**(P//2) for v in z[2:])<=Q(1,2**(7*P//4)),"heat tail")
    def polynomial_mul(A,B):
        C=[Q(0)]*(len(A)+len(B)-1)
        for i,x in enumerate(A):
            for j,y in enumerate(B): C[i+j]+=x*y
        return C
    Q0=[-z[1],Q(1)]
    base=[r,-1-r,Q(1)]
    coeff=polynomial_mul(polynomial_mul(Q0,Q0),base)
    negative_examples=0
    negative_filtered=0
    for i0,j0 in product(range(n),repeat=2):
        B=[[Q(i==i0 and j==j0) for i in range(n)] for j in range(n)]
        H=mul(list(zip(*B)),B)
        M=sum(mul(H,H)[i][i]*z[i]**(P-4*w) for i in range(n))/Z
        def C(t):
            return sum(B[j][i]**2*z[i]**(P-2*w-t)*z[j]**t
                         for i,j in product(range(n),repeat=2))/Z
        basic=sum(v*C(s+k*h) for k,v in enumerate(base))
        left=sum(v*C(s+k*h) for k,v in enumerate(coeff))
        x=z[j0]/z[i0]
        check(left==C(s)*(x-z[1])**2*(1-x)*(r-x),"polynomial expansion")
        if basic<0: negative_examples+=1
        if i0<2 and j0<2 and i0<j0:
            check(left==0 and basic<0,"low split not removed")
        if left<0:
            negative_filtered+=1
            sqbound=M*(2*Q(1,2**((P-2*s)//2))+Q(1,2**(7*(P-2*s)//2)))
            check(left**2<=sqbound,"negative tail too large")
    check(0<negative_filtered<negative_examples,"must retain a negative high transition")
    return [n*n,negative_examples,negative_filtered]

def interpolation():
    rng=[Q(0),Q(1,10),Q(1,3),Q(1,2),Q(2,3),Q(3,4),Q(1),Q(1)]
    cases=0
    for r in range(2,9):
        for t in (r,3*r,6*(r-1)):
            nodes=sorted(set(rng[:r]))
            poly=[Q(0)]*len(nodes)
            for a in nodes:
                out=[Q(1)]
                for b in nodes:
                    if b==a:continue
                    ext=[Q(0)]*(len(out)+1)
                    for j,c in enumerate(out):
                        ext[j]-=b*c/(a-b)
                        ext[j+1]+=c/(a-b)
                    out=ext
                for j,c in enumerate(out): poly[j]+=c*a**t
            check(all(sum(a*z**k for k,a in enumerate(poly))==z**t for z in nodes),"interpolation")
            check(sum(abs(p) for p in poly)<=3**(6*r),"coefficient bound")
            cases+=1
    return cases

def cycles():
    weights=[Q(67,100),Q(13,100),Q(1,10),Q(1,20),Q(1,20)]
    count=0
    for g in range(1,6):
        r=g+1
        def prob(ns):
            return sum(prod(ns[j] for j in p) for p in permutations(range(len(ns)),r))
        for k in (1,4,8,32):
            pk=[a**k for a in weights]
            pk=[a/sum(pk) for a in pk]
            D=prob(pk)
            power_sums=[sum(a**i for a in pk) for i in range(r+1)]
            signed=0
            for pi in permutations(range(r)):
                unused=set(range(r))
                value=1
                while unused:
                    j=unused.pop()
                    size=1
                    while pi[j] in unused:
                        j=pi[j];unused.remove(j);size+=1
                    value*=(-1)**(size-1)*power_sums[size]
                signed+=value
            check(D==signed,"cycle determinant")
            S=sum(pk[g:])
            check(S**g<=D<=r*S,"distinct draw bounds")
            if D<=Q(1,(2*g)**g):
                cold=[a*a/sum(x*x for x in pk) for a in pk]
                check(prob(cold)<=(4*g)**r * D*D,"doubling")
            count+=1
    return count

if __name__=="__main__":
    result={"arithmetic":"rational except the displayed decimal renderings",
            "two_state_profiles":exact_profiles(),"four_letter_bridges":four_letters(),
            "pinned_SU2_Wilson_column":su2_wilson(),"filtered_sign":cauchy_filter(),
            "interpolation":interpolation(),"cycles":cycles()}
    print(json.dumps(result,indent=2,sort_keys=True))
