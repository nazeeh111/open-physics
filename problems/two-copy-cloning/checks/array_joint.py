#!/usr/bin/env python3
"""Check the rank-two argument for vanishing incompatible entries.

Adapted from an independent Codex review. Use python3 -IBu array_joint.py.
Includes a separate exact evaluation of the zero-disagreement witness.

Maps are isometries on the two input ranges, so can be extended to
orthogonal maps on their respective output spaces. Y is normalized by
dividing the quadratic statistics by its Hilbert-Schmidt norm squared.
All checks are exact. No symbolic algebra system or other verifier is loaded.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from itertools import product, combinations
from collections import Counter, defaultdict
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O or -OO")
G=range(4)
s=Q(648,125)
r=s-1
gamma=4/r
assert (4+s)/16 == Q(574,1000) and 1+4*gamma<s
def ch(a,b):
    return -1 if a and b and a!=b else 1
def sign(a,b):
    return ch(a[0],b[0])*a[1]*b[1]

def scalar():
    # Interpolation on 7 nodes suffices because all univariate polynomials
    # being compared have degree <=6 after symbolic denominator clearing.
    # The polynomial in z has degree <=4 and in x has degree <=3.
    for x in [Q(i,6) for i in range(7)]:
        A=1+3*x*x
        C=3*x+x**3
        assert A*A-C*C==(1-x*x)**3
        assert A+C==(1+x)**3
        for z in [Q(i,4) for i in range(5)]:
            assert (A*(1+z*z)-2*C*z)-(1-z*z)**2==(z-x)**2*(3-2*x*z-z*z)
        f=210886-1781250*x+4162908*x*x-593750*x**3-1765125*x**4+588375*x**6
        assert f==588375*(r*A-(1-x*x)**3-gamma*(Q(19,10)*A+Q(19,18)*(1+x)**3))
        g=907920323-368522000*x-423630000*x*x+75312000*x**3+150624000*x**4
        assert 4096*f==39839879+83971146*(4*x-1)+g*(4*x-1)**2
    lo=907920323-368522000-423630000
    assert lo==115768323
    gap=(39839879-Q(83971146**2,4*lo))/(4096*588375*4)
    assert gap>Q(255,100000)
    print('7.2 exact identities passed, certified lower margin for (scalarline) =', gap)
    # Independent scan of the raw bound. Parameterize p=sin^2(theta),
    # q=sin^2(phi) by rational tangents of half-angles. Round t upwards.
    def cs(v):
        return ((1-v*v)/(1+v*v),2*v/(1+v*v))
    grid=[cs(Q(i,80)) for i in range(81)]
    worst=(r,None,None)
    for i,(cp,sp) in enumerate(grid):
        for cq,sq in grid[:i]:
            p,q=sp*sp,sq*sq
            t2=(1+cp*cq+sp*sq)/2
            scale=10**12
            t=Q(isqrt(int(t2*scale**2))+1,scale)
            assert t*t>=t2
            slack=r-((p-q)**2/p+gamma*(1+t)**2)
            assert slack>=gap
            worst=min(worst,(slack,p,q))
    print('7.2 direct scan, 3240 strict p>q cases, observed minimum slack >=',worst[0])

def graph():
    # Exhaust the possible oriented support graphs, including supports
    # with both signs. Incompatibility edges identify the left lines and
    # transported-right perpendiculars in each nontrivial component.
    labels=list(product(G,[1,-1]))
    sets=[frozenset(c) for k in range(1,9) for c in combinations(labels,k)]
    classes=Counter()
    for A,B in product(sets,repeat=2):
        edges={(a,b) for a in A for b in B if sign(a,b)<0}
        left0=A-{a for a,b in edges}
        right0=B-{b for a,b in edges}
        if left0 and right0:
            typ=None
            for (k0,t0),(l0,u0) in product(left0,right0):
                assert all(t==t0*ch(k^k0,l0) for k,t in A)
                assert all(u==u0*ch(k0,l^l0) for l,u in B)
                assert all(sign(a,b)==ch(a[0]^k0,b[0]^l0) for a in A for b in B)
                # Check translation of the signs of R and of the
                # setting selected by each of the two endpoint means.
                for (k,t),(l,u),i,j in product(A,B,G,G):
                    I,J,K,L=i^l0,j^k0,k^k0,l^l0
                    assert (I^L,J^K,I==L,J==K)==(i^l,j^k,i==l,j==k)
                common={k^k0 for k,t in A}&{l^l0 for l,u in B}
                assert 0 in common
                assert typ in (None,len(common)-1)
                typ=len(common)-1
            classes['central '+str(typ)]+=1
            continue
        # Count non-isolated connected components.
        todo=set(edges)
        components=[]
        while todo:
            a,b=todo.pop()
            X,Y={a},{b}
            while True:
                crossed={(a,b) for a,b in todo if a in X or b in Y}
                if not crossed: break
                X.update(a for a,b in crossed)
                Y.update(b for a,b in crossed)
                todo-=crossed
            components.append((X,Y))
        n=len(components)
        if n>=4:
            assert n==len(A)==len(B)==len(edges)==4
            assert len({a[0] for a in A})==len({b[0] for b in B})==4
            assert all(len(X)==len(Y)==1 for X,Y in components)
        classes['no central pair, '+str(n)+' component(s)']+=1
    assert sum(classes.values())==65025 and classes['no central pair, 4 component(s)']>0
    print('7.1,7.4 all ordered support pairs classified',dict(sorted(classes.items())))

def T(A): return tuple(zip(*A,strict=True))
def dot(a,b): return sum(x*y for x,y in zip(a,b,strict=True))
def mm(A,B): return tuple(tuple(dot(a,b) for b in T(B)) for a in A)
def col(A,x): return tuple(dot(a,x) for a in A)
def scale(c,A): return tuple(tuple(c*x for x in a) for a in A)
def add(A,B): return tuple(tuple(x+y for x,y in zip(a,b,strict=True)) for a,b in zip(A,B,strict=True))
def sub(A,B): return add(A,scale(-1,B))
def sq(A): return sum(dot(a,a) for a in A)
def det(A): return A[0][0]*A[1][1]-A[1][0]*A[0][1]
def inv(A):
    (a,b),(c,d)=A
    return scale(Q(1,det(A)),((d,-b),(-c,a)))
def outer(h,l): return tuple(tuple(x*y for y in l) for x in h)
def diag(a,b): return ((a,0),(0,b))
def psd(A): return A[0][0]>=0 and A[1][1]>=0 and A[0][1]==A[1][0] and det(A)>=0
def mean(blocks):
    total=scale(0,blocks[0])
    for block in blocks: total=add(total,block)
    return scale(Q(1,len(blocks)),total)
def effect(U): return mm(T(U),U)
I=diag(1,1)
e0,e1=I
def lemma():
    rng=Random(321)
    def random_col():
        a,b=rng.randint(-12,12),rng.randint(-12,12)
        d=max(1,isqrt(a*a+b*b)+(a*a+b*b!=isqrt(a*a+b*b)**2))
        return (Q(a,d),Q(b,d))
    def check(M,N,Z):
        D=mm(mm(T(M),Z),N)
        assert all(d==0 for i,row in enumerate(D) for j,d in enumerate(row) if i!=j)
        assert all(dot(c,c)<=1 for c in (*T(M),*T(N)))
        lhs=sq(mm(M,D)); rhs=sq(mm(D,T(N)))
        assert min(sq(D)-lhs,sq(D)-rhs,sq(Z)-3*sq(D)+lhs+rhs,sq(Z)-sq(D))>=0
    count=0
    for i in range(500):
        M,N=T((random_col(),random_col())),T((random_col(),random_col()))
        if not det(M)*det(N): continue
        D=diag(rng.randint(-10,10),rng.randint(-10,10))
        Z=mm(mm(inv(T(M)),D),inv(N))
        check(M,N,Z)
        count+=1
    check(I,I,diag(2,3))
    check(T((e0,e1,e1)),T((e0,e1,e1)),diag(-1,0))
    check(T((e0,e1,(0,0))),T((e0,e1,(0,0))),diag(-1,2))
    check(((1,0),(0,1),(0,0)),I,((1,0),(0,-2),(3,-1)))
    # Counterexample when diagonality is dropped.
    assert sq(mm(mm(T(((1,1),)),((1,),)),((1,1),)))==4>1
    print('7.3 diagonal norm bound,',count,'invertible pairs + 4 singular/rectangular/equality cases, negative control passed')


def aggregate(U): return tuple(line for a in U for line in mean(U[a]))
def score(stat,trial=s,penalty=False):
    R,M,N,D=stat
    return R+8*(M+N)/(trial-1)-(8*D/(trial*trial-1) if penalty else 0)
def direct(A,B,Y,u=1,v=1):
    # u and v let scaled isometries be represented rationally.
    for U,c in ((A,u),(B,v)):
        dim=len(next(iter(U.values()))[0][0])
        for i in G:
            W=tuple(line for a in U for line in U[a][i])
            assert effect(W)==tuple(tuple(c*int(i==j) for i in range(dim)) for j in range(dim))
    denom=sq(Y)*u*v
    assert denom>0
    R=M=N=D=Q(0)
    mass=[[0]*4 for i in G]
    for a,b in product(A,B):
        k,l=a[0],b[0]
        Z=[[mm(mm(A[a][i],Y),T(B[b][j])) for j in G] for i in G]
        for i,j in product(G,G):
            w=sq(Z[i][j])
            assert sign(a,b)>0 or w==0,('incompatible',a,b,i,j)
            R+=sign(a,b)*ch(i^l,j^k)*w
            mass[i][j]+=w
        X=mean([Z[i][k] for i in G])
        W=mean(Z[l])
        M+=sq(X)
        N+=sq(W)
        D+=sq(sub(X,W))
    assert all(mass[i][j]==denom for i,j in product(G,G))
    assert M==v*sq(mm(aggregate(A),Y)) and N==u*sq(mm(Y,T(aggregate(B))))
    stat=(R/(4*denom),M/denom,N/denom,D/denom)
    assert score(stat,penalty=True)<=score(stat)<=s
    return stat

def lift(v,z,threshold):
    # Direct exact witness with another rational half-angle.
    # The label signs already give the appropriate complementary pattern.
    t,e=(1-v*v)/(1+v*v),2*v/(1+v*v)
    d,f=t-e,t+e
    U=(((d,f),(f,-d)),((f,-d),(d,f)),((1,-1),(1,1)),((1,-1),(1,1)))
    V=(U[2],U[3],U[0],U[1])
    A={(0,-1):tuple((u[0],) for u in U),(1,1):tuple((u[1],) for u in U)}
    B={(2,-1):tuple((v[0],) for v in V),(3,-1):tuple((v[1],) for v in V)}
    stat=direct(A,B,diag(1,z),2,2)
    value=score(stat,threshold,True)
    assert value>threshold
    print('Original two-dimensional family, (v,z) =',v,z,'stats =',stat,'B =',value,'excess =',value-threshold,'game threshold >',(4+threshold)/16)

def left(i): return (i,1 if i else -1)
def right(j): return (j,-1 if j else 1)
def blocks(h,weights):
    return tuple(outer(w,h) for w in weights)
def spin(w,i):
    return tuple(((-1)**(i*k))*w[(i+k)%len(w)] for k in range(len(w)))
def grouped(A,B,Y,groups):
    full=direct(A,B,Y)
    reproduced=[Q(0)]*4
    total=0
    for h,group in groups:
        coords={a:tuple(tuple((dot(line,h),) for line in U) for U in A[a]) for a in group}
        c=sum(sq(coords[a][0]) for a in group)
        assert c>0 and all(sum(sq(coords[a][i]) for a in group)==c for i in G)
        Yp=mm((h,),Y)
        weight=c*sq(Yp)/sq(Y)
        total+=weight
        st=direct(coords,B,Yp,c)
        for i in G: reproduced[i]+=weight*st[i]
    assert total==1 and tuple(reproduced)==full

def short_groups():
    # Two groups, two labels per group. Weights vary within a group.
    pts=((Q(3,5),Q(4,5)),(0,1),(1,0),(Q(5,13),Q(12,13)))
    A={(k,t):blocks(e0 if t==1 else e1,[(w[k-2],) for w in pts]) for k,t in product([2,3],[1,-1])}
    B={(i,1):blocks(h,[(1,),(-1,),(-1,),(1,)]) for i,h in enumerate(I)}
    grouped(A,B,diag(3,4),[(h,[(2,t),(3,t)]) for h,t in zip(I,[1,-1])])
    # Three genuine projectors, not pairwise commuting.
    H=(e0,(Q(3,5),Q(4,5)),(Q(3,5),Q(-4,5)))
    U=((Q(1,2),Q(1,4),Q(1,4),Q(1,4)),(Q(5,8),Q(5,8)),(Q(5,8),Q(5,8)))
    L=tuple((-Q(y,3),Q(x,4)) for x,y in H)
    A={left(i):blocks(h,[spin(U[i],p) for p in G]) for i,h in enumerate(H)}
    B={right(i):blocks(l,[tuple((5 if i==0 else 3)*c for c in spin(U[i],q)) for q in G]) for i,l in enumerate(L)}
    grouped(A,B,diag(3,4),[(h,[left(i)]) for i,h in enumerate(H)])
    print('7.1 direct joint and decomposed product statistics agree, two and three distinct lines')

def exact_sqrt(a):
    z=Q(isqrt(a.numerator),isqrt(a.denominator))
    assert z*z==a
    return z
def sqrt_mean_sq(row):
    return sum(exact_sqrt(x*y) for x,y in product(row,repeat=2))/16
def rational_vector(q):
    # A nonnegative rational as a sum of squared rational coordinates.
    result=[]
    n=q.numerator*q.denominator
    while n>0:
        t=isqrt(n)
        result.append(Q(t,q.denominator))
        n-=t*t
    assert dot(result,result)==q
    return result
def varied(h,qs):
    rows=list(map(rational_vector,qs))
    n=max(map(len,rows))
    return blocks(h,[spin(w+[0]*(n-len(w)),p) for p,w in enumerate(rows)])
def four_lines():
    # Unequal dependency coefficients and non-scalar Y.
    H=(e0,e1,(Q(3,5),Q(4,5)),(Q(5,13),Q(-12,13)))
    Y=diag(3,4)
    # Use non-normalized right vectors so that Y*l_i=J*h_i.
    L=tuple((-Q(y,3),Q(x,4)) for x,y in H)
    d=(70,224,-125,-169)
    for i,j in product(range(2),repeat=2):
        assert sum(t*h[i]*h[j] for t,h in zip(d,H))==0
    e=[[Q(c)-t*x for t,c in zip(d,(1,1,0,0))] for x in (0,Q(3,896),Q(3,896),0)]
    f=[[Q(c)-t*x for t,c in zip(d,(16,9,0,0))] for x in (Q(29,722),Q(29,722),0,0)]
    A={left(i):varied(h,[row[i] for row in e]) for i,h in enumerate(H)}
    B={right(i):varied(l,[row[i] for row in f]) for i,l in enumerate(L)}
    stat=direct(A,B,Y)
    M=[[Q(abs(d[i]*d[j])*det((H[i],H[j]))**2,sq(Y)) for j in G] for i in G]
    a=[[row[i]/abs(d[i]) for i in G] for row in e]
    b=[[row[j]/abs(d[j]) for j in G] for row in f]
    for i,j,p,q in product(G,repeat=4):
        cell=mm(mm(A[left(i)][p],Y),T(B[right(j)][q]))
        assert M[i][j]*a[p][i]*b[q][j]==Q(sq(cell),sq(Y))
    rebuilt=[[0]*4 for _ in G]
    R=M1=N1=weight=0
    for subset,m in [({0,3},M[0][2]),({0,2},M[0][3])]:
        for X in (subset,set(G)-subset):
            Z=set(G)-X
            sumsA={sum(row[i] for i in X) for row in a}
            sumsB={sum(row[j] for j in Z) for row in b}
            assert len(sumsA)==len(sumsB)==1
            P,W=sumsA.pop(),sumsB.pop()
            assert P>0 and W>0 and m>0
            w=m*P*W
            weight+=w
            R0=M0=N0=0
            for i,j in product(X,Z):
                assert sign(left(i),right(j))==1
                rebuilt[i][j]+=m
                R0+=sum(ch(p^j,q^i)*a[p][i]*b[q][j] for p,q in product(G,G))/(4*P*W)
                M0+=sqrt_mean_sq([row[i] for row in a])*b[i][j]/(P*W)
                N0+=sqrt_mean_sq([row[j] for row in b])*a[j][i]/(P*W)
            assert R0+2*gamma*(M0+N0)<=s
            R+=w*R0
            M1+=w*M0
            N1+=w*N0
    assert rebuilt==M and weight==1
    assert R==stat[0] and M1>stat[1] and N1>stat[2]
    print('7.1 four noncommuting lines, 256 cells, four rectangles with unequal weights, strict bounds for both bonuses')


def perp(h): return -h[1],h[0]
def central(H,weights):
    # For each h_k split its component between output labels k and 0,
    # directing the perpendicular component to 0 in a separate coordinate.
    assert dot(weights,weights)==1
    assert all(dot(h,h)==1 for h in H.values())
    amps=[(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(4,5),Q(3,5)),(1,0)]
    A={(0,1):[[] for _ in G]}
    for (k,h),w in zip(H.items(),weights,strict=True):
        A[k,1]=[]
        for i,(x,y) in enumerate(amps):
            A[k,1].append(outer((x*w,),h))
            A[0,1][i].extend(outer((w*y,),h)+outer((w,),perp(h)))
    return A

def merge(A,k):
    return {(0,1):[tuple(row for a,U in A.items() if a[0]!=k for row in U[i]) for i in G],(k,1):A[k,1]}
def translate(A,s,t,sgn):
    # Undo translation by s on this side's labels and t on its settings.
    return {(k^s,sgn*ch(k,t)):[U[i^t] for i in G] for (k,_),U in A.items()}

def test_case(A,B,Y,H=None,L=None):
    stat=direct(A,B,Y)
    assert direct(B,A,T(Y))==(stat[0],stat[2],stat[1],stat[3])
    # Nontrivial relabelling, including both signs.
    assert direct(translate(A,1,3,-1),translate(B,3,1,1),Y)==stat
    shared=sorted(({a[0] for a in A}&{b[0] for b in B})-{0})
    def diff(U,k):
        i,j=sorted({1,2,3}-{k})
        return sub(effect(U[k,1][i]),effect(U[k,1][j]))
    E,F={k:diff(A,k) for k in shared},{k:diff(B,k) for k in shared}
    tr=lambda W: W[0][0]+W[1][1]
    R=1+Q(sum(tr(mm(mm(mm(T(Y),E[k]),Y),F[k])) for k in shared),sq(Y))
    assert stat[0]==R
    if not shared: assert R==1
    elif len(shared)==1:
        merged=direct(merge(A,shared[0]),merge(B,shared[0]),Y)
        assert stat[:3]==merged[:3]
    else:
        def check(U,H,L,D,Y):
            S=sub(scale(r,I),scale(4*gamma,effect(aggregate(U))))
            assert psd(S) and det(S)>0
            total=0
            for k in shared:
                h=H[k]
                d=tr(D[k])
                assert d and D[k]==scale(d,outer(h,h))
                assert psd(sub(S,scale(d*d,outer(h,h))))
                assert d*d*dot(h,col(inv(S),h))<=1
                for j in shared:
                    c=dot(h,col(Y,L[j]))
                    if j!=k: assert c==0
                    else: total+=d*d*c*c
            bound=tr(mm(mm(T(Y),S),Y))
            assert total<=bound
            return Q(total,sq(Y)),Q(bound,sq(Y))
        a,b=check(A,H,L,E,Y)
        ap,bp=check(B,L,H,F,T(Y))
        assert R-1<=(a+ap)/2<=(b+bp)/2==r-2*gamma*(stat[1]+stat[2])
    print('7.4 shared =',len(shared),'R =',R,'B0 =',score(stat))

def universal():
    Y=diag(3,4)
    A=central({1:e0},[1])
    B=central({2:e1},[1])
    test_case(A,B,Y)
    # A has a full-rank shared label 1 and a private label 2.
    A[1,1]=[w+outer((Q(3,5),),e1) for w in A[1,1]]
    A[2,1]=[outer((Q(4,5),),e1)]*4
    A[0,1]=[w[:-1] for w in A[0,1]]
    B=central({1:e0},[1])
    assert all(det(effect(block))>0 for block in A[1,1])
    test_case(A,B,Y)
    H={1:e0,2:(Q(3,5),Q(4,5))}
    L={1:(Q(4,5),Q(3,5)),2:e1}
    Y=mm(mm(inv(tuple(H.values())),diag(5,7)),inv(T(tuple(L.values()))))
    A=central(H,[Q(3,5),Q(4,5)])
    B=central(L,[Q(5,13),Q(12,13)])
    test_case(A,B,Y,H,L)
    # Violating the off-diagonal zero hypothesis must be caught.
    try: direct(A,B,diag(3,4))
    except AssertionError as exc: assert exc.args[0][0]=='incompatible'
    else: raise AssertionError('Expected a forbidden nonzero joint block')
    H={k:e0 for k in [1,2,3]}
    L={k:e1 for k in [1,2,3]}
    A=central(H,[Q(1,3),Q(2,3),Q(2,3)])
    B=central(L,[Q(2,3),Q(2,3),Q(1,3)])
    test_case(A,B,diag(3,4),H,L)
    print('7.4 all shared counts, both orientations and translated frames passed, negative control passed')

def improved():
    # U0 stacks A,B. U1 stacks A,-B. Scale the two projections
    # onto the symmetric and antisymmetric subspaces by sqrt(2).
    a,b,z=Q(2,45),Q(18,25),Q(3,8)
    x,t=(1-a*a)/(1+a*a),2*a/(1+a*a)
    y,u=(1-b*b)/(1+b*b),2*b/(1+b*b)
    A=diag(x,y)
    B=((0,u),(t,0))
    I=diag(1,1)
    plus=add(A,B)
    minus=sub(A,B)
    U={(0,-1):(minus,plus,I,I),(1,1):(plus,minus,I,I)}
    V={(2,-1):(I,I,minus,plus),(3,-1):(I,I,plus,minus)}
    actual=direct(U,V,diag(1,z),2,2)
    R=1+2*z*(x*u+y*t)**2/(1+z*z)
    M=((1+x)**2+z*z*(1+y)**2)/(4*(1+z*z))
    assert actual==(R,M,M,0)
    assert R==Q(439061648812393,270657071865193)
    assert M==Q(250826995580625,270657071865193)
    trial=16*Q(5733955,10**7)-4
    excess=score(actual,trial,True)-trial
    assert excess==Q(70869154196496332567,17653303023201365082875000)>0
    print('Rank-two test including the penalty',actual,'excess',excess)

if __name__=='__main__':
    scalar()
    improved()
    lemma()
    lift(Q(21,80),Q(1,8),Q(257,50))
    lift(Q(1,4),Q(1,8),Q(257,50))
    lift(Q(1,7),Q(1,4),Q(129,25))
    lift(Q(3,23),Q(13,50),Q(516027,100000))
    short_groups()
    four_lines()
    universal()
    graph()
    print('PASS')
