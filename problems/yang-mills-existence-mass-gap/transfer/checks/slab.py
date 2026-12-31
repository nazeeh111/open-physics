"""Reproduce finite checks for investigations/slab.md. Standard Python 3 only.

These computations check examples and constants. They do not verify a uniform
weak-coupling estimate, a continuum model or a new formal theorem.
"""
from collections import defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, e, exp, factorial, log, sqrt
from random import Random


def brownian():
    bounds = [Q(0), Q(0), Q(1)]
    for n in range(3, 101):
        c = [i * (n-i) for i in range(n+1)]
        b = n * (n*n-1) // 6
        c0 = sum(x*x for x in c)
        c1 = sum(x*y for x, y in zip(c, c[1:]))
        assert sum(c) == c0 - c1 == b
        assert 5*c1 == b*(n*n-4)
        lag = [sum(x*y for x, y in zip(c, c[t:])) for t in range(1, n+1)]
        assert lag == sorted(lag, reverse=True)
        for i in range(1, n):
            row = sum(n*min(i,j)-i*j for j in range(1, n))
            assert 2*row == n*i*(n-i)
        bounds.append(2*sum(bounds)/(n-1-Q(n,2)))
        assert bounds[-1] == b
    # A numerical input to (10), not an assertion that these bounds hold
    # for a particular physical process.
    u3 = 2 / (2-Q(31,20))
    u4 = 2 * (1+u3) / (3-Q(17,10))
    assert u3 > 4 and u4 < 10 and 1+u3+u4 < 15
    gamma = 1-log((3+sqrt(8))/(1-e/4))/4
    assert gamma > 0.25
    print(f"Brownian identities j=3..100. Compensating example {u3=}, {u4=}. {gamma=:.6f}")


def dot(a, b, weights):
    return sum(w*x*y for w, x, y in zip(weights, a, b))


def project(points, weights, f, keep):
    key = [tuple(x[i] for i in keep) for x in points]
    denom, num = defaultdict(int), defaultdict(int)
    for c, v, w in zip(key, f, weights):
        denom[c] += w
        num[c] += w*v
    return [Q(num[c], denom[c]) for c in key]


def subtract(a, b):
    return [x-y for x,y in zip(a, b)]


def add(vectors):
    return [sum(xs) for xs in zip(*vectors)]


def ising():
    n = 8
    states = list(product([-1,1], repeat=n))
    for t in [2, 5, 11]:
        c = Q(t*t-1, 2*(t*t+1))
        for left, right in product([-1,1], repeat=2):
            pairs = list(product([-1,1], repeat=2))
            w = [t**((x==left)+(x==y)+(y==right)) for x,y in pairs]
            xt = [x for x,y in pairs]
            yt = [y for x,y in pairs]
            x = subtract(xt, project(pairs,w,xt,[]))
            y = subtract(yt, project(pairs,w,yt,[]))
            assert dot(x,y,w) > 0
            assert dot(x,y,w)**2 == c*c*dot(x,x,w)*dot(y,y,w)
        w = [t ** sum(x[i-1]==x[i] for i in range(n)) for x in states]
        d = 1-2*c
        for flag in [0,1]:
            f = [sum(x) if flag==0 else x[0]*x[2]-3*x[4]+x[0]*x[1]*x[4] for x in states]
            grad = [subtract(f,project(states,w,f,[j for j in range(n) if j!=i])) for i in range(n)]
            Hf = add(grad)
            E = dot(f,Hf,w)
            assert dot(Hf,Hf,w) >= d*E
            if flag==0:
                assert Hf == [d*v for v in f]
            # A_3 tests all two-site replacements.
            A = Q(0)
            for i in range(n):
                changes = subtract(f, project(states,w,f,[j for j in range(n) if (j-i)%n>1]))
                A += dot(changes,changes,w)
            assert (1-c)*A <= 2*E
            assert 4*E**2 <= A*(E+dot(Hf,Hf,w))
            centered = subtract(f, project(states,w,f,[]))
            o = project(states,w,centered,[i for i in range(n) if i%2==0])
            eo = project(states,w,o,[i for i in range(n) if i%2==1])
            assert (4+d)*dot(eo,eo,w) <= 4*dot(centered,centered,w)
    print("Exact saturated j=3 update gap, all endpoint pairs and both parity steps in three Ising rings.")


def masks():
    # Two square plaquettes in a Z/2 gauge system. The vertical links
    # are 0,1,2 and the remaining oriented edges are 3..6.
    points = list(product([-1,1], repeat=7))
    faces = [(x[0]*x[1]*x[3]*x[4], x[1]*x[2]*x[5]*x[6]) for x in points]
    weights = [(21 if u==1 else 20)*(21 if v==1 else 20) for u,v in faces]
    f = [u-2*v+u*v for u,v in faces]
    z = sum(weights)
    vals = {}
    for s in range(64):
        keep = [0]+[i+1 for i in range(6) if s>>i & 1]
        centered = subtract(f,project(points,weights,f,keep))
        vals[s] = dot(centered,centered,weights)/z
    for p in [Q(0),Q(1,8),Q(1,2),Q(71,72)]:
        prob = {s:p**s.bit_count()*(1-p)**(6-s.bit_count()) for s in vals}
        V = sum(vals[s]*prob[s] for s in vals)
        derivative = Q(0)
        for s in vals:
            r = s.bit_count()
            if r:
                derivative += vals[s]*r*p**(r-1)*(1-p)**(6-r)
            if r<6:
                derivative -= vals[s]*(6-r)*p**r*(1-p)**(5-r)
        drop = sum(prob[s]*(vals[s]-vals[s|(1<<i)]) for s in vals for i in range(6))
        assert drop == -(1-p)*derivative
        assert 0 <= drop <= Q(41,23)*V
        assert V**23 >= (1-p)**41*vals[0]**23
    print("All 64 masks of a two-plaquette Z/2 gauge field. Variance derivative and integrated bound hold exactly.")


def spin_trace():
    # A small decoder test. Sizes deliberately do not claim the asymptotic estimates.
    M, r, N = 97, 5, 2
    rng = Random(428739)
    generators = {}
    for i in range(1, r+1):
        p = list(range(M))
        rng.shuffle(p)
        inv = [0]*M
        for j,k in enumerate(p):
            inv[k] = j
        generators[i],generators[-i] = p,inv
    ways = defaultdict(int)
    for i,j in product(generators,repeat=2):
        for root in range(M):
            ways[root,generators[j][generators[i][root]]] += 1
    fixed = 0
    decoded = 0
    for plus in combinations(range(2*N),N):
        for labels in product(range(1,r+1), repeat=2*N):
            w = [i if j in plus else -i for j,i in enumerate(labels)]
            for root in range(M):
                middle = generators[w[1]][generators[w[0]][root]]
                if generators[w[3]][generators[w[2]][middle]] == root:
                    fixed += 1
                    decoded += ways[root,middle] == 1
    # Independent trace by two half-paths, reversing the latter.
    partial = defaultdict(int)
    for i,j in product(generators,repeat=2):
        for x in range(M):
            partial[x,generators[j][generators[i][x]],(i>0)+(j>0)] += 1
    assert fixed == sum(v*v for v in partial.values())
    assert decoded == sum(v*v for (x,y,_),v in partial.items() if ways[x,y]==1)
    assert 0 < decoded < fixed
    # Finite envelope sizes used asymptotically, in exact integers.
    for n in [16,32,64,128]:
        R = n**40
        D0 = 2*R
        size = D0**(n//4)
        assert size*4**n*n**19 < R**n
        assert n**23 * D0**(n//8) < size - 2*n
        assert n**3*(n**-19) <= 2*n**-16
    print(f"Enumerated balanced paths and reconciled trace. {fixed} closed, {decoded} uniquely decoded on two half-steps.")


def su2():
    # Wilson action on a single spatial four-link ring in two dimensions.
    # I_n(x)=sum_j (x/2)^(2j+n)/(j! (j+n)!) for positive integer n.
    with localcontext() as ctx:
        ctx.prec = 70
        for beta in [D(1)/10,D(2),D(15)]:
            def I(n):
                term = (beta/2)**n / D(factorial(n))
                total = term
                for j in range(1,150):
                    term *= (beta/2)**2 / (j*(n+j))
                    total += term
                return total
            lead = I(1)
            A = [(I(n)/lead)**4 for n in range(1,85)]
            assert A[0] == 1 and all(x>y>0 for x,y in zip(A,A[1:]))
            assert A[-1] < D('1e-150')
            N = 40
            Z = sum(x**N for x in A)
            def C(l):
                return sum(x**(N-l)*y**l+y**(N-l)*x**l for x,y in zip(A,A[1:])) / Z
            assert all(abs(C(i)-C(N-i))<D('1e-58') for i in range(1,N))
            assert all(C(i-1)+C(i+1)>=2*C(i) for i in range(1,N))
            x = A[1]
            for r in [x/2,(1+x)/2]:
                form = x*r+x**3-(1+r)*x*x
                assert abs(form-x*(1-x)*(r-x)) < D('1e-58')
                assert (form<0) == (x>r)
            print(f"SU(2) Wilson four-link spatial ring β={beta}, λ₁≈{x:.10g}, periodic C(7)≈{C(7):.10g}.")


def moment_twin():
    # Three exact finite observations, with a gapless tail of positive weights
    # 2^(1-j) on rates whose one-step exponentials are z=1-2^(-j), j>=2.
    z = [Q(1,4),Q(1,3),Q(1,2)]
    def tail(k):
        return sum((-1)**l*comb(k,l)*Q(2,2**(l+1)*(2**(l+1)-1)) for l in range(k+1))
    assert tail(0)==1
    eps = Q(1,10000)
    deltas = []
    for x in z:
        y,w = [t for t in z if t!=x]
        deltas.append(eps*(tail(2)-(y+w)*tail(1)+y*w)/((x-y)*(x-w)))
    assert min(Q(1,3)-d for d in deltas)>0
    def base(k):
        return sum(x**k for x in z)/3
    def twin(k):
        return sum((Q(1,3)-d)*x**k for x,d in zip(z,deltas))+eps*tail(k)
    assert all(base(k)==twin(k) for k in range(3))
    assert base(3)!=twin(3)
    poly = [Q(1)]
    for x in z:
        poly = [-x*v for v in poly]+[Q(0)]
        for j in range(len(poly)-1,0,-1):
            poly[j] -= poly[j-1]/x
    assert all(sum(v*x**i for i,v in enumerate(poly))==0 for x in z)
    r = Q(2,3)
    def form(C):
        return sum(v*w*(r*C(i+j+1)+C(i+j+3)-(1+r)*C(i+j+2))
                   for i,v in enumerate(poly) for j,w in enumerate(poly))
    assert form(base)==0 and form(twin)<0
    assert r*twin(0)+twin(2)-(1+r)*twin(1)>0
    print(f"Matched moments at 0,1,2 exactly. Raw polynomial test at s=h=1, r=2/3 gives 0 and {form(twin)}.")



def hidden_clock():
    def jitter(M):
        weights = {j: (M+1-abs(j))**2 for j in range(-M, M+1)}
        den = sum(weights.values())
        law = {j: Q(w,den) for j,w in weights.items()}
        assert sum(law.values())==1 and sum(j*p for j,p in law.items())==0
        assert sum((law.get(j-1,0)-p)**2/p for j,p in law.items()) <= Q(9*(2*M+1),den)
        assert law[M] == Q(1,den)
        return law

    for M in [1,2,5,8,13]:
        law = jitter(M)
        groups = defaultdict(list)
        for a,b,c in product(law,repeat=3):
            groups[a+b+c].append((law[a]*law[b]*law[c],a,b))
        variance = Q(0)
        for total, entries in groups.items():
            v = sum(p*(x-Q(total,3))**2 for p,x,y in entries)
            cv = sum(p*(x-Q(total,3))*(x+y-Q(2*total,3)) for p,x,y in entries)
            assert v == 2*cv
            variance += v/(4*M*M)
        assert variance == sum(j*j*p for j,p in law.items())/(6*M*M)
    law = jitter(512)
    assert abs(sum(j*j*p for j,p in law.items())/(6*512**2)-Q(1,60)) < Q(1,10000)

    D0, M, u = 20,2,Q(3,4)
    law = jitter(M)
    states = list(product([-1,1],repeat=2))
    def R(d,x,y):
        return (1+x*y*u**d)/2
    K = {}
    for i,x in enumerate(states):
        for j,y in enumerate(states):
            for v in [-1,0,1]:
                K[v,i,j] = sum(p*R(D0+t+v,x[0],y[0])*R(D0-t-v,x[1],y[1]) for t,p in law.items())
            exact = R(D0,x[0],y[0])*R(D0,x[1],y[1])
            assert Q(99,100)*exact < K[0,i,j] < Q(101,100)*exact
    c0 = u**D0/(1+u**(2*D0))
    assert (1+c0)*Q(101,99)**6<1+Q(1,4)
    for i,j in product(range(4),repeat=2):
        assert sum(K[1,i,k]*K[-1,k,j] for k in range(4)) == sum(K[0,i,k]*K[0,k,j] for k in range(4))

    # Two marked sites in an exact periodic two-state trace with opposite
    # arms separated at each end by fixed unmarked gaps.
    left, right = 11, 15
    N = left+right+2*D0*4
    Z = 1+u**N
    for move in [0,1]:
        norm = Q(0)
        raw = Q(0)
        projected = Q(0)
        for i,j,k,l,m in product(range(4),repeat=5):
            w = R(left,*states[i])*R(right,*states[m])*K[move,i,j]*K[0,j,k]*K[0,k,l]*K[-move,l,m]
            norm += w
            raw += w*states[i][0]*states[k][0]
            conditional = (sum(K[0,j,h]*states[h][0]*K[0,h,l] for h in range(4))
                           /sum(K[0,j,h]*K[0,h,l] for h in range(4)))
            projected += w*states[i][0]*conditional
        assert norm==Z
        def C(t):
            return (u**t+u**(N-t))/Z
        target = sum(p*q*C(2*D0+a+b+move) for a,p in law.items() for b,q in law.items())
        assert raw == projected == target*Z
    # Equal bounded readings on both sides of the deterministic bracket
    # do not justify dropping x>1. Directly check both ratio terms.
    n = 9
    D0 = 64
    N = 2000
    for x in [Q(19,20),Q(20,19)]:
        base = x**(-N) if x>1 else Q(1)
        def slope(t):
            return base*x**t*(x-1)
        def random_slope(j):
            return base*(x-1)*(sum(p*x**(D0+t) for t,p in law.items()))**j
        assert random_slope(n) <= slope((n+1)*D0) <= slope((n+3)*D0) <= random_slope(n+4)
        second = base*x**((n+1)*D0)*(1-x**D0)**2
        assert 0 <= second <= 2*D0*max(abs(random_slope(n)),abs(random_slope(n+4)))
    print("Exact paired-clock laws, shifted projection, Brownian calibration and deterministic-lag bracket passed.")



def four_step():
    # Check the new middle-versus-joint-neighbors test, including a
    # transfer passing it while failing the uniform three-step test.
    t = Q(1,100)
    T = [[Q(1),4*t/5],[4*t/5,t]]
    assert T[0][0]*T[1][1]>T[0][1]**2
    pairs=list(product(range(2),repeat=2))
    triples=list(product(range(2),repeat=3))
    c3 = []
    c4 = []
    for a,b in pairs:
        w = [T[a][x]*T[x][y]*T[y][b] for x,y in pairs]
        x,y = zip(*pairs)
        x = subtract(x,project(pairs,w,x,[]))
        y = subtract(y,project(pairs,w,y,[]))
        c3.append(dot(x,y,w)**2/(dot(x,x,w)*dot(y,y,w)))
        ww = [T[a][u]*T[u][z]*T[z][v]*T[v][b] for u,z,v in triples]
        z = [z for u,z,v in triples]
        z = subtract(z,project(triples,ww,z,[]))
        pred = project(triples,ww,z,[0,2])
        c4.append(dot(pred,pred,ww)/dot(z,z,ww))
    assert c3[-1]>Q(1,4) and max(c4)<Q(1,4)
    assert max(c3)==c3[-1]
    print("Exact squared correlations, three-step maximum", max(c3), "four-step maximum", max(c4))



def a4_patch():
    # Exact counts and path bounds. The power iteration gives rational
    # enclosures, no floating eigenvalue or positivity test is used.
    roots = [tuple(int(i==k)-int(j==k) for k in range(5))
             for i,j in product(range(5),repeat=2) if i!=j]
    origin=(0,)*5
    def shift(x,y):
        return tuple(a+b for a,b in zip(x,y))
    def length(x):
        return sum(map(abs,x))//2
    reach = {origin}
    shells=[]
    for s in range(1,4):
        reach.update({shift(x,y) for x in reach for y in roots})
        shells.append(sum(length(x)==s for x in reach))
    assert shells == [20,110,340]
    assert len(reach)-1 == 470
    assert 1+sum(length(x)**2-1 for x in reach if x!=origin)==3051

    # Every pair of plaquette variables based at different blocks is a root.
    for mu,nu in combinations(range(4),2):
        for m,n in product(range(2),repeat=2):
            x=(0,)*4
            y=tuple(m*int(i==mu) for i in range(4))
            z=tuple(n*int(i==nu) for i in range(4))
            for a,b in product([x,y,z],repeat=2):
                v=tuple(k-l for k,l in zip(a,b))
                assert (-sum(v),)+v in [origin]+roots

    for radius in [1,2]:
        patch={(-sum(p),)+p for p in product(range(-radius,radius+1),repeat=4)
               if abs(sum(p))<=radius}
        neighbors={x:[y for r in roots if (y:=shift(x,r)) in patch] for x in patch}
        w={x:1 for x in patch}
        for _ in range(100):
            w={x:w[x]+sum(w[y] for y in neighbors[x]) for x in patch}
        ratios=[Q(sum(w[y] for y in neighbors[x]),20*w[x]) for x in patch]
        assert 0<min(ratios)<=max(ratios)<1
        C=defaultdict(int)
        for x,y in product(patch,repeat=2):
            v=tuple(a-b for a,b in zip(x,y))
            C[v]+=w[x]*w[y]
        root_score = C[roots[0]]
        assert all(C[r]==root_score for r in roots)
        assert all(a<=root_score for v,a in C.items() if v!=origin)
        assert all(C[origin]-a <= length(v)**2*(C[origin]-root_score) for v,a in C.items())
        assert all(25*a<=24*C[origin] for v,a in C.items() if 2*max(map(abs,v))>=radius)
        assert min(ratios)<=Q(root_score,C[origin])<=max(ratios)
        assert max(ratios)-min(ratios)<Q(1,10**12)
        low=1-max(ratios)
        high=1-min(ratios)
        print(f"A4 radius {radius}, {len(patch)} vertices, θ≈{float(low):.12f}, exact enclosure width {float(high-low):.3g}.")

    # The embedded cube of half-width floor(R/4) supplies an explicit PF
    # lower bound. Test that the arithmetic constraints in (33) can be
    # satisfied independently of the unresolved Wilson inequality (32).
    for radius,B in [(128,1),(4096,3051)]:
        r=radius//4
        cosine_lower=1-Q(5,(2*r+2)**2)
        theta_upper=1-(8*cosine_lower+12*cosine_lower**2)/20
        trial_gamma=Q(1,100)
        assert 2*trial_gamma <= Q(1,25)-theta_upper
        assert trial_gamma*Q(9,10)>B*theta_upper


if __name__ == '__main__':
    brownian()
    ising()
    masks()
    spin_trace()
    su2()
    moment_twin()
    hidden_clock()
    four_step()
    a4_patch()
