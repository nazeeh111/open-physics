"""Integer and rational checks of the nested-grid proof on concrete graphs.

Q8 acts by exact multiplication of signed quaternion units.  The generated
fields are flat but contain noncommuting gauge transformations.  The
recursion controls use arbitrary integer plaquette costs and chamber
profiles, so the nonlinear estimates are tested separately from flatness.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(14142135)


def pair(a,b):
    if a<0:
        return -pair(-a,b)
    if b<0:
        return -pair(a,-b)
    return ((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))[a-1][b-1]


def inv(a):
    return a if abs(a)==1 else -a


def mul(*values):
    v=1
    for y in values:
        v=pair(v,y)
    return v


def plus(x,i,m,n):
    return x[:i]+((x[i]+m)%n,)+x[i+1:]


def descendants(n,d):
    # U_e=g_x A_e g_y^{-1}.  The gauge is pinned at the common root.
    vertices=list(product(range(n),repeat=d))
    o=rng.choice(vertices)
    g={x:rng.choice((-4,-3,-2,-1,1,2,3,4)) for x in vertices}
    g[o]=1
    hol=[(2,-2,-1,2,1)[i%5] for i in range(d)]
    link={}
    for x,i in product(vertices,range(d)):
        a=hol[i] if x[i]==n-1 else 1
        u=mul(g[x],a,inv(g[plus(x,i,1,n)]))
        link[x,i]=(u,a)
    grid={o:1}
    total=wrong=repeat=0
    u=n//2
    while u:
        old=grid
        grid={}
        for x in vertices:
            if any((x[i]-o[i])%u for i in range(d)):
                continue
            active=[i for i in range(d) if (x[i]-o[i])%(2*u)]
            positions=[]
            for ways in product((-1,1),repeat=len(active)):
                y=x
                U=A=1
                for i,sign in zip(active,ways):
                    for _ in range(u):
                        z=plus(y,i,sign,n)
                        v,a=link[y if sign==1 else z,i]
                        U=mul(U,v if sign==1 else inv(v))
                        A=mul(A,a if sign==1 else inv(a))
                        y=z
                positions.append(y)
                assert mul(U,old[y],inv(A))==g[x]
                wrong+=mul(U,inv(A),old[y])!=g[x]
                total+=1
            repeat+=len(positions)-len(set(positions))
            grid[x]=g[x]
        u//=2
    assert grid==g and repeat>0
    return total,wrong,repeat


def padding():
    total=0
    for n in range(2,37):
        h=1<<(n-1).bit_length()
        width=[2]*(h-n)+[1]*(2*n-h)
        rng.shuffle(width)
        reps=[sum(width[:i]) for i in range(n)]
        old=[rng.choice((-4,-3,-2,-1,1,2,3,4)) for _ in range(n)]
        new=[a for size,U in zip(width,old) for a in [1]*(size-1)+[U]]
        assert len(new)==h
        for i,x in enumerate(reps):
            assert mul(*new[x:x+width[i]])==old[i]
            assert (h-1 in range(x,x+width[i]))==(i==n-1)
            total+=1
    return total


def scale_sums():
    # Every parent grid vertex appears with the exact multiplicity
    # needed in the x,theta product norm. Check on nonconstant input.
    count=0
    for n,d in ((4,2),(8,2),(4,3),(4,4),(2,5)):
        vertices=list(product(range(n),repeat=d))
        f={x:rng.randint(1,6) for x in vertices}
        u=n
        while u:
            for shift in (-1,0,2):
                total=0
                for theta in vertices:
                    grid=list(product(*(range(t%u,n,u) for t in theta)))
                    total+=u**d*sum(f[plus(y,0,shift*u,n)]**d for y in grid)
                assert total==n**d*sum(v**d for v in f.values())
                count+=1
            u//=2
    return count


def nonlinear():
    # Exact dyadic estimates after rescaling the quadratic coefficient.
    steps=losses=0
    def bar(t):
        return t+8*t*t
    for _ in range(45):
        initial=x=F(rng.randint(10,100),1000)
        bound=bar(initial)
        for j in range(32):
            excess=F(rng.randint(0,100),10**5)
            q=x/2+x*x+excess
            y=F(q.numerator*10**9//q.denominator,10**9)
            assert 0<=x<=F(1,10)
            assert bar(x)/2-bar(x/2+x*x)==x*x*(1-8*x-8*x*x)
            assert bar(y)<=bar(x)/2+3*excess
            bound=bound/2+3*excess
            assert y<=bar(y)<=bound
            losses+=y>x/2+excess
            steps+=1
            x=y
    assert losses
    return steps,losses


def flat_frequencies():
    # Exact integer wedge identity over Gaussian integer pairs.
    def cstar(z):
        return int(z.real)**2+int(z.imag)**2
    count=bad=0
    for d in range(2,9):
        for _ in range(30):
            a=[complex(rng.randint(-5,5),rng.randint(-5,5)) for _ in range(d)]
            v=[complex(rng.randint(-5,5),rng.randint(-5,5)) for _ in range(d)]
            wedge=sum(cstar(a[i]*v[j]-a[j]*v[i]) for j in range(d) for i in range(j))
            rhs=sum(map(cstar,a))*sum(map(cstar,v))
            # Sizes are below 2^20 throughout, within exact integer
            # arithmetic of each real and imaginary double component.
            assert wedge+cstar(sum(b.conjugate()*x for b,x in zip(a,v)))==rhs
            bad+=wedge+cstar(sum(b*x for b,x in zip(a,v)))!=rhs
            count+=1
    return count,bad


if __name__=="__main__":
    cases=[descendants(n,d) for n,d in ((2,2),(4,2),(4,3),(4,4),(4,5),(8,3))]
    total,wrong,repeat=map(sum,zip(*cases))
    assert wrong>0
    print("quaternion transports",total,"wrong-side failures",wrong,"parent coincidences",repeat)
    print("padded links",padding(),"averaging identities",scale_sums())
    print("nonlinear steps and rejected exact-halving shortcuts",*nonlinear())
    print("wedge identities and rejected unconjugated tests",*flat_frequencies())
