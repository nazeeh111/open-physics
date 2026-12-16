"""Exact checks for finite observations and reflection-positive spectral edges.

Run in standard Python 3 with assertions enabled.
"""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random


def laws(k,delta=F(1,64)):
    x = [delta*i/(k+1) for i in range(1,k+1)]
    t = F(1,2)
    weights = [prod((t-z)/(y-z) for z in x if z!=y) for y in x]
    eps = 1/(2*k*max(map(abs,weights)))
    small = {y:F(1,k) for y in x}
    large = {y:small[y]-eps*w for y,w in zip(x,weights)}
    large[t]=eps
    assert min(large.values())>0
    return small,large,eps*prod(t-z for z in x)


def matching():
    cases=0
    for k in (2,4,6,10,26,50,74):
        p,q,difference=laws(k)
        for j in range(k+1):
            a=sum(v*t**j for t,v in p.items())
            b=sum(v*t**j for t,v in q.items())
            assert b-a==(difference if j==k else 0)
            cases+=1
        assert difference>0
    print(f"Positive interpolating laws: {cases} exact moment identities")


def model(k,slow):
    low,high,delta=laws(k)
    # Finite version with two distinct sign eigenvalues.
    if slow:
        pi={(n,s):p/2 for n,p in enumerate((F(2,3),F(1,3)),1) for s in (-1,1)}
        rates={h:F(1,2**h[0]) for h in pi}
    else:
        pi={(0,-1):F(1)}
        rates={(0,-1):F(1)}
    mean=sum(pi[h]*rates[h] for h in pi)
    labels={h:(high if h[1]>0 else low) for h in pi}
    pair={(h,y):p*v for h,p in pi.items() for y,v in labels[h].items()}
    def trans(h,j):
        return (1-rates[h])*(h==j)+rates[h]*rates[j]*pi[j]/mean
    for h in pi:
        assert sum(trans(h,j) for j in pi)==1
        for j in pi:
            assert trans(h,j)>0
            assert pi[h]*trans(h,j)==pi[j]*trans(j,h)
    def evolve(row):
        by_label={h:sum(row[h,y] for y in labels[h]) for h in pi}
        updated={j:sum(p*trans(h,j) for h,p in by_label.items()) for j in pi}
        return {(j,y):(row[j,y]+updated[j]*labels[j][y])/2 for j,y in row}
    assert evolve(pair)==pair
    for n in (1,2):
        test={(h,y):v*h[1]*(h[0]==n) for (h,y),v in pair.items()}
        assert evolve(test)=={a:v*(1-F(1,2**(n+1))) for a,v in test.items()}

    def expectation(times,word,label=0):
        row={a:v*(1 if label==0 else a[0][1]*(a[0][0]==label)) for a,v in pair.items()}
        prev=0
        for t,w in zip(times,word):
            for _ in range(t-prev):
                row=evolve(row)
            row={a:v*(a[1] if w else 1-a[1]) for a,v in row.items()}
            prev=t
        return sum(row.values())
    return expectation,delta


def sign_moment(times):
    # Independent direct expansion of the finite path law of a sign chain.
    if not times:
        return F(1)
    f={(-1,0):F(1,2),(1,0):F(1,2)}
    for t in range(times[0]-1,times[-1]+2):
        g={}
        for (x,stored),w in f.items():
            if t+1 in times:
                stored=x
            if t-1 in times:
                w*=x-stored
                stored=0
            for y in (-1,1):
                g[y,stored]=g.get((y,stored),F(0))+w*F(1+2*(x==y),4)
        f=g
    return sum(f.values())


def hidden_products():
    k=4
    compare,_=model(k,False)
    slow,delta=model(k,True)
    positive=0
    for degree in range(1,k):
        for delays in product((1,4),repeat=degree-1):
            times=[2]
            for d in delays:
                times.append(times[-1]+d)
            for word in product((0,1),repeat=degree):
                assert compare(times,word)==slow(times,word)
                assert slow(times,word,1)==0
                positive+=1
    # Full row expansion, all assignments on the two spatial lines.
    sites=[2+4*j for j in range(k)]
    for n in (1,2):
        overlap=F(0)
        val=F(0)
        for mask in product((False,True),repeat=k):
            left=[t for f,t in zip(mask,sites) if f]
            right=[t for f,t in zip(mask,sites) if not f]
            sign=sign_moment(left)*sign_moment(right)*(-1)**len(right)
            if sign==0:
                assert len(left)%2
                continue
            val+=sign*slow(left,[1]*len(left))*slow(right,[1]*len(right))
            term=sign*slow(left,[1]*len(left),n)*slow(right,[1]*len(right))
            if len(left)<k:
                assert term==0
            overlap+=term
        pi=F(2,3) if n==1 else F(1,3)
        lam=1-F(1,2**(n+1))
        predicted=pi/2*lam**2*F(1,2)**(4*(k-1))*delta*F(-9,64)**(k//2)
        assert overlap==predicted>0
        assert val>0
    print(f"{positive} finite hidden emission patterns and two higher-order visible overlaps passed")


def dirichlet():
    rng=Random(873)
    pi=[F(2**(-i)) for i in range(1,10)]
    total=sum(pi)
    pi=[p/total for p in pi]
    r=[F(1,2**i) for i in range(1,10)]
    mean=sum(p*t for p,t in zip(pi,r))
    for _ in range(100):
        f=[F(rng.randrange(-5,8)) for p in pi]
        m=sum(p*x for p,x in zip(pi,f))
        f=[x-m for x in f]
        weighted=sum(p*t*x for p,t,x in zip(pi,r,f))/mean
        qf=[x-t*(x-weighted)/2 for t,x in zip(r,f)]
        energy=sum(p*x*(x-y) for p,x,y in zip(pi,f,qf))
        assert energy == sum(p*t*(x-weighted)**2/2 for p,t,x in zip(pi,r,f))
        variance=sum(p*x*x for p,x in zip(pi,f))
        for u in r:
            assert variance <= 2*energy/u+4*max(map(abs,f))**2*sum(p for p,t in zip(pi,r) if t<u)
    print("900 weak Poincare estimates passed")


def extremal():
    # Full indicator of all |J|=8. Signs are freshly checked by
    # summing over the admissible increments on the two time lines.
    for k in range(2,7):
        sites = [2+4*a for a in range(k)]
        compare,_=model(k,False)
        other,delta=model(k,True)
        p=compare(sites,[1]*k)
        q=other(sites,[1]*k)
        assert q-p == F(1,2)**(4*(k-1))*delta/2
        for n in (1,2):
            pj=F(2,3) if n==1 else F(1,3)
            lam=1-F(1,2**(n+1))
            assert other(sites,[1]*k,n)==pj*lam**2*F(1,2)**(4*(k-1))*delta/2
        sign=F(0)
        for sequence in product((1,-1),repeat=k):
            # Opposite temporal lines need opposite differences.
            line=F(1,2)
            for i,d in enumerate(sequence):
                if i:
                    # Two-step probability for previous end d_old to next start -d.
                    line *= (1-F(d*sequence[i-1],4))/2
                line *= F(3,8)
            sign+=line**2 * F(3,16)**(2*k)
        assert sign==2*F(3,16)**(2*k+2)*(F(9,64)*F(34,64))**(k-1)
        mu=other([2],[1])
        assert sign*mu**(2*k)*q*q > sign*mu**(2*k)*p*p>0
    print("Five extremal indicator tests passed, including odd and even first differing orders")


def quantiles():
    # Discrete probability laws with repetitions at many neighboring dyadic quantiles.
    # The support here is finite, so merge the final infinite block explicitly.
    rng=Random(151)
    cases=0
    for trial in range(20):
        support=[F(3,4)+F(i,40) for i in range(8)]
        a=[rng.randint(1,1200) for x in support]
        mass=[F(i,sum(a)) for i in a]
        cdf=[sum(mass[:j+1]) for j in range(len(a))]
        atom={}
        for j in range(1,40):
            q=next(x for x,p in zip(support,cdf) if p>=1-F(1,2**j))
            atom[q]=atom.get(q,F(0))+F(1,2**j)
            if q==support[-1]:
                atom[q]+=F(1,2**j)
                break
        assert sum(atom.values())==1
        for q,w in atom.items():
            assert sum(v for y,v in atom.items() if y>=q)<=2*w
        for l in range(25):
            exact=sum(v*x**l for v,x in zip(mass,support))
            approx=sum(v*x**l for x,v in atom.items())
            assert approx/2 <= exact <= approx
            cases+=1
    print(f"{cases} finite grouped-quantile estimates passed")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    matching()
    hidden_products()
    dirichlet()
    extremal()
    quantiles()
