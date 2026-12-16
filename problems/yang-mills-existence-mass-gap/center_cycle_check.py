"""Finite controls for relative center energies, process words and bounded fields.

All calculations are rational. The synthetic transfers test distinct implications
of the proof. They do not sample the Wilson law or test a continuum limit.
"""
from fractions import Fraction as F
from itertools import product

def spectrum():
    cases=single=complete=0
    for q,Q in ((4,[0,1,2,1]),(6,[0,1,3,4,3,1])):
        # A symmetric lazy cycle has eigenvalues 1-x Q_a exactly.
        for den in (10**8,10**10,10**12):
            x=F(1,den)
            for n,k in product((1,2,3),(16,32,48)):
                B=3
                for a in range(2,1+q//2):
                    # Unknown symmetric weights differ by far more than nKx.
                    def A(i,r):
                        b=1-i*i*F(1,100000)
                        return b*(1-Q[i]*x)**(n*(r-2*B))
                    D=A(a,k)-A(a,2*k)
                    D1=A(1,k)-A(1,2*k)
                    assert D1>0 and D>0
                    assert abs(D/D1-Q[a])<F(1,1000)
                    naive=(1-A(a,k))/(1-A(1,k))
                    single+=abs(naive-Q[a])>F(1,2)
                    # A complete graph has the same first-order exponential
                    # scale in every nontrivial mode, with unit ratios instead.
                    uniform=(1-x)**n
                    complete+=((1-uniform)/(1-uniform)!=Q[a])
                    cases+=1
    assert single==complete==cases
    print('cycle ratio cases, rejected uncorrected lag, rejected complete graph',cases,single,complete)

def label_law(K,q,p):
    # The hidden coordinate has two values per label.
    result={}
    for word in product(range(q),repeat=p):
        v=[F(1,2*q),F(1,2*q)]
        for i,j in zip(word,word[1:]):
            v=[sum(v[a]*K[2*i+a][2*j+b] for a in (0,1)) for b in (0,1)]
        result[word]=sum(v)
    assert sum(result.values())==1
    return result

def process():
    words=checks=memory=0
    for q in (2,3,4):
        K=[[F(2,3)*int(i==j)+F(1,3*q) for j in range(q)] for i in range(q)]
        C=[[K[i//2][j//2]/2 for j in range(2*q)] for i in range(2*q)]
        w=[int(i==0)-int(i==2) for i in range(2*q)]
        for denom in (8,25):
            eps=F(1,q*denom)
            # P-C=eps ww*, ||P-C||=2 eps. The perturbation mixes a
            # within-label direction with a visible label direction.
            P=[[u+eps*w[i]*w[j] for j,u in enumerate(row)] for i,row in enumerate(C)]
            assert all(min(row)>=0 and sum(row)==1 for row in P)
            assert sum(a*a for a in w)==2
            for p in range(1,6):
                a=label_law(C,q,p)
                b=label_law(P,q,p)
                for word in a:
                    expected=F(1,q)
                    for i,j in zip(word,word[1:]):
                        expected*=K[i][j]
                    assert a[word]==expected
                dist=sum(abs(a[t]-b[t]) for t in a)/2
                assert dist**2<=4*eps**2*(p-1)**2*q
                if p>=2: assert dist>0
                if p==3:
                    # Conditional return probability depends on past label.
                    memory+=b[(0,0,0)]*sum(b[(1,0,z)] for z in range(q)) != \
                            b[(1,0,0)]*sum(b[(0,0,z)] for z in range(q))
                words+=len(a)
                checks+=1
    assert memory==6
    print('exact label words, TV bounds, unmodeled memory countertests',words,checks,memory)

def perturb():
    checks=ignored=0
    # Two levels: compressed value b, high value a, off-diagonal x.
    # A proposed upper eigenvalue u>b holds exactly iff
    # (u-b)(u-a)>=x^2. The high gap must divide the second-order bound.
    for k in range(3,23):
        g=F(1,2**k)
        for t in (1,2,4,8):
            x=g*g/t
            for sign in (-1,0,1):
                a=1-g
                b=1+sign*x
                assert b>=1-g/4 and b>a
                u=b+2*x*x/g
                assert (u-b)*(u-a)>=x*x
                v=b+2*x*x
                ignored+=(v-b)*(v-a)<x*x
                checks+=1
    assert ignored==checks
    print('high-block comparisons and failures without inverse separation',checks,ignored)

def costs():
    checks=0
    for q in range(4,65):
        for k in range(2,q-1):
            d=F(q-1,1)
            gap=min(d,F(q-3,1))
            price=F(k*(q-k),1)
            assert min(2*d,price)>=d+gap
            theta=gap/10
            eps=gap/15
            assert 2*theta-(d+gap-3*eps)<theta-d-gap/2
            checks+=1
    print('nonadjacent price and schedule comparisons',checks)

if __name__=='__main__':
    for check in (spectrum,process,perturb,costs): check()
