"""Finite controls for words.tex. Standard library, no network.

Use exact probabilities for the posterior identities and stationary
couplings. The interacting hypothesis for the Wilson measure is open.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import permutations,product


def need(ok,reason):
    if not ok:raise ArithmeticError(reason)

def table():
    # Complete observed data are (y,b). The prediction uses y first,
    # then both. Test nonuniform posterior ratios including rare atoms.
    count=0
    for R in (1,2,17,2**22):
        entries=list(product(range(3),range(4),range(2)))
        weights={(a,b,y):(1+a+b+2*y)**2*(R if y==(a+b)%3 else 1) for a,b,y in entries}
        Z=sum(weights.values())
        p={k:Q(v,Z) for k,v in weights.items()}
        U={0:-R,1:2,2:1}
        V={0:1,1:-2,2:3,3:-4}
        ua=sum(p[x]*U[x[0]]**4 for x in p)
        vb=sum(p[x]*V[x[1]]**4 for x in p)
        tv=cov=err=Q(0)
        for y in (0,1):
            w=sum(p[a,b,y] for a,b in product(U,V))
            L={a:sum(p[a,b,y] for b in V)/w for a in U}
            M={b:sum(p[a,b,y] for a in U)/w for b in V}
            diff={(a,b):p[a,b,y]/w-L[a]*M[b] for a,b in product(U,V)}
            tv+=w*sum(abs(s) for s in diff.values())/2
            cov+=w*abs(sum(v*U[a]*V[b] for (a,b),v in diff.items()))
            coarse=sum(L[a]*U[a] for a in U)
            for b in V:
                full=sum(p[a,b,y]*U[a] for a in U)/(w*M[b])
                err+=w*M[b]*(full-coarse)**2
                count+=1
        need(0<tv<1 and cov**4<=16*tv**2*ua*vb,'conditional covariance')
        need(err**2<=16*tv*ua,'localized prediction')
    print('Joint and partial predictions with rare inputs',count)

def stopping():
    # V2 -> V1 -> V0. A separate draw of V2 given V1 is legal
    # randomization at level one. Looking at the actual V2 is biased.
    base={}
    for x,y,z in product(range(2),repeat=3):
        base[x,y,z]=Q(1,2)*Q(3 if x==y else 1,4)*Q(4 if y==z else 1,5)
    need(sum(base.values())==1,'chain')
    for z in range(2):
        w=sum(base[x,y,z] for x,y in product(range(2),repeat=2))
        F=sum(base[x,y,z]*x for x,y in product(range(2),repeat=2))/w
        ref=actual=Q(0)
        for x,y in product(range(2),repeat=2):
            p=base[x,y,z]/w
            prior=Q(3 if y else 1,4)
            ref+=p*(prior*prior+(1-prior)*x)
            actual+=p*(prior if x else x)
        need(ref==F and actual!=F,'stopping reference')
    print('Auxiliary stopping draw preserves the mean. Revealing the real future fails.')

def ising():
    n=5
    X=tuple(product((-1,1),repeat=n))
    minima=Counter(tuple(i for i in range(n) if p[i]<min(p[i-1],p[(i+1)%n]))
                   for p in permutations(range(n)))
    N=sum(minima.values())
    need(all(3*sum(m for b,m in minima.items() if i in b)==N for i in range(n)),
         'selection probability')
    answers=[]
    for b in (2,7,39):
        # exp(2J)=b. No rounding of the drift constant.
        def mass(x):
            return b**sum(x[i]==x[i-1] for i in range(n))
        def plus(x,i):
            s=x[i-1]+x[(i+1)%n]
            return Q(1,2) if not s else Q(b*b if s>0 else 1,b*b+1)
        plusmap={(x,i):plus(x,i) for x in X for i in range(n)}
        q=Q(2,3)+Q(b*b-1,3*(b*b+1))
        law=defaultdict(Q)
        for x in X:
            for patch,copies in minima.items():
                need(not any((i+1)%n in patch for i in patch),'independent patch')
                for bits in product((-1,1),repeat=len(patch)):
                    y=list(x)
                    w=mass(x)*Q(copies,N)
                    for i,z in zip(patch,bits):
                        p=plusmap[x,i]
                        w*=p if z==1 else 1-p
                        y[i]=z
                    law[tuple(y)]+=w
        need(all(law[x]==mass(x) for x in X),'stationary update')
        best=Q(0)
        for x,y in product(X,repeat=2):
            d=sum(i!=j for i,j in zip(x,y))
            # Common priorities and uniforms. The disagreement of
            # the Bernoulli updates is their total variation.
            out=(2*d+sum(abs(plusmap[x,i]-plusmap[y,i]) for i in range(n)))/3
            need(out<=q*d,'coupled inequality')
            if d:best=max(best,out/d)
        need(best==q,'sharp coupled inequality')
        # The test uses static data in common. Independent static
        # signs instead would have disagreement probability 1/2 forever.
        need(Q(1,2)>q*Q(1,2),'static obstruction')
        answers.append(str(q))
    print('Stationary Ising columns, pairs',len(X)**2*len(answers),'sharp drift',answers)

def paths():
    # The controlling kernel is weighted by the number of possible
    # predecessor sites. A one-step unconditioned average can fail.
    # A persistent environment has two possible backward branching
    # factors, 1 or 6, at time depth k.
    p=Q(1,100)
    m=1+5*p
    k=8
    exact=(1-p)+p*6**k
    need(exact>1000*m**k,'dependence across steps')
    # Reversible two-state Markov environment with an explicit
    # nonconstant weight. Conditional expectation goes backwards.
    P=((Q(99,100),Q(1,100)),(Q(1,2),Q(1,2)))
    v=(1,4)
    fan=(1,3)
    B=Q(13,8)
    prev=(Q(1),Q(1))
    for n in range(1,21):
        f=lambda x:tuple(sum(P[i][j]*fan[j]*x[j] for j in range(2)) for i in range(2))
        need(all(a<=B*b for a,b in zip(f(v),v)),'conditional charge')
        prev=f(prev)
        need(all(a<=B**n*b for a,b in zip(prev,v)),'path bound')
    print('Backward path budget, 20 depths. Product of unconditioned means rejected.')

if __name__=='__main__':
    table()
    stopping()
    ising()
    paths()
