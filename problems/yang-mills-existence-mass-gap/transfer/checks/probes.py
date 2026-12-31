"""Finite adversarial tests for probes.tex. Python 3.11+, standard library.

The Wilson transfer example reuses the directly integrated six-link check
from prediction.py. Every bound on a conditional table here is rational.
Run with --sources DIR to compare pinned declarations in both histories.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product,combinations
from math import prod
import hashlib, json
from pathlib import Path
import runpy
import re

root=Path(__file__).resolve().parents[1]
def check(b,why):
    if not b: raise ArithmeticError(why)
def sha(data):return hashlib.sha256(data).hexdigest()

def sources(base):
    top={"october":base/"october"/"submissions"/"openai-20261028"/"submission",
         "november":base/"november"}
    sets={}
    for k,t in top.items():
        sets[k]={b:a for a,b in (s.split(maxsplit=1) for s in
               (t/'SOURCES.sha256').read_text().splitlines() if s.strip())}
    seen={}
    def read(k,n):
        member=('lean/' if k=='november' else '')+n+'.lean'
        data=(top[k]/member).read_bytes()
        check(sha(data)==sets[k][member],(n,k))
        seen[k,member]=sha(data)
        return data.decode()
    def clean(body):
        return [x.strip() for x in re.sub(r'/-.*?-/','',body,flags=re.S).splitlines()
                if x.strip() and not x.strip().startswith(('--','#print axioms'))]
    # Test the named dependencies including the precise simultaneous
    # marked expansion, not an isolated coefficient after averaging.
    paired={
      'FullVolume/Cross':['scrim : Scrim R.family','theorem again','R.Ties'],
      'MergeProof/Biscuit':['costs : Geyser','back i: 1≤r i'],
      'MergeProof/Badlands':['def indexX', 'def Ktone', 'structure Geyser', 'heights d k N p'],
      'MergeProof/West/Sylva':['lemma Geyser.sylvan','Served (B! i)','purse i*paid','birth B'],
      'MergeProof/West/Lais':['lemma caughtX'],
      'MergeProof/Paddle':['structure Migrating','structure Drake','M^2 ≤ separation','lemma marines'],
      'MergeProof/ChaletS':['def topPitch','(P m).supportExponent'],
      'MergeProof/Accent':['def restore', 'def Served','Towed w id H','Towed w (fun p:Box n=>p.1)',
                            'def Pattern','structure Flow','structure Borne','UsesFinal','PairwiseDisjoint'],
      'MergeProof/Bungalow':['def birth'],
      'MergeProof/Traps':['def plumR','lemma stocking','moneys'],
      'MergeProof/Tender':['winter'],
      'MergeProof/Stow':['profile'],
      'Ac/Tree':['def Hit','coverNumber'],
      'Push/GRID_APPROXIMATION/Nil':['def Scoped','def wordsPrice','Poly.toll w i'],
      'Bid/Fuels':['def envelope','def width'],
      'Source/Insertion':['def remBound','def exponentialEntry','def initial','def cylinder',
                          'structure Based','back :','reads v','bare_coord v'],
      'Source/Local':['footprint'],
      'Source/Construction':['def O','priced','calibrated'],
      'Next/RANK/Insiders':['def moneys','def paid','columns * paid'],
      'Extraction/LatticeFamily':['def seen',':= C.O N p (d := t.1) t.2 y'],
      'Overlay/Terminal':['def census','choices := Finset.univ'],
      'Marker/Console':['Census'],'Marker/Truncated':['pass'],
      'Extra/MULTISOURCE_BOUNDS/Root':['def Occupancy'],
      'RG/Activities':['def admissible'], 'RG/Masks':['UsesFinal'],
      'RG/History':['deep : Tendsto','logCost m','columns_ge','slow_selector'],
      'RG/Block':['density'],'RG/PathActions':['Clip'],
      'Lattice/Scale':['side_four','period_four'],'R2I/Campaign/Accepted':['Funded','stoves'],
      'OPE/Therm/Request':['structure Offstage'],'Labels/Reference':['scaled']}
    for n,terms in paired.items():
        a=read('october','YM/'+n)
        b=read('november','YM/'+n)
        check(clean(a)==clean(b),('different contents beyond comments',n))
        for q in terms:check(q in a and q in b,(n,q))
    november={
        'YM/SignedWilsonExpansion/Public/World':['structure Construction','Legato.Run G'],
        'YM/Integration/WilsonGraphPaperCorrelations':['def construction','theorem rowBefore'],
        'YangMills/WilsonProof/Construction':['theorem matchedRun','publishedRun','pointwise := pointwise'],
        'YangMills/WilsonProof/PublishedLattice':['E.paths.family','E.paths.makes'],
        'YangMills/FiniteVolume':['structure FixedPointReturns','fixedPeriod'],
        'YangMills/PerturbativeMatching/NativeLattice':['def wilsonFamily','beta := C.beta','insertion N p v x := C.seen'],
        'YangMills/WilsonProof/NativeSupport/IssuedRuns/FinalWilsonData':[
            'def original','wilsonFamily C','C.rotated','C.reality','C.translation'],
        'YangMills/Existence':['structure ContinuumLimit','pointwise','separated n']}
    for n,terms in november.items():
        d=read('november',n)
        for q in terms:check(q in d,(n,q))
    urls=set(re.findall(r'\\link\{([^}]+)\}',(root/'paper'/'probes.tex').read_text()))
    check(len(urls)>=18,'missing source links')
    for n in urls: read('november',n)
    return dict(checked=len(seen),paired=len(paired),paper_links=len(urls),
                fingerprint=sha(json.dumps(sorted((k,p,h) for (k,p),h in seen.items())).encode()))

def wilson():
    dep=runpy.run_path(str(root/'checks'/'prediction.py'))
    T,shift,nraw=dep['factor']()
    power=dep['matrix_pow'];mat=dep['matmul'];tr=dep['trace']
    P=76;d=2;w=1;s=2;L=15;n=9
    c=Q(2,3);r=c*c/(1-c*c)
    check(s//2+L*d+w<P//2 and L>=n+2,'geometry')
    # For U,V given A,W, chi squared is the squared Hilbert--Schmidt
    # norm of the centered conditional expectation. Tensor products
    # take the maximum centered singular value, not the sum.
    def bridge(QQ):
        q=range(len(QQ));count=0;pay=Q()
        E=power(QQ,d)
        for k in range(n):
            F=power(QQ,P//2-(k+1)*d)
            for a,b in product(q,repeat=2):
                p=[[F[a][i]*E[i][j]*E[j][b] for j in q] for i in q]
                u=list(map(sum,p));v=list(map(sum,zip(*p)))
                X=sum(Q(p[i][j]**2,u[i]*v[j]) for i,j in product(q,repeat=2))-1
                check(0<=X<=c*c,'bridge outside exact chi bound')
                pay=max(pay,X);count+=1
        return float(pay),count
    rest=bridge([[10,8],[8,10]])
    main=bridge(T)
    q=range(4)
    Z=tr(power(T,P))
    # Retain a genuine two-slice mark. The columns of B are its
    # initial wall states. Construct the trace and prediction twice.
    h=lambda i,j:Q((5*i+3*j+2*i*j)%13-6,6)
    B=[[h(i,j)*T[i][j] for i in q] for j in q]
    def gram(t):
        return tr(mat(mat(mat(list(zip(*B)),power(T,2*t)),B),power(T,P-2*w-2*t)))/Z
    def H(t,b):
        F=mat(mat(power(T,t),B),power(T,b-w))
        D=power(T,t+b);A=power(T,P-t-b)
        return sum(F[i][j]**2*Q(A[i][j],D[i][j]) for i,j in product(q,repeat=2))/Z
    readings=[]
    for j in range(L+1):
        t=s//2+d*j
        x=gram(t)
        check(0<=x<=1 and x==H(t,P//2-t),'antipodal orientation')
        readings.append(x)
    dec=lambda y:[x-z for x,z in zip(y,y[1:])]
    D=dec(readings);E=dec(D)
    check(all(x>=0 for x in E),'second sign')
    for j in range(len(E)-2):
        check(E[j+1]**2<=E[j]*E[j+2],'finite log-convexity')
    affected=0
    for nn in range(n+1):
        b=P//2-s//2-nn*d
        row=dec([H(s//2+j*d,b) for j in range(nn+2)])
        check(D[nn]<=row[nn] and 0<=row[0]<=1,'far wall comparison')
        for u,v in zip(row,row[1:]):
            check(0<=v<=r*u,'conditional contraction')
            affected+=1
        check(-D[nn+1]<=Q(1,L-nn-1),'end error')
        check(E[nn]<=r**nn+Q(1,L-nn-1),'final window')
        for j in range(nn-1):
            check(E[j+1]**(nn-j)<=E[j]**(nn-j-1)*E[nn],'divided powers')
    return dict(raw_pairs=nraw,endpoint_factors=main[1]+rest[1],squared_c=str(c*c),
                chi2_upper=[main[0],rest[0]],finite_rows=affected,
                E0=float(E[0]),E9=float(E[n]))

def adversaries():
    # A descending energy transition can hide a negative first difference.
    points=0
    for L in (9,16,31,64,100,256):
        x=1+Q(1,L)
        C=[x**(i-L) for i in range(L+1)]
        for n in range(L-1):
            D=C[n]-C[n+1]
            E=C[n]-2*C[n+1]+C[n+2]
            check(D<0<E and E<=D+Q(1,L-n-1),'period term')
            check(C[n+1]-C[n+2]<0,'downward tail')
            points+=1
    r=Q(1,2);x=Q(3,4)
    for n in range(1,83):
        check((1-x)**2*x**n<=(x/r)**n*r**n,'exponential cost')
    # A slow positive atom smaller than a finite measurement tolerance.
    hidden=Q(1,10**17)
    f=lambda n: Q(1,3)**n+hidden*x**n
    E=lambda n:f(n)-2*f(n+1)+f(n+2)
    fail=next(i for i in range(100) if E(i+1)>r*E(i))
    check(fail>30 and all(E(i+1)<=r*E(i) for i in range(fail)),'hidden atom edge')
    return dict(period_cases=points,first_hidden_failure=fail)

def conditional():
    # Two fine bits pass through a shared random inversion, then last
    # independent noise draws. Their joint likelihood is not the product
    # of their likelihoods, but the one-link ratio still bounds changes.
    bits=list(product((0,1),repeat=2))
    likelihood=lambda x,y:sum(Q(1,2)*prod(Q(4 if (i^flip)==j else 1,5)
                               for i,j in zip(x,y)) for flip in (0,1))
    tests=0
    for x,z,y in product(bits,repeat=3):
        u,v=likelihood(x,y),likelihood(z,y)
        check(u<=4**sum(i!=j for i,j in zip(x,z))*v,'shared draws')
        tests+=1
    check(likelihood((0,0),(0,0))!=Q(1,4),'shared prediction lost')
    # Signed flag sums with hard-core exclusions and a marked regular term.
    # A long term changes both flags. Bound the relative error in the
    # marked quotient, including the change of its denominator.
    trials=0
    for h,k in product(range(1,12),repeat=2):
        g1,g2=Q(1,2**h),Q(1,2**k)
        for a,b in product([-1,1],repeat=2):
            d=Q(a,2**40);m=Q(b,2**39)
            exact=(g2+g1*g2+m)/(g1*g2+d)
            zero=(1+g1)/g1
            err=(abs(m)+abs(zero*d))/(g1*g2-abs(d))
            check(abs(exact-zero)<=err,'relative signed ratio')
            trials+=1
    check(abs(Q(1,2**7)/(Q(1,2**7)**2+Q(1,2**14))-2**7)==64,
          'small absolute error can be large after division')
    # At the unmarked level a positive real complete weight does not
    # force its short part to be real. Compensate the imaginary tail.
    for m in range(1,31):
        short=complex(2**(-m),2**(-3*m-4))
        long=complex(0,-2**(-3*m-4))
        full=short+long
        check(short.imag!=0 and full.imag==0 and full.real>0,'complex completion')
        check(abs(short)>=full.real-abs(long),'modulus lower estimate')
        check(abs(1/short-1/full)<=1.001*abs(long)/(abs(short)*full.real),
              'complex quotient comparison')
    return dict(change_of_coarse_prior=tests,signed_ratio_cases=trials,complex_cases=30)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path)
    a=p.parse_args()
    results=dict(wilson=wilson(),counterexamples=adversaries(),ratios=conditional())
    if a.sources: results['sources']=sources(a.sources)
    print(json.dumps(results,indent=2,sort_keys=True))

