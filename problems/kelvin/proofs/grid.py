"""An outer region of the continuous frequency cube, using three moments per side.

The geometric assumptions are in double.md and axis.md. This file implements the
exact endpoint comparison, including the relaxed continuity constraint.
"""
from double import *
from itertools import combinations_with_replacement
from math import isqrt
from functools import lru_cache
GRID=8
# The pressure penalty at a node. The advertised physical price will be higher.
RAW=Q(1,2)
MAX=480
ND=296*3+8
def powers(k):return [200,10*(2*k-19),(2*k-19)**2-133]
def local_basis():
    # Allow all traces with moments of orders 0,1,2 fixed. On each separate
    # side take three orthogonal polynomials and 17 consecutive third differences.
    cols=[{} for _ in range(81)]
    for e in range(4):
        for k in range(20):
            for h,b in enumerate(powers(k)):cols[3*e+h][20*e+k]=b
        for h in range(17):
            cols[13+17*e+h]={20*e+h+r:b*200 for r,b in enumerate([-1,3,-3,1])}
    cols[12]={80:200}
    assert all(sum(cols[i][k]*cols[j].get(k,0) for k in cols[i])==0 for i in range(13) for j in range(i+1,81))
    assert all(sum(v*v for v in a.values())>0 for a in cols)
    assert all(powers(k)[h]==(-1)**h*powers(19-k)[h] for k in range(20) for h in range(3))
    return list(map(lambda x:list(x.items()),cols))
def shrink(exe,R):
    cols=local_basis()
    forms=[]
    for f,T in enumerate(R):
        A={}
        for i in range(81):
            row=[sum(x*T[k][j] for k,x in cols[i]) for j in range(81)]
            for j in range(i,81):
                A[i,j]=sum(v*row[h] for h,v in cols[j])//40000-81*(i==j)
        neg,lo,ops,rem=run_engine(exe,81,13,A)
        assert neg==0
        print('chart',f,'68 released moments, least pivot',lo,flush=True)
        forms.append(rem)
    return forms
def lower_segments(exe):
    D=src();S,E=geometry(D)
    rows,V=reconstruct(D,improve=True,reserve=Q(1,50000))
    G,W=volumes(S,V)
    assert G<11 and W<Q(85,10000)
    j,gd,eg,em=[Q(D['bridge'][k]) for k in ['j','G_relative','eps_grad','eps_mass']]
    assert eg<Q(1,50000) and j<Q(3,10**6) and em<Q(13,10000)
    P=Q(58,100);d=Q(35,1000);f=Q(1,2);K=Q(1,1000)
    assert W<Q(93,1000)**2
    assert 1/P+((1+j)*Q(93,1000)+j*Q(10,3))**2/d+G*K/f < 1/RAW
    y=Q(MAX,1000)
    assert d+em+y*y*K/(1-f)+2*j < Q(37,1000)
    return S,E,[shrink(exe,reduce_core(exe,rows,lam)) for lam in [Q(),y]]
def ports(S,E):
    b={};n=0
    for t,H in sorted(E.items()):
        for j,ab in enumerate(H):
            b[t,ab]=[n+a for a in range(1 if len(H)==1 else 2) if a<=j<=a+1]
        n+=1 if len(H)==1 else 2
    assert 3*n==ND-8
    charts=[]
    for y,(f,pair,L) in S.items():
        B=[(3*i+d,3*j+d,(-1)**(rev*d),loc)
             for i,(t,rev,loc) in enumerate(L)
             for j in b[t,pair] for d in range(3)]
        for s,c in enumerate(pair):B.append((12,3*n+c,(-1)**s,off(lift(cells[c],y[0]))))
        charts.append((f,B))
    return charts
def entries3(A,charts):
    pairs=defaultdict(lambda:[0,0])
    for f,B in charts:
        for i,k,s,x in B:
            for j,l,t,y in B:
                if k<=l:
                    delta=tuple(v-u for u,v in zip(x,y))
                    L=pairs[k,l,delta]
                    L[0]+=s*t*A[0][f][i][j];L[1]+=s*t*A[1][f][i][j]
    return [(i,j,*u,*v) for (i,j,u),v in sorted(pairs.items())]
UNIT=2**60
def roots():
    # Enclose exp(i*pi/8) and all its powers at scale UNIT.
    U=UNIT
    b=isqrt(2*U**2)
    c=isqrt((2*U+b)*U)//2
    s=isqrt((2*U-b)*U)//2
    assert c*c*4<=(2*U+b)*U<(2*U+b+1)*U<4*(c+2)**2
    assert (2*U-b-1)*U>4*(s-2)**2 and (2*U-b)*U<4*(s+2)**2
    assert 4*(b//2)**2<=2*U**2<4*(b//2+2)**2
    z=[(U,0),(c,s),(b//2,b//2),(s,c)]
    for _ in range(3):z.extend([(-y,x) for x,y in z[-4:]])
    assert len(z)==2*GRID
    return z
def matrix(data,q,lam):
    z=roots()
    assert 0<=lam<=MAX
    a,b,c=q
    penalty=-((ONE*RAW.denominator+RAW.numerator-1)//RAW.numerator)
    diag=[0]*(ND-8)+[penalty]*8
    off={}
    for i,j,x,y,w,l,r in data:
        p,h=z[(a*x+b*y+c*w)%16]
        k=(MAX-lam)*l+lam*r
        # Each real/imaginary rounding error < 2, including phase enclosures.
        assert 2*abs(k)<MAX*UNIT
        re=(p*k)//(MAX*UNIT);im=(h*k)//(MAX*UNIT)
        if i==j:diag[i]+=re-2
        else:
            key=i,j
            u,v=off.get(key,(0,0));off[key]=u+re,v+im
            diag[i]-=3;diag[j]-=3
    text=''.join('%d %d %d %d\n'%(i,j,x,y) for (i,j),(x,y) in off.items() if x or y)
    text+=''.join('%d %d %d 0\n'%(i,i,x) for i,x in enumerate(diag) if x)
    return '%d %d\n'%(ND,text.count('\n'))+text
def build_h(exe):
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(BASE/'proofs/hermitian.cpp'),'-o',str(exe)],check=True)
def engine(exe):
    return subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def ask(job,x):
    job.stdin.write(x);job.stdin.flush()
    line=job.stdout.readline()
    assert line,'Hermitian solver terminated early'
    n,lo,c=map(int,line.split())
    assert lo>0 and c>=0
    return n,lo,c
def positive_controls(job):
    # 2 by 2 Hermitian pencils with off-diagonal 3+4i times the common scale.
    for A,B,n in [(8,4,0),(5,4,1),(-6,-7,2),(7,-9,1),(5,5,1)]:
        data='2 3\n0 0 %d 0\n1 1 %d 0\n0 1 %d %d\n'%(A*ONE,B*ONE,3*ONE,4*ONE)
        assert ask(job,data)[0]==n
    print('five Hermitian controls passed',flush=True)
def norm2(v):return sum(x*x for x in v)
def nodes():
    for q in combinations_with_replacement(range(GRID+1),3):
        if 100*norm2([min(x+1,GRID) for x in q])>=81*GRID**2:yield q
def schedule(q):
    r=norm2(q)
    assert r>=33
    return min(450,30*((r-30)//2))
def run_grid(exe,checker,cache=None):
    if cache and cache.exists():A=json.loads(cache.read_text())
    else:
        S,E,A=lower_segments(exe)
        if cache:cache.write_text(json.dumps(A))
    S,E=geometry(src())
    data=entries3(A,ports(S,E))
    print('directed monomials',len(data),'signed grid nodes',len(list(nodes())),flush=True)
    job=engine(checker)
    try:
        positive_controls(job)
        bad=[]
        for q in sorted(nodes(),key=lambda q:(norm2(q),q)):
            n,lo,c=ask(job,matrix(data,q,schedule(q)))
            print('node',*q,'shift in thousandths',schedule(q),'auxiliary 8 negative',n,'least pivot',lo,'work',c,flush=True)
            if n!=8:bad.append((q,n))
        assert not bad,bad
    finally:
        job.stdin.close()
        status=job.wait()
    assert status==0
    print('All outer nodes passed',flush=True)
def work(cache=None):
    if not __debug__:raise RuntimeError('Assertions required')
    paths=[]
    try:
        for _ in range(2):
            handle,name=tempfile.mkstemp(dir=BASE,prefix='.grid-check-')
            os.close(handle);paths.append(Path(name))
        build(paths[0]);build_h(paths[1])
        run_grid(*paths,cache)
    finally:
        for path in paths:path.unlink(missing_ok=True)
if __name__=='__main__':work()

