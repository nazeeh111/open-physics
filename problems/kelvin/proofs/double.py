"""Rigorous finite implication for additional Bloch sectors, conditional on Jeong's enclosures."""
from sector import *
import os,subprocess,tempfile
ONE=2**45
SH=Q(1,8)
PEN=2
def triangular(a,b):return (a,b) if a<=b else (b,a)
def run_engine(exe,n,k,M):
    assert all(0<=i<=j<n and type(x) is int and abs(x)<2**60 for (i,j),x in M.items())
    text=''.join('%d %d %d\n'%(i,j,x) for (i,j),x in M.items() if x)
    body='%d %d %d\n'%(n,k,text.count('\n'))+text
    result=subprocess.run([str(exe)],input=body,text=True,capture_output=True)
    if result.returncode:raise ArithmeticError(result.stderr or str(result.returncode))
    header,*rows=result.stdout.splitlines()
    neg,lo,ops,z=map(int,header.split())
    assert lo>0 and z==k and len(rows)==k
    rem=[list(map(int,r.split())) for r in rows]
    assert all(len(r)==k for r in rem) and all(rem[i][j]==rem[j][i] for i,j in product(range(k),repeat=2))
    return neg,lo,ops,rem
def build(exe):
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(BASE/'proofs/pivots.cpp'),'-o',str(exe)],check=True)
def reduce_core(exe,rows,lam=SH):
    result=[]
    for j,M in enumerate(entries(rows,lam)):
        def pos(k):return k if k<80 else 80 if k==1240 else k+1
        A={triangular(pos(k),pos(l)):(x*ONE)//1 for (k,l),x in M.items()}
        for i in range(1241):A[i,i]=A.get((i,i),0)-1241
        neg,lo,work,rem=run_engine(exe,1241,81,A)
        assert neg==0
        print('chart',j,'1160 interior pivots, least scaled pivot',lo,'work',work,flush=True)
        result.append(rem)
    return result
def assemble(R,S,E,q,chi):
    n,sizes,charts=reflection(S,E,q,chi)
    n*=20;A=defaultdict(int)
    # Each patch contributes a congruence of its reduced lower form.
    # A signed integer list maps each local index to global variables.
    cache=Counter(charts)
    for (f,P,M),copies in cache.items():
        T=R[f]
        proj=[]
        for h,U in enumerate(P):
            for j,c,rev in U:
                proj.extend((h*20+r,j*20+(19-r if rev else r),c) for r in range(20))
        proj.extend((80,n+j,v) for j,v in M)
        for k,a,x in proj:
            r=T[k];z=x*copies
            for l,b,y in proj:
                if a<=b:A[a,b]+=r[l]*z*y
    for i,g in enumerate(sizes):A[n+i,n+i]-=g*(ONE//PEN)
    return A,n,len(sizes)
def margin(V,S,D):
    G,R=volumes(S,V)
    assert G<11 and R<Q(9,1000)
    k=Q(3,10000)
    assert PEN==2 and ONE%PEN==0
    def get(name):return Q(D['bridge'][name])
    j,eg,em,alpha,C=map(get,['j','eps_grad','eps_mass','alpha','C'])
    assert 0<j<Q(21,10**7) and 0<eg<Q(11,10**6) and 0<em<Q(13,10**4)
    assert eg<alpha and C>0
    # tau=1, charge by twice each squared term
    f=2*PEN*k*11
    d=2*PEN*((1+j)*Q(95,1000)+j*Q(10,3))**2
    assert f<1 and Q(95,1000)**2>R and Q(10,3)**2>G
    m=SH/(1+SH*k/(1-f))-d
    mu=((1-eg/alpha)*m-em-eg*C/alpha)/(1+j)
    assert mu>Q(8,100)
    print('conditional mass coefficient >',mu*10**6//1,'millionths',flush=True)
def run(exe):
    D=src()
    old,V=reconstruct(D)
    rows,W=reconstruct(D,improve=True)
    assert V==W
    S,E=geometry(D)
    R=reduce_core(exe,rows)
    for q in [(1,0,0),(1,1,0),(1,1,1),(0,0,0)]:
        total=rank=loss=0
        for chi in flips:
            A,n,g=assemble(R,S,E,q,chi)
            neg,lo,work,_=run_engine(exe,n+g,0,A)
            print('q',''.join(map(str,q)),'reflection',''.join(map(str,chi)),n,'+ rank',g,'negative',neg,'pivot',lo,'work',work,flush=True)
            assert neg>=g or not any(q)
            total+=n;rank+=g;loss+=neg-g
        assert total==5920 and rank==8
        print('sector',q,'nonpositive index at most',loss,flush=True)
        assert 0<=loss<=(0 if any(q) else 3)
    margin(V,S,D)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    handle,name=tempfile.mkstemp(dir=BASE,prefix='.integer-pivots-')
    os.close(handle)
    exe=Path(name)
    try:
        build(exe);run(exe)
    finally:
        exe.unlink(missing_ok=True)
