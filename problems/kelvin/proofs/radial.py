"""Validate interpolation between directional tests and supply the exact grid to the integer checker."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import sys,os,tempfile,subprocess
from pathlib import Path
from face_moments import audit,bounds
from sector import geometry,src,cells,lift
BASE=Path(__file__).resolve().parent.parent
SCALE=2**46
def Q(x):return F(str(x))
R=Q(1.414)
pe=Q(.55);po=Q(.70);px=Q(.58);ce=Q(1.01);co=Q(2.65);mu=Q(.210)
def coeff(t):
    u=Q(.201)+Q(1.002)*t-Q(.203)*t*t
    v=t/u
    du=Q(1.002)-Q(.406)*t
    dv=(Q(.201)+Q(.203)*t*t)/u**2
    return u,v,du,dv
def bound(a,b):
    # One-dimensional interval derivative estimates. Subscripts on u, v denote endpoints.
    assert 0<=a<b<=1
    u,v,du,dv=coeff(a)
    U,V,_,_=coeff(b)
    du2=Q(.406);dv2=2*(Q(.201)+Q(.203)*b*b)*du/u**3+Q(.406)*b/u**2
    dv=(Q(.201)+Q(.203)*b*b)/u**2
    w=max(U,V);d1=max(du,dv);d2=max(du2,dv2)
    j=1-u*u;k=1-v*v
    # First two derivatives of the two coefficients 1-u², 1-v².
    j1=2*U*du;k1=2*V*dv
    j2=2*(du**2+U*du2);k2=2*(dv**2+V*dv2)
    c=max(pe*j,po*k);c1=max(pe*j1,po*k1);c2=max(pe*j2,po*k2)
    D=Q(2.001);F2=Q(2.89)
    # Difference operators from the endpoint fluxes. The commutator with
    # diagonal weighting consists only of sine terms, with coefficient u-v.
    h=D*((1-a)*w+b*max(U-v,V-u))
    g=D*b
    # The unweighted terms, including the loss on the longitudinal projection.
    ell0=Q(.010)+Q(.04)*R*R*b*b
    ell1=Q(.08)*R*R*b;ell2=Q(.08)*R*R
    mm=co*(k2*ell0+2*k1*ell1+k*ell2)
    # (u²)'' is at least -2|u u''|, likewise for v.
    base=mm+2*R**2+2*max((ce-mu+R*R)*U*du2,(co-mu+R*R)*V*dv2)
    h2=D*(1+b)*d2+2*D*d1+w*F2
    radial=base+c2*g*g+4*c1*g*D+2*c*g*F2+2*px*h*h2
    # Twice differentiating a normalized (1,x,y) curve costs at most 1.16.
    N=Q(1.16)
    J=D*N+F2
    angular=2*(1+N)*R**2*(w*w-a*a)+2*c*g*b*J+2*px*h*w*(1+b)*J
    return radial,angular
def grid(m=36,n=112):
    # Sample the rational t grid including both endpoints. Each loss is
    # bounded from above on the two incident intervals.
    loss=[F() for _ in range(n+1)]
    for j in range(n):
        a,b=F(j,n),F(j+1,n)
        U,V=bound(a,b)
        B=U/(8*n*n)+V/(4*m*m)+Q(.0001)
        for i in [j,j+1]:loss[i]=max(loss[i],B)
    return [int(SCALE*q)+1 for q in loss]
def geometry_rows():
    S,_=geometry(src())
    rows=set()
    for y,(f,(i,j),edges) in S.items():
        A=lift(cells[i],y[0]);B=lift(cells[j],y[0])
        d=tuple((b-a)//50 for a,b in zip(A,B))
        assert all((b-a)%50==0 for a,b in zip(A,B))
        assert sum(x*x for x in d)==[5,6,4][f]
        assert (f==0)==(i<2)
        if f==1:assert abs(d[i//2-1])==abs(d[j//2-1])==1 and i//2!=j//2
        rows.add((f,i,j,*d))
    assert len(rows)==54
    assert [sum(z[0]==i for z in rows) for i in range(3)]==[24,24,6]
    return sorted(rows)
def analytic():
    # Near pi, Machin bounds by alternating arctangents.
    def atan(x,n):return sum((-1)**j*F(1,(2*j+1)*x**(2*j+1)) for j in range(n))
    lo=16*atan(5,24)-4*atan(239,11);hi=16*atan(5,23)-4*atan(239,10)
    assert Q(1.4137166941154)<lo*F(9,20)<hi*F(9,20)<Q(1.4137166941155)
    assert hi*F(9,20)<R and Q(1.16)**2>F(4,3)
    assert Q(2.001)**2>2*R**2 and Q(2.89)**2>2*R**4*Q(1.02)**2
    assert R*Q(.501)<Q(.71) and Q(.71)**8/40320<Q(.00000161)
    assert Q(30000)/SCALE<Q(.0000000005)
    assert Q(2000000)*8/SCALE<Q(.000009)
    assert Q(100000)/SCALE<Q(.00000009)
    # Two fields, at most four incident terms per entry, total weight per field below 22*32.
    err=Q(7)*8*Q(.0000000005)+F(256,SCALE)
    assert 2*4*(22*32*err+54*F(3000,SCALE)) < Q(.0003)
    # Ratio bound after finite Taylor truncation and computed entry errors.
    assert 16*Q(.0003)+Q(.98)<Q(.996)**2
    assert 8*Q(.00000161)**2*16*4*Q(21.3)*64<Q(.003)**2
    assert 2*R**2<Q(2.001)**2 and 3*F(11,7)**2<Q(8.)
    assert 1-coeff(Q(.98))[0]**2>=Q(.02)
    assert 2*Q(.32)/Q(3.5)<Q(.43)**2
    assert R**2/Q(.0001)+Q(1.42)**2/Q(.00002)+(Q(.43)**2+Q(2.01)**2)/Q(.0001)+2<200000
    assert Q(.21)*Q(.98)-Q(.02)*(R**2+Q(.70)*Q(2.001)**2)-Q(.58)*(Q(.02)*Q(2.001))**2>Q(.10)
    for t in [F(),F(1)]:
        a,b,x,y=coeff(t);assert 0<a<=1 and 0<=b<=1 and x>0 and y>0
def prepare(m,n):
    analytic()
    A=grid(m,n)
    rows=geometry_rows()
    return '%d %d\n'%(m,n)+' '.join(map(str,A))+'\n'+''.join(' '.join(map(str,f))+'\n' for f in rows)+''.join(' '.join(map(str,w))+'\n' for w in bounds)
def run(m=36,n=112):
    audit()
    sys.stdout.flush()
    text=prepare(m,n)
    h,path=tempfile.mkstemp(dir=BASE,prefix='.directional-check-')
    os.close(h)
    try:
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(BASE/'proofs/directions.cpp'),'-o',path],check=True)
        subprocess.run([path],input=text,text=True,check=True)
    finally:Path(path).unlink(missing_ok=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    run()

