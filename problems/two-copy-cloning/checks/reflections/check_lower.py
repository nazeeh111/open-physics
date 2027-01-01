#!/usr/bin/env python3
"""Check the lower-corner proof by direct rational evaluations."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from itertools import product


def check(ok,label):
    if not ok:
        raise ArithmeticError(label)


def bounds(P):
    y1,y2,dy=P["YB"]
    f1,f2,df=P["FB"]
    center=(Q(1557006222481797656166463499161029095421716,10**42),
            Q(1587854456115766235382165459965551698146539,10**42))
    eps=Q(1,10**30)
    low,high=(Q(y1,dy),Q(f1,df)),(Q(y2,dy),Q(f2,df))
    for u,v,w in zip(low,center,high):
        check(u<v-eps and v+eps<w,"exchange cube")
    for j,(R,h) in enumerate([
        (1002411978978323382568556770273354809293700,205265042017956284536426321961186970349498),
        (1583323864498403792319868412376960267424418,1879151099327691988297200433293813694330128)]):
        R,h=Q(R,10**42),Q(h,10**42)
        vals=[(2-R-eps,2-R+eps),(2+R-eps,2+R+eps),(h-eps,h+eps)]
        for (x0,x1),(l,r,d) in zip(vals,P["boxes"][j]):
            check(Q(l,d)**2*(2+(R+eps)**2)<x0**2 and
                  Q(r,d)**2*(2+(R-eps)**2)>x1**2,"contact box")
        check((h+eps)**2<2+(R-eps)**2,"t exceeds ell")
    U=high[0]
    check(low[1]>Q(3,2)+U/(4*(U+4)),"positive first pivot")
    print("Exchange cube and both directions enclosed.")
    return list(product(*zip(low,high)))


def evaluate(p,x):
    deg=tuple(map(max,zip(*p.c)))
    table=[[v.numerator**j*v.denominator**(n-j) for j in range(n+1)]
           for v,n in zip(x,deg)]
    denom=1
    for v,n in zip(x,deg):denom*=v.denominator**n
    a,b,c,d,e=table
    return Q(sum(v*a[i]*b[j]*c[k]*d[m]*e[n]
                 for (i,j,k,m,n),v in p.c.items()),denom)


def check_case(pol,a,b,r,y,F,special):
    point=(a,b,r,y,F)
    N=1+r*r; D=y*N+4; E=y*N+4*r*r
    K=y*N*N+16*r*r; K2=y*N*N+4*(1-r*r)**2; K3=(y+4)*N*N
    rho=(3-a*a)/2; eta=(3-b*b)/2; d=(1-a*b)/2
    c=b+r; g=1+r*a
    A=y*g*g/(4*D); R=y*c*c/(4*E)
    B=y*r*r/(2*D); V=y/(2*E)
    Y=y*(r*c+g)**2/(4*K2); Z=y*(r*c-g)**2/(4*K3)
    nu=F-(c+r*g)**2/(4*N*N)-y*(c-r*g)**2/(4*K)
    if special:
        L=B*(F-rho)/(F-rho-A); M=V*(F-eta)/(F-eta-R)
        fail=nu*nu-nu*(L*rho+M*eta)+L*M*d*d
        check(nu>max(L*rho,M*eta) and fail<Q(-1,100),"old determinant failure")
    for k in range(2):
        i=rho-(k==0)*d*d/6; j=eta-(k==1)*d*d/6
        U1=48*D*(F-i-A);V1=48*E*(F-j-R); W=4*N*N*K
        L=B*(F-i)/(F-i-A); M=V*(F-j)/(F-j-R)
        H=nu*nu-nu*(L*rho+M*eta)+L*M*d*d
        trace=2*nu-L*rho-M*eta
        check(evaluate(pol['trace'+str(k)],point)==2*U1*V1*W*trace,"trace scale")
        check(evaluate(pol['even'+str(k)],point)==4*H*U1*V1*W*W,"even scale")
        if special:
            check(H>0 and trace>0,"new test passes")
    check(evaluate(pol['odd axis'],point)==(F-Y-Z-V*rho-B*eta)*(4*D*E*K2*K3),"axis")
    gamma=(a*a+b*b+4*a*b-10)/12
    for k in range(3):
        i=rho-gamma*(k==1);j=eta-gamma*(k==2)
        p=F-R-j/2;q=F-A-i/2;u=F-Y-V*i-B*j
        h=p*q-i*j/4
        det=h*u-q*R*V*i-p*A*B*j-y*y*c*g*r*i*j/(8*E*D)
        check(evaluate(pol["diag"+str(k)],point)==p*48*E,"odd first")
        check(evaluate(pol["minor"+str(k)],point)==h*48**2*E*D,"odd second")
        check(evaluate(pol["det"+str(k)],point)==det*48**3*D*D*E*E*K2,"odd third")


def run():
    P=run_path(str(Path(__file__).with_name("lower_hermitian.py")))
    corners=bounds(P)
    pol={name:p for name,p,k in P["tests"]()}
    for y,F in corners:
        check_case(pol,Q(1,20),Q(17,20),Q(23,100),y,F,True)
    for a,b,r,y,F in [(1,0,1,4,2),(0,1,0,2,3),(1,1,1,5,6)]:
        check_case(pol,*map(Q,(a,b,r,y,F)),False)
    print("Correct denominator factors and strict obstruction at all four corners.")


if __name__=="__main__":
    run()
