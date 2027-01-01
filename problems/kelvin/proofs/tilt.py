#!/usr/bin/env python3
"""Check the sharpened contact endpoint. All displayed constants are rational.
The only proposed data are the four small radial arrays in shell.json.
"""
from fractions import Fraction as F
from pathlib import Path
from lower import C,K,cube,sqrt_up,pi_lower
from envelope import read,spread,radial,up

def constants():
    assert (K,C)==(F(233,100),F(9,2)) and cube()>0
    d=F(1,195)
    h=F(649,1000);H=F(33,50)
    q=6;a=F(81,200)
    s=F(8,5);U=F(87)
    alpha=F(53,10000)
    k=F(77,10000)
    t=sqrt_up(F(1,3))
    assert k*90*t*(1+t)**2<1
    J=F(2*q*q,3)
    lam=1+alpha*J*(2*a-3*h/2)
    assert 0<lam<1 and lam*(H-h)>=2*alpha
    assert 0<a<h<H<1 and 1+alpha*J*(2*a-2*h)>0
    return d,h,H,q,a,s,U,alpha,k,t,J,lam

def endpoint(costs,value,verbose=True):
    d,h,H,q,a,s,U,alpha,k,t,J,lam=constants()
    ca,cb,cc,ce=costs
    T=[4*K*(t-k)+3*lam*cc,6*lam*cb,6*lam*ce]
    L=sum(T[i]*T[j]/(i+j+3) for i in range(3) for j in range(3))
    R=sum(T[i]/(i+q+3) for i in range(3))
    assert (R/s+F(1,2*q+3))/U<=alpha
    S=sum(T)+sqrt_up(2+J*max(a,h-a)**2)
    beta0=(L+s*R)/U+alpha*J*(h-a)**2+lam*value
    beta1=(U/2+19*S*S/(54*U)+sqrt_up(F(2,27))*S+q*a/3+
           4*K*k*4*sqrt_up(F(6))/3+lam*(6*ca+3*cc+3*ce))
    beta2=2+q*a+lam*(6*cb+6*cc+6*ce)
    beta3=2+lam*(6*ca+3*cc/2)
    beta4=h*(sqrt_up(F(6))+2)*C
    assert beta1>beta2 and min(beta0,beta2,beta3,beta4)>0
    # Maximize over all tilt budgets by completing a square, on a larger domain.
    top=beta0+(beta1+beta4)*d+beta3**2*(1+d)/(2*(beta1-beta2))
    if verbose:
        print('shifted cone',h,H,'lambda',lam)
        print('moment coefficient x10^9 up',up(((R/s+F(1,2*q+3))/U*10**9).numerator,((R/s+F(1,2*q+3))/U*10**9).denominator))
        print('constant, bulk, tilt, root, deficit x10^9 up',
              *(up(v.numerator*10**9,v.denominator) for v in [beta0,beta1,beta2,beta3,beta4]))
        print('separation x10^9 down',(h-top)*10**9//1)
    return h-top

def main():
    if not __debug__:raise ValueError('Enable assertions')
    p=Path(__file__).with_name('shell.json')
    n,W=read(p)
    d,h,H,*_=constants()
    E=[spread(n,v) for v in W]
    print('dimensionless support bounds',*E,flush=True)
    val=radial((n,W),H,3200,2)
    print('radial integral',val,flush=True)
    assert endpoint(E,val)>0
    v=F(48607,10000)
    assert 36*pi_lower()*(1+d)**3>v**3
    print('relative deficit at least',d,'unit-volume full area greater than',v)
if __name__=='__main__':main()
