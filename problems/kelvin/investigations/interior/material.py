#!/usr/bin/env python3
"""Check boundary curvature, bulk L4 and Gårding constants by rational bounds."""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt,factorial
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("assertions required")

BASE=Path(__file__).resolve().parents[2]
P=10**18

def root(x):
    x=Q(x)
    n=isqrt(x.numerator*P*P//x.denominator)
    assert n*n<=x*P*P<(n+1)**2
    return Q(n+1,P)

def high(x,n):
    # Enclose x^(n/25) by an integer comparison.
    v=Q(x)**n
    a,b=0,P
    while b**25<=v*P**25:b*=2
    while a+1<b:
        m=(a+b)//2
        if m**25<=v*P**25:a=m
        else:b=m
    assert a**25<=v*P**25<b**25
    return Q(b,P)

def display(x,places=9):
    a=-(-x*10**places//1)
    return f"{a//10**places}.{a%10**places:0{places}d}"

def check():
    raw=(BASE/"references"/"goal_b_coercivity_cert.json").read_bytes()
    assert sha256(raw).hexdigest()=="1a70abe424ed1fc6c62d67a3ddcd033a5ab9e1552e4cf2f7859cec071e2584bc"
    bridge={k:Q(v) for k,v in json.loads(raw)["bridge"].items()}
    r=bridge["r_exist"]
    e=Q("9e-8")
    q=1/(1-e)
    z=Q("1.02")
    d,R,h=Q(".97"),Q(".14"),Q(".23")
    pi=Q("3.14")
    assert Q("1.815734")*r<e
    assert (1+Q(".175")**2)<z**2 and (Q(".175")+e)/(1-e)<Q(".176")
    assert 1+Q(".176")**2<z**2
    assert min(d,z)>0 and (1-Q(".10")**2/2)/z>d
    W=Q("1.000001")
    assert (1+e)*q*q<W
    T2=(R+root(R**2+Q(".45")**2))/h
    Ct=root(T2)
    C4=root(Q(".354")*(1+T2))
    assert T2<Q("2.66") and C4<Q("1.14") and Ct<Q("1.632")
    assert (1+e)/(1-e)*z < Q("1.021")
    # Uniform ellipticity ratio of w^2 sqrt(det g) g^{-1}.
    assert z*z*Q("1.021")**2<Q("1.10")
    assert (Q(1,3)+Q(".175")**2)*z**2<Q(".4")
    assert sum((-1)**i*Q(2)**(2*i)/factorial(2*i) for i in range(7))<-Q(".4")
    assert (Q("1.10")*Q("2.1"))**2<8
    assert z*z*root(3)*Ct*r<Q("2e-7")
    T=Q("1.14"); B=Q(".65")
    for f,b,perimeter,k,beta,price in (
        ("F1",Q(".149"),Q("2.521"),Q(".083"),Q(".040"),Q(".015")),
        ("F2",Q(".225"),Q("2.117"),Q(".110"),Q(".055"),Q(".032")),
    ):
        length=z*perimeter
        # Integrate the constant clipped weight over the whole boundary
        # and its positive excess separately over the ten terminal arms.
        s1=b*high(d*R,-9)*(length+10*R*Q(9,16))
        s2=b*root(high(d*R,-18)*(length+10*R*Q(18,7)))
        assert s2<T
        L=W*(s1+Q("2e-7"))
        L2=W*(s2+z*root(z)*Ct*r)
        lam4=root(L2**2*root(1/(4*pi)))
        hess4=(z+e)**2*root(q)*lam4+z*C4*r
        assert L<4*pi*k and hess4<B
        assert beta>k*k
        bnd=k/(1-k*k/beta)
        assert bnd<Q(".15") and bnd*W*b<price
        print(f,"L1 <=",display(L),"L2 <=",display(L2),"L4 <=",display(lam4),
              "planar Hessian L4 <=",display(hess4))
    flat=Q("9.73e-7")
    assert flat<bridge["G_relative"] and flat<bridge["j"]
    da=q*q*C4*r+3*q**3*e*B
    dk=q*q*Ct*r+5*q**3*e*T
    lb=z*((1+e)**2*da*(2*B+da)+(2*e+e**2)*B**2)
    le=z*root(8)*((1+e)*dk+e*T)
    extra=Q(".15")*W*z*z*Ct*r
    t=Q(12);a0=2/h;b0=Q(".55")/h
    b4=Q(".354")*(a0/t**2+(1+b0)/t)
    b6=Q(".354")*b4*(a0/t+3*(1+b0))
    bt=root(a0*b4*b4+4*b0*b6)
    loss=lb*b4+(le+extra)*bt
    eg,em=flat+z*loss,t*t*loss
    assert eg<Q("5.398e-6")<bridge["eps_grad"]
    assert em<Q(".000625")<bridge["eps_mass"]
    print("Combined comparison errors at most",display(eg,12),"on energy and",display(em,12),"on mass.")
    # Global trace estimate from the chord proof. There is no bulk cap term.
    a,b=Q(".004"),Q(".12")
    log=Q("3.402")
    assert sum(log**i/factorial(i) for i in range(22))>b/a
    c=Q(".19")
    assert Q(".157")+Q(".032")*high(d,-9)<c
    I,J=high(a,16)/Q(".64"),high(a,32)/Q("1.28")
    D1,D2=I*(log+Q(25,16)),J*(log+Q(25,32))
    eta,omega=Q(".12"),Q(".64")
    def weight(x,y):
        return c*x/omega+c*c*y/eta
    ge=Q("1.032")*max(2*weight(D1,D2),eta)*(1+Q(".254"))**2
    me=Q("1.032")*4*weight(I,J)/(b*b-a*a)
    rate=c*high(a,-9)
    young=Q(".25")
    G=Q(".055")+z*ge+young+2*eg
    C=me+2*z*rate/h+(z*root(z)*Q(".55")*rate/h)**2/young+2*em
    assert 1-G>Q(".4696")>bridge["alpha"] and C<Q("62.929")<bridge["C"]
    assert (1-G)/(1+flat)>bridge["alpha_G"] and C/(1-flat)<bridge["C_G"]
    print("Global gradient loss <=",display(G),"and mass loss <=",display(C))

if __name__=="__main__":
    check()
