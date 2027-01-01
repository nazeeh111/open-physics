"""Finite entropy tests and free calibrations for cooling.tex, stdlib only.

The conditional proof is mathematical. These controls exercise the entropy
subtraction, the scale of the binary error, and heat normalization under a
change of energy units and multiplicity. No large-volume Wilson estimate.
"""
from decimal import Decimal as D,localcontext
from math import exp,fsum,log,log1p,pi,sin,sqrt
from itertools import product
from pathlib import Path
import runpy

def need(b,why):
    if not b:raise ArithmeticError(why)

def close(x,y,tol=5e-12):
    need(abs(x-y)<tol*max(1,abs(x),abs(y)),(x,y))

def entropy(p):
    return -fsum(q*log(q) for q in p if q)

def H(x):
    if x==0. or x==1.:return 0.
    return -x*log(x)-(1-x)*log1p(-x)

def gibbs(energy,t):
    weights=[exp(-t*e) for e in energy]
    Z=fsum(weights)
    return [w/Z for w in weights],log(Z)

def relative(a,b):
    return fsum(u*log(u/v) for u,v in zip(a,b) if u)

def secants():
    checks=0
    for spectrum in ((0,1,2),(0,.03,.6,.7,1.3),(0,0,.12,.3,1.8),(0,0,0)):
        for P in (12,33,67):
            initial,fP=gibbs(spectrum,P)
            _,f2P=gibbs(spectrum,2*P)
            mean=fsum(x*y for x,y in zip(initial,spectrum))
            close(entropy(initial),P*mean+fP)
            for t in (1,2,4,7):
                earlier,ft=gibbs(spectrum,t)
                X=ft-fP+(P-t)/P*(f2P-fP)
                cost=ft-fP-(P-t)*mean
                close(relative(initial,earlier),cost)
                need(-1e-14<=cost<=X+1e-14 and X<=ft+1e-14,'secant domination')
                for scale,deg in ((.035,7),(-.09,3)):
                    shift=[x+scale for x in spectrum]*deg
                    a,b,c=[gibbs(shift,r)[1] for r in (t,P,2*P)]
                    close(a-b+(P-t)/P*(c-b),X)
                checks+=1
    print('Thermal tangent and secant, affine cancellation with multiplicities',checks)

def wilson():
    tools=runpy.run_path(str(Path(__file__).with_name('prediction.py')))
    G,_,entries=tools['factor']()
    tr,power=tools['trace'],tools['matrix_pow']
    # Full transfer has an overall constant and three independent factors.
    R=[[10,8],[8,10]]
    def log_partition(j):
        return (D(tr(power(G,j)))**2*tr(power(R,j))).ln()+D(j)*D(2).ln()
    readings=[]
    for P,t in ((32,6),(64,8),(112,10),(512,16)):
        X=log_partition(t)-log_partition(P)+D(P-t)/P*(log_partition(2*P)-log_partition(P))
        need(0<X<1,'order-two gap control')
        # Check cancellation before taking the log using exact integer powers.
        def Z(j):return tr(power(G,j))**2*tr(power(R,j))*2**j
        need(Z(t)**P*Z(2*P)**(P-t)>=Z(P)**(2*P-t),'three integer periods')
        readings.append(float(X))
    need(all(x>y for x,y in zip(readings,readings[1:])),'decrease in finite example')
    print('Order-two Wilson transfer entries',entries,'rectangle costs',readings)

def pack():
    # Small commuting bits. Exact joint sums for three non-equivalent
    # sites compare the retained entropy to all measured informations.
    P,t,p=16.,4.,.013
    labels=list(product((0,1),repeat=3))
    energies=[sum(a*b for a,b in zip(z,(.5,.7,.9))) for z in labels]
    law,_=gibbs(energies,P)
    cool,_=gibbs(energies,t)
    mix=[0.]*8
    energy_gain=0.
    for code in labels:
        w=p**sum(code)*(1-p)**(3-sum(code))
        for i,z in enumerate(labels):
            j=labels.index(tuple(a^b for a,b in zip(z,code)))
            mix[j]+=w*law[i]
            energy_gain+=w*law[i]*(energies[j]-energies[i])
    I=[]
    for j in range(3):
        v=sum(a for a,z in zip(law,labels) if z[j])
        I.append(H(v+p*(1-2*v))-H(v))
    close(entropy(mix)-entropy(law),sum(I))
    close(relative(law,cool),relative(mix,cool)+sum(I)-t*energy_gain)
    need(relative(law,cool)>=sum(I)-t*energy_gain,'coding deficit')
    # Coherent rotation of a thermally populated qubit.
    beta=.55
    a=exp(-P*beta)/(1+exp(-P*beta))
    w=.07
    q0=a
    q1=a+(1-2*a)*sin(w)**2
    gain=beta*(q1-q0)
    info=H(q0+p*(q1-q0))-(1-p)*H(q0)-p*H(q1)
    bloch=(1-2*a)*sqrt(1-4*p*(1-p)*sin(w)**2)
    holevo=H((1-bloch)/2)-H(a)
    cost=relative([1-a,a],gibbs((0.,beta),t)[0])
    need(info<=holevo+1e-14 and holevo<=cost+p*t*gain+1e-14,'quantum control')
    print('Information gain for three independent sites',round(sum(I),8),
          'coherent binary information below Holevo bound',round(info,9),round(holevo,9))

def rare():
    checked=0
    for q1 in (1.,.08,1e-4,1e-12,1e-60):
        for p in (.2,.001,1e-10,1e-35):
            for q0 in (0,p*q1/2,p*q1):
                q=p*q1+(1-p)*q0
                info=H(q)-(1-p)*H(q0)-p*H(q1)
                floor=p*q1*(-log(p)-1-log(2))
                need(info>=floor-1e-10*p*q1,'thin signal')
                checked+=1
    p=1e-10
    small=1e-12
    need(p*(small*log(1/p)-2)<0<p*small*(log(1/p)-1-log(2)),'failed coarse error')
    print('Small detection cases',checked,'including the loss in an unscaled additive error')

def free():
    # Spatial lattice oscillator control via the distribution of squared
    # Fourier radii. This is a finite-mode check of the leading asymptotic.
    m,c=.83,3.
    results=[]
    for P in (24,48,96,192):
        t=c*log(P)
        deg={}
        for i in range(P):
            for j in range(P):
                k=min(i,P-i)**2+min(j,P-j)**2
                deg[k]=deg.get(k,0)+1
        radii={}
        for j,a in deg.items():
            for i in range(P):
                k=j+min(i,P-i)**2
                radii[k]=radii.get(k,0)+a
        need(sum(radii.values())==P**3,'multiplicity')
        modes=[(sqrt(m*m+(2*pi/P)**2*k),v) for k,v in radii.items()]
        def f(t):return fsum(-v*log1p(-exp(-t*w)) for w,v in modes)
        X=f(t)-f(P)+(1-t/P)*(f(2*P)-f(P))
        leading=P**3*(m/(2*pi*t))**1.5*exp(-m*t)
        results.append(X/leading)
    need(all(1<x<1.3 for x in results) and results[0]>results[-1],'free calibration')
    print('Massive free finite mode ratio to the leading term', [round(x,6) for x in results])

if __name__=='__main__':
    secants()
    with localcontext() as ctx:
        ctx.prec=72
        wilson()
    pack()
    rare()
    free()
