"""Finite tests for the minimum-degree and gap bounds."""
from fractions import Fraction as F
from onset import sign,exp_interval,root,need

def check_onset():
    t=F(17,20)
    x=2*t/9
    need(4*(x+x*x/2)>1-1/exp_interval(2*t)[1],'t5<.85')
    need(5+5*x/(1+x)>exp_interval(2*t)[1],'s5>.85')
    need(exp_interval(F(2,9))[1]<F(5,4),'budget q=5')
    need(F(48,49)*(F(7,12))**2/4==F(1,12),'gap factor')
    x=F(19,10*45)
    need(F(5)+41*(x-x*x/2)>F(669,100),'s23>.95')
    need(sign(22,F(19,20))==(-1,-1) and sign(23,F(19,20))==(-1,1),'q=22 vs q=23')
    need(sign(4,F(81,100))[0]>0 and exp_interval(F(81,50))[0]>5,'q=4 infeasible')
    for q in [5,6,7,8,9,10,13,17,21,22,23,31,32,100,1000,50001]:
        need(sign(q,F(17,20))==(-1,1),'universal signs')
        need(sign(q,F(19,20))==(-1,1 if q>=23 else -1),'.95 range')
    print('Confirmed q=5 admission, q=4 obstruction and sharp .95 bracket at q=23',flush=True)

def certificate(q,c,direct):
    n=2*q-1
    m=q-1
    R=c**n
    r=m*(c-1)
    v=1-1/R
    eta=r-v
    need(R<q+1 and 5+(n-4)*(1-1/c)>R and 0<v<r<1,'admission')
    w=min(F(1,n*n),eta**2/(4*n)); W=1+w
    x=eta/2
    need(1+eta**2/(4-eta**2)<(1-v*x)*(1+r*x),'linear gain')
    B=c*W**2
    need((n-2)*(B-1)<4,'left')
    need(2*(1+1/c)+(n-2)*(1-1/c)>R-1,'right')
    need(1/(1-(n-2)*w)<c,'root order')
    need(F(9,4)+F(n-2,4)*(1-1/B)**2<3<2*(R-1)<=2*q,'count budget')
    if direct:
        A=c/W**(n-2)
        need(A>1 and A*B**(m-1)==c**m/W,'one center')
        need(A*A*B**(m-2)<A*B**(m-1),'two centers')
        need((1-v*x)*(1+(B-1)*x)**m>W**n,'no center')

if __name__=='__main__':
    check_onset()
    cases=0
    for q in range(5,31):
        c=1+F(37,20*(2*q-1))
        certificate(q,c,True)
        cases+=1
    for q in [5,9,23,57]:
        certificate(q,root(q),False)
        cases+=1
    print(cases,'new W and x checks, including every degree q=5...30 and four near-onset probes',flush=True)
