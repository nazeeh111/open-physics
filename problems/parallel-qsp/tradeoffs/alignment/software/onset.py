"""Independent exact tests of the two thresholds and the plotted values."""
from fractions import Fraction as F
from math import comb

def need(ok, explanation):
    if not ok:
        raise ArithmeticError(explanation)

def exp_interval(t):
    """e^t by e^(t/8) raised to the eighth power, with rational tail."""
    t=F(t)
    if t<0:
        l,h=exp_interval(-t)
        return 1/h,1/l
    z=t/8
    need(z<=1,'Taylor interval')
    term=F(1); low=F(1)
    for i in range(1,16):
        term=term*z/i
        low+=term
    high=low+term*z/16/(1-z/17)
    return low**8,high**8

def sign(q,t):
    """Return rigorous signs for t_q residual and s_q residual."""
    E0,E1=exp_interval(2*t)
    E2,E3=exp_interval(2*t/(2*q-1))
    f0=1-1/E0-(q-1)*(E3-1)
    f1=1-1/E1-(q-1)*(E2-1)
    g0=5+(2*q-5)*(1-1/E2)-E1
    g1=5+(2*q-5)*(1-1/E3)-E0
    def s(a,b):
        return int(a>0)-int(b<0)
    return s(f0,f1),s(g0,g1)

def exp_tests():
    for n,a,b in [(158, F(24,5),5),(160,F(49,10),5),(190,F(33,5),F(669,100)),(200,7,8),(270,14,15)]:
        l,h=exp_interval(F(n,100))
        need(a<l<=h<b,'exponential constants')
    for t in [F(7968115,10**7),F(7968125,10**7)]:
        a,b=exp_interval(2*t)
        need((1-1/a>t) if 2*t<F(1593624,10**6) else (1-1/b<t),'sigma table')
    for q,numer in [(16,805800),(32,801187),(64,798971),(128,797884),(512,797079),(2048,796879)]:
        need(sign(q,F(2*numer-1,2000000))[0]>0,'tq lower')
        need(sign(q,F(2*numer+1,2000000))[0]<0,'tq upper')
    for q in [32,33,40,80,100,256,900,2**12,2**30,2**100]:
        need(sign(q,F(19,20))==(-1,1),'strict cut')
        need(sign(q,F(1))==(-1,-1),'cut one')
    need(5+59*F(19,649)>F(669,100),'minimum small-tail bracket')
    need(F(19,20)*F(62,63)>F(93,100),'right at 0.95')
    need(F(62,63)-2/F(24,5)>F(9,16),'eta slope')
    need(F(15,31)*F(13,16)+F(1,8)==F(257,496)>F(16,31),'improved W')
    need(F(99,100)*F(9,16)**2/2>F(1,7),'improved constant')
    need(F(24,5)>1+F(79,50)+2 and 14>1+F(27,10)+8,'positive derivative bounds')
    print('Taylor signs passed. Seven table entries and ten independent finite degree brackets.')

def root(q,bits=128):
    # The target is c>1. Sign-test polynomial obtained by dividing
    # ((m(c-1)-1)c^N+1) by (c-1); constant term is m-N.
    n=2*q-1; m=q-1; D=1<<bits
    coeff=[m*comb(n,r)-(comb(n,r+1) if r<n else 0) for r in range(n+1)]
    def evaluate(p):
        d=1
        value=coeff[-1]
        for c in reversed(coeff[:-1]):
            d*=D
            value=p*value+c*d
        return value
    lo=0; hi=(2*D+n-1)//n
    need(evaluate(lo)<0<evaluate(hi),'initial rational signs')
    while hi-lo>1:
        mid=(hi+lo)//2
        if evaluate(mid)>0:
            hi=mid
        else:
            lo=mid
    need(evaluate(lo)<=0<evaluate(hi),'boundary signs')
    need(F(n,2*D)<F(1,10**34),'near boundary')
    return F(D+hi,D)

def testfamily(q,c,improved):
    n=2*q-1; m=q-1
    R=c**n
    v=1-1/R
    r=m*(c-1)
    eta=r-v
    need(0<eta<1-v and v>F(3,4) and v<F(7,8),'parameter order')
    need((n+1)*c-(n-4)>=c*R,'s residual')
    d=2 if improved else 8
    w=min(F(1,n*n),eta**2/(d*n)); W=1+w
    need(1/(1-(n-2)*w)<c,'A>1')
    B=c*W**2
    need((n-2)*(B-1)<4,'left interval')
    # Positive right derivative already follows with A,B replaced by c.
    need(2*(1+1/c)+(n-2)*(1-1/c)>=R-1,'right interval')
    need(F(9,4)+F(n-2,4)*(1-1/B)**2<3<2*(R-1)<2*q,'budget')
    # Bare marker packet interval lower uses two binomial coefficients.
    x=eta if improved else eta/4
    lower=(1-v*x)*(1+r*x+F(m-1,2*m)*r*r*x*x)
    need(lower>1/(1-n*w),'empty central packet norm')
    # Direct exact checks using the rational occurrences themselves.
    if c.denominator<10000:
        A=c/W**(n-2)
        need(A>1 and A<c<B,'strict tilt')
        # j central roots in the packet with exceptional marker.
        for j in range(3):
            multiplier=A**(2-j)*B**(q-2+j)
            target=c**q*W
            if j==0:
                need(multiplier*(1-v*x)*(1+(B-1)*x)**m>target,'j=0')
            elif j==1:
                need(multiplier==target and A*A*B**(n-2)==R,'j=1')
            else:
                need(multiplier>target,'j=2')
    return int(w==F(1,n*n))

if __name__=='__main__':
    exp_tests()
    counts=[0,0]
    for q in [32,37,43,53]:
        for c in [1+F(9,5*(2*q-1)),1+F(19,10*(2*q-1)),root(q)]:
            for improved in [False,True]:
                counts[testfamily(q,c,improved)]+=1
    # Large degrees at which the artificial cap is active.
    for q in [1024,1500]:
        for improved in [False, True]:
            counts[testfamily(q,1+F(19,10*(2*q-1)),improved)]+=1
    need(0<min(counts),'both regimes')
    print('Verified',sum(counts),'exact three-location families, including',counts[1],
          'active caps and eight cases within 10^-34 of onset.')
