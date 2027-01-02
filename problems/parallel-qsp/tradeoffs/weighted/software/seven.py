"""Exact arithmetic for the threshold at seven in Appendix A."""
from fractions import Fraction as Q
from math import prod, isqrt

roots = {
    2: (761661, 7433581),
    3: (345133,3216185,9819359),
    4: (195887,1797709,5226813,11285163),
    5: (126003,1148299,3278841,6755635,12289360),
    6: (87783,796951,2255322,4562089,7941390,13027263),
    7: (64634,585450,1648280,3302530,5646224,8886608,13596348),
}
BMAX = Q(5892,10000)
RATIO = Q(251,250)


def require(c):
    if not c:
        raise ArithmeticError("failed exact comparison")


def exp_lower(x):
    t=Q(1)
    for j in range(50,0,-1):
        t=1+t*x/j
    return t


def price():
    c=Q(100,93)
    require(12*(c-1+Q(1,128)) <= 1)
    for v in [Q(1,2),Q(127,128)]:
        # c(1-log(c/v))-v^2 > 0
        require(c/v < exp_lower(1-v**2/c))
    # Gamma endpoint check for eta=1
    require(12 < (1+Q(77,169))**7)
    # Gamma endpoint check at q=7, eta=0.93 and lambda=3/7
    y,l = Q(31,400),Q(3,7)
    h=2*l/(1+l)+l*l/(6*(1+l)**2)
    require(y**3<(1-h*(1-y)/Q(93,100))**7)
    require(Q(7,6)**13 < RATIO*exp_lower(Q(2)))
    require(14*Q(31,4)<(BMAX/(1-BMAX))**13)
    print("price and endpoint inequalities passed")


def block(m, raw):
    x=tuple(Q(k,10**7) for k in raw)
    require(all(l<r for l,r in zip((Q(0),)+x,x+(Q(2),))))
    M = prod(x)

    def slope(t):
        return sum(1/(t-y) for y in x)-13*m/(14-t)

    for l,r in zip(x,x[1:]+(Q(14),)):
        a,b=l,r
        for _ in range(32):
            s=(a+b)/2
            if slope(s)>0:
                a=s
            else:
                b=s
        require(l<a<b<r and slope(a)>0 and slope(b)<=0)
        M=max(M,(1-a/14)**(13*m)*prod(max(abs(a-y),abs(b-y)) for y in x))
    C=Q(69,10) if m<=3 else Q(31,4)
    ratio=M*(C*BMAX*RATIO)**m/prod(1-BMAX*t/14 for t in x)
    require(ratio < 1)
    print("block",m,"upper millionths of allowance",int(ratio*10**6)+1)


def ranges():
    for q,c,eta in [(7,Q(69,10),Q(93,100)), (7,Q(31,4),Q(1)), (8,Q(69,10),Q(1))]:
        b=10**20
        s=Q(isqrt((q-1)*b*b//q),b)
        require(s*s<=Q(q-1,q))
        R=2*eta*q/(q-1)*(2/(1+s))**(2*(2*q-1))
        require((2*R)**(2*q-1)<(2*c*q)**q)
        print("q",q,"C",c,"eta",eta,"upper millionths",int(R*10**6)+1)


if __name__=="__main__":
    price()
    for m,raw in roots.items():
        block(m,raw)
    ranges()
