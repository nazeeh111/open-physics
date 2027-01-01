"""Exact angular bounds on costs for a union of misses, including degree three."""
from itertools import product
from shares import S,Interval,PI,as_i,asin,sqrt,ceil
if not __debug__:raise SystemExit("Enable assertions.")
def sin(x):
    assert 0<=x.l<=x.h<2*S
    p=x;out=x
    for k in range(1,29):
        p=-p*x*x/((2*k)*(2*k+1))
        out+=p
    import math
    assert 2**59*S<math.factorial(59)
    return out+Interval(-1,1)
def F(z):
    # Argument in units of one quarter turn.
    return 2*asin(sin(PI*z/4)/sqrt(2))/PI
def slope(z):
    a=sin(PI*z/4)
    return sqrt(1-a*a)/(2*sqrt(2-a*a))
def q(n):
    return 1-n*F(as_i(2)/n)
def rational(k,d=1):return as_i(k)/d
def check():
    G=as_i(1)
    assert F(G).l*3<=S<=F(G).h*3
    unit=2*F(G/2)-F(G)
    C=3*F(2*G/3)-2*F(G)
    assert unit.h*10**7<155524*S and C.h*10**7<234938*S
    # Concavity gives a global tangent. Use both endpoints even though
    # a repeated gap can never actually be zero or a full quarter turn.
    g=rational(54267,100000)
    y=(3-g)/4
    value=2*F(g)+F(1-g)+4*F(y)-4*F(G)
    prime=2*slope(g)-slope(1-g)-slope(y)
    top=max((value-g*prime).h,(value+(1-g)*prime).h)
    # With two opposite gaps occupied, separate the doubly occupied
    # interval from its opposite. Apply the tangent to the new Jensen bound.
    z=rational(59826,100000)
    x=(2-z)/3;w=(2-z)/2
    value2=2*F(z)+3*F(x)+2*F(w)-4*F(G)
    prime2=2*slope(z)-slope(x)-slope(w)
    top2=max((value2-z*prime2).h,(value2+(1-z)*prime2).h)
    top3=(6*F(G/2)-3*F(G)).h
    print("Other occupancy bounds",top2,top3)
    assert max(top2,top3)*10**6<53904*S
    assert max(top2,top3)<top
    print("Three extra neighbours, tangent bound",top,"/ 10^42")
    assert top*10**7<555600*S
    # Continuous majorant for all positive multiplicities and all d.
    A=rational(17789,1000000);B=rational(6658,1000000)
    def a(u):return u*F(2*G/u)-2*F(G)
    def derivative(u):return F(2*G/u)-(2*G/u)*slope(2*G/u)
    assert a(3).h<(A+B).l
    assert a(4).h<(A+2*B).l
    assert derivative(4).h<B.l
    assert a(rational(5,2)).h<(A+B/2).l
    assert top<(2*A+3*B).l
    assert derivative(3).l>B.h
    U=rational(37,10)
    assert derivative(U).h<B.l
    assert ((2*a(3)+a(U)+(3-U)*derivative(U))/3).h<(A+B).l
    print('Slope and intercept checks passed. 33 * 17789 + 62 * 6658 =',33*17789+62*6658)
    assert 33*17789+62*6658==999833
    costs=[]
    for d in range(12):
        endpoint=sum((F(G/a)*a-F(G) for a in (1+d//2,1+(d+1)//2)),as_i(0))
        regular=(d+4)*F(4*G/(d+4))-4*F(G)
        centre=min((d*C).h,regular.h,top if d==3 else S)
        costs.append((0 if not d else endpoint.h,max(0,centre)))
    # Outward bounds for the discrete maximization over all degrees.
    print("Outward costs per million at a private ray and a centre")
    for d,(a,b) in enumerate(costs):print(d,ceil(10**6*a,S),ceil(10**6*b,S))
    for centers in range(8):
        # With eleven bases there are at most five disjoint two-base fans.
        # For other configurations this counts shared rays of multiplicity 2.
        prior=[0]*90
        for k in [1]*centers+[0]*(33-2*centers):
            prior=[max(prior[i-d]+costs[d][k] for d in range(min(i,11)+1)) for i in range(len(prior))]
        pairs=next(i for i in range(45) if prior[2*i]>=S)
        print(centers,'double rays, need at least',pairs,'effective pairs, preceding bound',ceil(10**9*prior[2*pairs-2],S),'/ 10^9')
        if centers in (3,4):assert pairs>=32
    assert (25*costs[2][0]+4*top)<S
    return costs
if __name__=='__main__':check()
