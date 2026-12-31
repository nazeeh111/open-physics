"""Rational Bernstein positivity proof for every point of a whole phase interval."""
from fractions import Fraction as Q
from math import comb
def bernstein(n,f):
    # Fit the known degree <= n polynomial exactly at 0, 1/n, ..., 1.
    m=[]
    for i in range(n+1):
        t=Q(i,n)
        m.append([comb(n,k)*t**k*(1-t)**(n-k) for k in range(n+1)]+[f(t)])
    for i in range(n+1):
        assert m[i][i]
        v=m[i]=[x/m[i][i] for x in m[i]]
        for j in range(n+1):
            if i!=j:m[j]=[x-m[j][i]*y for x,y in zip(m[j],v)]
    b=[r[-1] for r in m]
    for i in range(n+2):
        t=Q(i,n+1)
        assert f(t)==sum(comb(n,k)*t**k*(1-t)**(n-k)*b[k] for k in range(n+1))
    return b
def audit(b,left=8):
    if min(b)>0:return (1,min(b))
    assert left>0 and b[0]>0 and b[-1]>0,b
    u=[b[0]];v=[b[-1]]
    while len(b)>1:
        b=[(x+y)/2 for x,y in zip(b,b[1:])]
        u.append(b[0]);v.insert(0,b[-1])
    a,x=audit(u,left-1);c,y=audit(v,left-1)
    return a+c,min(x,y)
def check(n,f,label):
    count,margin=audit(bernstein(n,f))
    print(label,'degree at most',n,'intervals',count,'least control scaled by 1e9 exceeds',int(margin*10**9)-1)
R=Q(11,7);G=R**2
def pencil(t):
    u=Q(31,100)+Q(69,100)*t
    v=t/u
    ce,co,x=Q(945,1000),Q(224,100),Q(46,100)
    A=(1-u*u)*ce+u*u*x-G*(u*u-t*t)
    B=(1-v*v)*co+v*v*x-G*(v*v-t*t)
    d=Q(92,100);h=Q(52,100)*R/2
    q=Q(57,100)*(1-v*v)*d*G;p=Q(4,10)*d*G
    a=u-t*v;b=v*h*(1-t*t);c=t;e=t*t*h
    A=A-q*c*c-p*a*a-Q(3,100)
    B=B-q*e*e-p*b*b-Q(3,100)
    E=q*c*e+p*a*b
    return u*u*A,u*u*B,u*u*E
def transverse():
    # The sine residual does not exceed its positive linear part.
    assert G*Q(77,100)**2/6<Q(31,100)
    assert Q(92,100)*Q(52,100)**2>Q(248,1000)
    # Reserve .001 of the even gradient before eliminating the translation.
    eta=Q(518,1000);s=Q(71,10);d=Q(655,1000)
    g=eta*(s-d)-(s/2-d)
    assert g>0 and Q(1196,1000)-eta*Q(21,100)/g>Q(945,1000)
    def det(t):
        a,b,h=pencil(t);return a*b-h*h
    check(4,lambda t:pencil(t)[0],'transverse minor')
    check(10,det,'transverse determinant')
    # Recover a mass bound for the full field including the eliminated translation.
    assert 1-(Q(31,100)+Q(69,100)*Q(95,100))**2>Q(6,100)
    assert Q(2,1)/Q(7,2)*Q(71,20)<Q(145,100)**2
    assert Q(2,1)/Q(7,2)*Q(21,100)<Q(36,100)**2
    assert 2*G<Q(223,100)**2
    tail=G/Q(3,100)+Q(145,100)**2/Q(6,100000)+(Q(36,100)**2+Q(223,100)**2)/Q(3,100)+2
    assert tail<40000 and G/40000<Q(4,100)
    print('transverse coefficient at least r^2/40000 including the X neighborhood')
def longitudinal():
    d=Q(102,100)/5
    def cost(t):
        gamma=Q(27,10)*Q(98,100)*(1-d*G*t*t/2)**2
        price=Q(85,100)*t+Q(112,100)*(1-t)
        return (1-t)*gamma+t*Q(165,100)-G*t*(1-t)*(1+2*price)
    assert d*G/2<1
    check(5,lambda t:cost(t)-Q(1,10),'longitudinal above 0.10')
    assert Q(34,10)-G/4>Q(27,10)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    transverse()
    longitudinal()

