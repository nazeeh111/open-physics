"""Binary entropy, chord and tilt bounds by directed integer rounding."""
from fractions import Fraction as F
from functools import cache
from itertools import product

L=10**18
M=30000
CUT=F(39,40)
# y*sqrt(3)/5000, s/5000, intercept/M, lower bound on y*sqrt(3)/5000
ROWS=[
    (0,0,71090,0),
    (0,125,71352,0),
    (144,0,71103,498),
    (0,1300,74910,0),
    (433,0,71250,1499),
    (1732,0,74190,5999),
    (3984,0,82890,13800),
    (1588,1100,76095,5500),
    (2511,1250,78939,8698),
    (1155,0,72330,3999),
    (0,400,72030,0),
    (288,0,71160,997),
    (924,0,71760,3200),
    (260,0,71055,900)
]
KNOTS=[0,38,67,84,95,100]
SLOPES=[1406,4259,7175,10614,16866]
OFFSETS=[0,-1084,-3037,-5926,-11866]

def require(t):
    if not t:raise ValueError("check failed")
def up(n,d):return -((-n)//d)

# ln 2 = 2 atanh(1/3).
def logtwo():
    a=sum(F(2,3**(2*j+1)*(2*j+1)) for j in range(24))
    b=a+F(9,8)*F(2,3**49*49)
    return int(L*a),int(L*b)+1

lo,hi=logtwo()

@cache
def g(t):
    """Enclose L*g_2(sqrt(t)), t exact."""
    require(0<=t<=1)
    if t==1:return (L,L)
    if t==0:return (0,0)
    a,b=t.numerator,t.denominator
    l=h=L
    ans=tot=0
    K=256 if t<=CUT**2 else 8192
    for k in range(1,K+1):
        l=l*a//b; h=up(h*a,b)
        c=2*k*(2*k-1)
        ans+=l//c; tot+=up(h,c)
    tot+=up(h*a,(b-a)*(2*K+1)*(2*K+2))
    return ans*L//hi,up(tot*L,lo)

def controls():
    for j,(m,c) in enumerate(zip(SLOPES,OFFSETS)):
        for t in KNOTS[j:j+2]:
            require(g(F(t,100)**2)[1]*500000 <= (m*t+100*c)*L)
    for y,s,c,t in ROWS:
        require(t*t<=12*y*y)
    require(g(CUT**2)[0]*1000>891*L)
    require(g(F(92,100)**2)[0]*10000>7577*L)
    require(g(F(86,100)**2)[0]*100000>63400*L)
    # Powers on the ladder used by spectral.cpp.
    q=1000023105172
    require(q**M < 2*(10**12)**M < (q+1)**M)
    print('chords, tilt directions, entropies and exponential ladder passed')

def cover(rows,cutoff,limit,inside=F(0)):
    # Coordinates are x >= z >= 0, y >= 0. All three are absolute values.
    N=1<<10
    count=[0]*len(rows); n=0
    depth=0
    tmax=cutoff**2
    def visit(x,z,y,d):
        nonlocal n,depth
        w=N>>d
        if z>x+w or (x*x+z*z+y*y)*tmax.denominator>N*N*tmax.numerator:
            return
        X=x+w; Z=z+w; Y=y+w
        r2=F(X*X+Z*Z+Y*Y,N*N)
        if r2<inside**2:
            return
        if r2<=tmax:
            # The mixed terms have nonnegative coefficients.
            f=g(r2)[1]-g(F(X*X,N*N))[0]-g(F(Z*Z,N*N))[0]
        else:
            f=g(tmax)[1]-g(F(x*x,N*N))[0]-g(F(z*z,N*N))[0]
        s,j=min((b*N-6*a*(x+z)-3*t*y,i)
                for i,(_,a,b,t) in enumerate(rows))
        if limit.denominator*(M*N*f+s*L)<limit.numerator*M*N*L:
            count[j]+=1
            depth=max(depth,d)
            return
        require(w>1)
        n+=1
        for bits in product([0,w//2],repeat=3):
            visit(x+bits[0],z+bits[1],y+bits[2],d+1)
    visit(0,0,0,0)
    print("splits",n,"depth",depth,"accepted",count,"excluded",1+7*n-sum(count),flush=True)
    return (n,depth,tuple(count))

def data():
    for row in range(5):
        a,b=F(KNOTS[row],100),F(KNOTS[row+1],100)
        for code in range(1,64):
            w=1<<(code.bit_length()-1)
            l=a+(b-a)*(code-w)/w
            r=l+(b-a)/w
            u,v=g(l*l)[1],g(r*r)[1]
            m=round(5000*(v-u)/(L*(r-l)))
            q=max(F(u*5000,L)-m*l,
                  F(v*5000,L)-m*r)
            c=up(q.numerator,q.denominator)
            if code==1:
                m,c=SLOPES[row],OFFSETS[row]
            require(m>0 and 5000*u <= L*(m*l+c) and 5000*v <= L*(m*r+c))
            price=0 if code>=32 else max(1,(u+v-2*g(((l+r)/2)**2)[0])//10**8)
            require(0<m<=30000 and -25000<=c<=5000 and 0<=price<2**30)
            yield m,c,price

def inputs():
    require(len(ROWS)==14)
    return [row[:3] for row in ROWS]+list(data())

def boxes():
    controls()
    cover(ROWS[:13],CUT,F(237,100))
    cover(ROWS,F(43,50),F(2369,1000))
    cover(ROWS[:13],F(43,50),F(2369,1000),F(47,100))

if __name__ == "__main__":
    boxes()
    print("input rows",len(inputs()))
