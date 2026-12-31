"""A rigorous scalar and spectral bias certificate for the fixed purity filter.

All enclosures use integers or fractions. Only the small input reader knows
the polynomial's JSON representation. No factorization search is imported.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial
from pathlib import Path
import json

S = 10**30
ORDER = 24
TAU = F(86371, 10000)
CENTER = F(1, 4)
D = F(25, 16)
TARGET = F(496393, 10**9)
TOP = F(496407, 10**9)
BETA = F(6540, 10**9)
DELTA = F(900, 10**9)
L, H = F(806, 1000), F(810, 1000)


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def up(a, b):
    return -((-a)//b)


class I:
    """Closed interval [lo/S, hi/S]. A singleton must also use scaled integers."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        need(type(lo) is int and type(hi) is int and lo <= hi, "invalid interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        a = point(other)
        return I(self.lo+a.lo, self.hi+a.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-point(other))

    def __rsub__(self, other):
        return point(other) + (-self)

    def __mul__(self, other):
        a = point(other)
        terms = (self.lo*a.lo, self.lo*a.hi, self.hi*a.lo, self.hi*a.hi)
        return I(min(terms)//S, up(max(terms), S))

    __rmul__ = __mul__

    def square(self):
        p = self*self
        return I(max(0, p.lo), p.hi)

    def exp(self):
        return I(exp_endpoint(self.lo).lo, exp_endpoint(self.hi).hi)

    def lower(self):
        return F(self.lo, S)

    def upper(self):
        return F(self.hi, S)


def point(x):
    if isinstance(x, I):
        return x
    need(isinstance(x, F) or type(x) is int, "exact rational required")
    return I((S*x.numerator)//x.denominator, up(S*x.numerator, x.denominator))


def segment(a, b):
    need(a<=b, "bad segment")
    return I(point(a).lo, point(b).hi)


def exp_endpoint(a):
    """Taylor degree 26 at a/(32S), followed by five exact interval squarings."""
    need(abs(a) <= 16*S and 2*S < (1<<27)*factorial(27), "exp remainder")
    lo = hi = S
    for j in range(26,0,-1):
        u, v = a*lo, a*hi
        b = S*32*j
        lo, hi = S+min(u,v)//b, S+up(max(u,v),b)
    # The entire tail is below one unit.
    e = I(lo-1, hi+1)
    for _ in range(5):
        e = e.square()
    return e


def generated():
    rows = []
    for j in range(128):
        r = 4 + F(j,128)
        b = F(3,5)*r if j%2 else F(0)
        rows.extend([[str(CENTER+r*s),str(b),1] for s in (-1,1)])
    return {"k":2, "q":128, "sites":rows}


def inputs(root):
    data = json.loads((root/"purity.json").read_text())
    need(json.dumps(data,sort_keys=True) == json.dumps(generated(),sort_keys=True),
         "different purity polynomial")
    proof = json.loads((root/"purity.proof.json").read_text())
    need(json.dumps(proof["input"],sort_keys=True) == json.dumps(data,sort_keys=True),
         "different saved input")
    slots = proof["certificate"]["slots"]
    need(len(slots)==2, "need two distinct rows")
    for count,row in slots:
        need(type(count) is int and count==1, "multiplicity")
        need(len(row)==256 and all(type(s) is int and s in (0,1) for s in row), "counts")
        need(sum(row)==128 and row[::2]==row[1::2], "whole pairs")
    need(all(u+v==1 for u,v in zip(slots[0][1],slots[1][1])), "inventory")
    return data


def logs(data):
    """Taylor coefficients of -log R - tau*y and the two older error bounds."""
    c = [point(0) for _ in range(ORDER+1)]
    gamma = penalty = quadratic = low = high = F(0)
    for x,h,_ in data["sites"][::2]:
        r = (F(x)-CENTER)**2
        b = F(h)**2
        g, s = 2*(r-b)/(r+b)**2, 1/(r+b)**2
        need(0 <= s*D <= g and g*D < 1 and r+b >= 16, "pair hypotheses")
        gamma += g
        penalty += max(s,g*g/(2*(1-g*D)))
        quadratic += g*g/2-s
        low += g*s
        high += g**3/(3*(1-g*D))+s*s*D/2-g*s
        prev, v = F(2), g
        for m in range(1,ORDER+1):
            c[m] = c[m]+point(v/m)
            prev, v = v, g*v-s*prev
    c[1] = c[1]-TAU
    lam = gamma-penalty*D
    need(lam>0 and 0<=TAU-gamma and quadratic>=low*D and high>=0, "aggregate signs")
    old = F(9,16)*penalty/lam**2+D*(TAU-gamma)
    need(ceil(10**6*old)==4386 and F(round(10000*gamma),10000)==TAU, "old reserve")
    e = sum(F(1,factorial(j)) for j in range(11))
    newer = max(quadratic*(2/(e*gamma))**2+high*(3/(e*gamma))**3,
                (TAU-gamma)/(e*gamma))
    need(ceil(10**6*newer)==851, "second-order reserve")
    return c


class Spectrum:
    def __init__(self, data):
        c = logs(data)
        q, p = D/16, ORDER
        self.coeff = [c,[j*c[j] for j in range(1,p+1)],
                      [j*(j-1)*c[j] for j in range(2,p+1)]]
        tails = [256*q**(p+1)/((p+1)*(1-q)),16*q**p/(1-q),
                 q**(p-1)*(p/(1-q)+q/(1-q)**2)]
        self.errors = [segment(-w,w) for w in tails]
        self.nodes = 0

    def values(self,X):
        """Return d, d', g, g', f, f', f'', d'' with derivatives in x."""
        z = X-CENTER
        y = z.square()
        vals = []
        for cs,e in zip(self.coeff,self.errors):
            a = cs[-1]
            for coeff in reversed(cs[:-1]):
                a = a*y+coeff
            vals.append(a+e)
        a,ap,app = vals
        G = (-TAU*y).exp()
        factor = (-a).exp()
        R = G*factor
        d = G*(1-factor)
        dy = -TAU*d+R*ap
        dyy = TAU**2*d+R*(app-2*TAU*ap-ap.square())
        dx = 2*z*dy
        dxx = 2*dy+4*y*dyy
        g = X*d
        gp = d+X*dx
        f = X*g
        fp = g+X*gp
        fpp = 2*d+4*X*dx+X.square()*dxx
        return d,dx,g,gp,f,fp,fpp,dxx

    @lru_cache(maxsize=4096)
    def at(self,x):
        return self.values(point(x))

    def cover(self,label,lo,hi,predicate):
        stack=[(F(lo),F(hi),0)]
        leaves = depth = 0
        while stack:
            a,b,n = stack.pop()
            need(n<52, (label,str(a),str(b),"unresolved"))
            self.nodes += 1
            m=(a+b)/2
            if predicate(self.values(segment(a,b)),self.at(m),m,segment(a-m,b-m)):
                leaves += 1
                depth = max(depth,n)
            else:
                stack.extend([(a,m,n+1),(m,b,n+1)])
        print(label,leaves,"cells, max depth",depth,flush=True)

    def cap(self,label,lo,hi,k,beta,bound):
        """Certify |F_k| + beta*(1-x) <= bound by a midpoint and a derivative."""
        def check(v,w,m,r):
            for sign in [-1,1]:
                enclosure = sign*w[k]+beta*(1-m) + r*(sign*v[k+1]-beta)
                if enclosure.upper() > bound:
                    return False
            return True
        self.cover(label,lo,hi,check)

    def scalar_maximum(self):
        # Reflection around 1/4 maps [1/4,1] inside [-1,1/4].
        l,h=F(-24,100),F(-22,100)
        threshold=F(835480,10**9)
        self.cap("scalar left",-1,l,0,0,threshold)
        self.cap("scalar right",h,CENTER,0,0,threshold)
        self.cover("scalar peak",l,h,lambda v,w,m,r:v[0].lo>0 and v[7].hi<0)
        need(self.at(l)[1].lo>0 and self.at(h)[1].hi<0,"scalar derivative")
        for _ in range(51):
            x=(l+h)/2
            t=self.at(x)[1]
            if t.lo>0:
                l=x
            elif t.hi<0:
                h=x
            else:
                raise ArithmeticError("unresolved scalar derivative")
        value=self.values(segment(l,h))[0]
        need(value.lower()>threshold,"scalar lower bound")
        print("positive scalar peak",dec(segment(2*CENTER-h,2*CENTER-l),16),
              "bias",dec(value,17),flush=True)
        return value

    def minimum(self):
        """Find the largest negative bias magnitude, including its rank."""
        p=F(1,10**10)
        l0,l1,r0,r1=F(234,1000),F(2425,10000),F(2575,10000),F(266,1000)

        def floor_test(label,l,h,lower):
            def ok(v,w,m,r):
                return (w[4]+r*v[5]).lower()>lower
            self.cover(label,l,h,ok)

        # A negative entry uses more than 1/5 of the mass.
        self.cover("positive left tail",0,F(1,5),lambda v,w,m,r:v[0].lo>0)
        floor_test("global negative allowance",0,1,-F(176,100)*p)
        floor_test("negative allowance on left",F(1,5),CENTER,-F(145,100)*p)
        for a,b in [(F(1,5),l0),(l1,r0),(r1,1)]:
            floor_test("outside negative boxes",a,b,-F(112,100)*p)
        for a,b in [(l0,l1),(r0,r1)]:
            self.cover("strict convexity in negative box",a,b,
                       lambda v,w,m,r:v[6].lo>0)
        w=F(122,10000)
        need((2*(self.at(CENTER-w)[4]+self.at(CENTER+w)[4])).upper()<-F(64,10)*p,
             "negative witness")
        need(3*r0+l0>1,"three high coordinates")
        l,h=r0-CENTER,r1-CENTER
        need(l==CENTER-l1 and h==CENTER-l0,"reflected boxes")

        def slope(x):
            return self.at(CENTER+x)[5]-self.at(CENTER-x)[5]
        need(slope(l).hi<0 and slope(h).lo>0,"critical pair")
        for _ in range(47):
            t=(l+h)/2
            k=slope(t)
            if k.lo>0:
                h=t
            elif k.hi<0:
                l=t
            else:
                raise ArithmeticError("unresolved pair derivative")
        low=self.values(segment(CENTER-h,CENTER-l))
        high=self.values(segment(CENTER+l,CENTER+h))
        need(low[5].hi<0 and high[5].hi<0,"negative tangent slope")
        value=2*(low[4]+high[4])
        need((-value).lower()>F(64,10)*p,"negative stationary pair")
        print("rank 4 negative offset u",dec(segment(l,h),16),
              "negative bias magnitude",dec(-value,22),flush=True)
        return -value

    def verify(self):
        # Scalar and first spectral bounds.
        scalar = self.scalar_maximum()
        b = F(131,10**6)
        self.cap("small spectra",0,F(1,2),2,0,b)
        self.cap("one large eigenvalue",F(1,2),F(7,10),4,b,TARGET)
        self.cap("remaining mass",0,F(3,10),2,0,BETA)
        self.cap("left exclusion",F(7,10),L,4,BETA,TARGET)
        self.cap("right exclusion",H,1,4,BETA,TARGET)
        self.cap("global bound on core",L,H,4,BETA,TOP)
        self.cap("small coordinates",0,F(3,1000),2,0,DELTA)
        # beta*x - |f(x)| >= TOP-TARGET is the same signed upper bound.
        for a,z in [(F(3,1000),F(4,100)),(F(71,1000),1-L)]:
            self.cap("excluded residual size",a,z,4,BETA,BETA-(TOP-TARGET))
        self.cover("strict concavity of f on residuals",F(4,100),F(74,1000),
                   lambda v,w,m,r:v[4].lo>0 and v[5].lower()>DELTA and v[6].hi<0)
        self.cover("strict concavity of f on core",L,H,
                   lambda v,w,m,r:v[4].lo>0 and v[6].hi<0)
        # A concrete spectrum exceeds the threshold used to exclude the other cases.
        x = F(807744,10**6)
        need((self.at(x)[4]+3*self.at((1-x)/3)[4]).lower()>TARGET, "rank four witness")
        # The sum of the very small coordinates is below 1/400.
        need((TOP-TARGET)/(BETA-DELTA)<F(1,400), "tiny coordinates")
        need(2*F(71,1000)+F(1,400)<1-H and 5*F(4,100)>1-L, "possible counts")
        result = [self.maximum(n) for n in (3,4)]
        need(result[0][1].lo>result[1][1].hi, "wrong winning rank")
        return scalar,result[0][1]

    def maximum(self,m):
        def slope(x):
            return self.at(x)[5]-self.at((1-x)/m)[5]
        l,h=L,H
        need(slope(l).lo>0 and slope(h).hi<0,"critical point")
        for _ in range(47):
            t=(l+h)/2
            slope_t=slope(t)
            if slope_t.lo>0:
                l=t
            elif slope_t.hi<0:
                h=t
            else:
                raise ArithmeticError("unresolved derivative sign")
        X=segment(l,h)
        Y=segment((1-h)/m,(1-l)/m)
        value=self.values(X)[4]+m*self.values(Y)[4]
        print("rank",m+1,"peak x",dec(X,16),"bias",dec(value,17),flush=True)
        return X,value


def dec(x,digits):
    def fmt(m):
        return f"{m//10**digits}.{m%10**digits:0{digits}d}"
    return "["+fmt((x.lo*10**digits)//S)+", "+fmt(up(x.hi*10**digits,S))+"]"

def cost(data):
    """Independent rational upper and lower bounds on cyclic K squared."""
    # Scale every coordinate by 640. Input entries have multiplicity one.
    points = []
    for a,b,m in data["sites"]:
        a,b=F(a)*640,F(b)*640
        need(m==1 and a.denominator==b.denominator==1,"lattice")
        a,b=int(a),int(b)
        need(abs(a)-640>abs(b),"strict concavity")
        points.append((a,b))
    points.sort()

    def sample(row,x):
        # F is the squared modulus of a row. Accumulate its log derivative
        # using the product rule with one common squared-distance denominator.
        u=x.numerator*640
        n=x.denominator
        p,h=1,0
        for a,b in row:
            t=u-a*n
            q=t*t+(b*n)**2
            h=h*q+p*t
            p=p*q
        return F(p,(640*n)**(2*len(row))),F(2*640*n*h,p)

    def peak(row):
        l,h=F(-1),F(1)
        f,g=sample(row,l)
        if g<=0:
            return f,f
        f,g=sample(row,h)
        if g>=0:
            return f,f
        for _ in range(72):
            x=(l+h)/2
            f,g=sample(row,x)
            if g>0:
                l=x
            else:
                h=x
        need(2*abs(g)<1,"stationary enclosure")
        return f,f/(1-2*abs(g))

    full=sample(points,CENTER)[0]
    a,b=peak(points[::2])
    x,y=peak(points[1::2])
    lower,upper=a*x/full,b*y/full
    need(1<lower<=upper,"cost")
    return segment(lower,upper)


def log40():
    def ln(v):
        z=(v-1)/(v+1)
        m=42
        a=sum(2*z**(2*j+1)/(2*j+1) for j in range(m))
        tail=2*z**(2*m+1)/((2*m+1)*(1-z*z))
        return a,a+tail
    l,u=ln(F(2))
    a,b=ln(F(5,4))
    return 5*l+a,5*u+b


def trials(K2,bias):
    # The lower and upper enclosures must yield the same integer.
    low,high=log40()
    need(0<=bias.lower()<=bias.upper()<F(1,40),"bias margin")
    a=ceil(2*low*K2.lower()**2/(F(1,40)-bias.lower())**2)
    b=ceil(2*high*K2.upper()**2/(F(1,40)-bias.upper())**2)
    need(a==b,"ambiguous ceiling")
    return a


def run(root):
    data=inputs(root)
    test=Spectrum(data)
    scalar,spectral=test.verify()
    negative=test.minimum()
    print("interval cells tested",test.nodes)
    K2=cost(data)
    print("cyclic squared cost",dec(K2,16))
    high=F(up(spectral.hi*10**17,S),10**17)
    neg=F(up(negative.hi*10**17,S),10**17)
    offset=(high-neg)/2
    corrected=(high+neg)/2
    ideal_offset=(spectral-negative)*F(1,2)
    ideal_reserve=(spectral+negative)*F(1,2)
    print("minimax offset",dec(ideal_offset,19))
    print("minimax reserve",dec(ideal_reserve,19))
    print("rounded additive offset",dec(point(offset),17))
    rows=[]
    for key,bias in [("original",point(F(4386,10**6))),
                     ("quadratic",point(F(851,10**6))),
                     ("scalar",scalar),("spectral",spectral),("shifted",point(corrected))]:
        cyclic=trials(K2,bias)
        unit=trials(point(1),bias)
        # Verify the same integers with the displayed upward reserves.
        reserve=F(up(bias.hi*10**17,S),10**17)
        need(cyclic==trials(K2,point(reserve)) and unit==trials(point(1),point(reserve)),
             "use more digits for the printed reserve")
        rows.append((key,cyclic,unit))
        print(key,"reserve",reserve,"cyclic",cyclic,"unit",unit,
              "unit copies",2*unit,"unit walk calls",512*unit)
    need(rows[0]==("original",33586502000,17363),"original budget")
    need(rows[-1][1:]==(trials(K2,ideal_reserve),trials(point(1),ideal_reserve)),
         "the rounded correction changes a trial ceiling")
    return rows


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,default=Path(__file__).resolve().parent.parent/"polish",
                        help="directory containing purity.json and purity.proof.json")
    run(parser.parse_args().root)
