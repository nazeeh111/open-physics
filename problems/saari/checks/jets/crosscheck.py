"""Independent dyadic checks of four inertia jets and the expanding trajectory.

Run python3 -B crosscheck.py from this directory.
This checker imports none of the other implementations. Only the two data tables are used.
"""
from fractions import Fraction as F
from itertools import combinations
import json
from math import isqrt, comb
import sys

from pathlib import Path

BITS = 384
S = 1 << BITS
PAIRS = list(combinations(range(4), 2))


def ensure(condition, context):
    if not condition:
        raise ValueError(context)


class Ball:
    """(m + [-r,r])/2^384. Multiplication bounds the perturbations directly."""
    __slots__ = ('m', 'r')

    def __init__(self, m, r=0):
        self.m, self.r = m, r

    @property
    def lo(self):
        return self.m - self.r

    @property
    def hi(self):
        return self.m + self.r

    @property
    def norm(self):
        return abs(self.m) + self.r

    def __neg__(self):
        return Ball(-self.m, self.r)

    def __add__(self, y):
        if isinstance(y, int):
            return Ball(self.m + y*S, self.r)
        return Ball(self.m + y.m, self.r + y.r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if isinstance(y, int):
            return Ball(self.m*y, self.r*abs(y))
        prod = self.m*y.m
        m = prod >> BITS
        err = prod - (m << BITS) + self.norm*y.r + self.r*abs(y.m)
        return Ball(m, -((-err) >> BITS))

    __rmul__ = __mul__

    def __truediv__(self, n):
        ensure(isinstance(n, int) and n > 0, n)
        return ends(self.lo//n, -(-self.hi//n))

    def inv(self):
        ensure(self.lo > 0, self.lo)
        return ends(S*S//self.hi, -(-S*S//self.lo))

    def sqrt(self):
        ensure(self.lo > 0, self.lo)
        return ends(isqrt(self.lo*S), isqrt(self.hi*S)+1)


def ends(a, b):
    ensure(a <= b, (a, b))
    return Ball((a+b)//2, (b-a+1)//2)


def interval(x, y=None):
    a, b = S*F(x), S*F(x if y is None else y)
    return ends(a//1, -(-b//1))


def bracket(x, a, b):
    ensure(F(a)*S < x.lo <= x.hi < F(b)*S, (x.lo/S, x.hi/S, a, b))


class Jet:
    """Value, gradient, epsilon derivative, and mixed partials, in that order."""
    __slots__ = ('a', 'b', 'c', 'd')

    def __init__(self, a, b, c=None, d=None):
        self.a, self.b, self.c, self.d = a, b, c, d

    def __add__(self, y):
        if not isinstance(y, Jet):
            return Jet(self.a+y, self.b, self.c, self.d)
        b = [p+q for p,q in zip(self.b, y.b)]
        if self.c is None:
            return Jet(self.a+y.a, b)
        return Jet(self.a+y.a, b, self.c+y.c, [p+q for p,q in zip(self.d, y.d)])

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, Jet):
            a, b = self.a*y, [p*y for p in self.b]
            if self.c is None:
                return Jet(a, b)
            return Jet(a, b, self.c*y, [p*y for p in self.d])
        a = self.a*y.a
        b = [p*y.a+self.a*q for p,q in zip(self.b, y.b)]
        if self.c is None:
            return Jet(a, b)
        c = self.c*y.a+self.a*y.c
        d = [r*y.a+p*y.c+self.c*q+self.a*s
             for p,q,r,s in zip(self.b, y.b, self.d, y.d)]
        return Jet(a,b,c,d)

    __rmul__ = __mul__

    def __truediv__(self, n):
        a, b = self.a/n, [p/n for p in self.b]
        if self.c is None:
            return Jet(a, b)
        return Jet(a, b, self.c/n, [p/n for p in self.d])

    def unary(self, value, first, second):
        b = [first*p for p in self.b]
        if self.c is None:
            return Jet(value, b)
        d = [first*r + second*self.c*p for p,r in zip(self.b, self.d)]
        return Jet(value, b, first*self.c, d)

    def inv(self):
        y = self.a.inv()
        return self.unary(y, -(y*y), 2*y*y*y)

    def sqrt(self):
        y = self.a.sqrt()
        u = y.inv()
        return self.unary(y, u/2, -(u*u*u)/4)


def sub(a, b):
    return [p-q for p,q in zip(a,b)]


def dot(a, b):
    return sum(p*q for p,q in zip(a,b))


def det(u, v, w):
    return sum(u[j]*(v[j-2]*w[j-1]-v[j-1]*w[j-2]) for j in range(3))


def taylor(m, q, v, order):
    """Direct inertia coefficients. Force factor B obeys 2s B' + 3s' B = 0."""
    Q = [q, v]
    history = {pair: ([],[],[]) for pair in PAIRS}
    I = []
    rec = sum(m).inv()
    for n in range(order+1):
        acc = [[0]*3 for _ in range(4)]
        inertia = 0
        for i,j in PAIRS:
            d, s, B = history[i,j]
            d.append(sub(Q[n][i], Q[n][j]))
            sn = sum(dot(d[k], d[n-k]) for k in range(n+1))
            s.append(sn)
            inertia += m[i]*m[j]*sn
            if n+2 > order:
                continue
            if n == 0:
                B.append((sn*sn.sqrt()).inv())
            else:
                a = sum((2*n+k)*s[k]*B[n-k] for k in range(1,n+1))
                B.append((-a)*s[0].inv()/(2*n))
            for axis in range(3):
                b = sum(d[k][axis]*B[n-k] for k in range(n+1))
                acc[i][axis] -= b*m[j]
                acc[j][axis] += b*m[i]
        I.append(inertia*rec)
        if n+2 <= order:
            Q.append([[a/((n+2)*(n+1)) for a in row] for row in acc])
    return Q, I


def state(name, P, tab, fraction=1):
    zero = P[0]*0
    one = zero+1
    if name in ('increasing','decreasing'):
        a,b,c,p,q,x,y,z,w = P
        return ([one,one,p,q], [[zero,zero,one],[zero,zero,-one],[a,zero,zero],[b,c,zero]],
                [[x,y,zero],[-x,-y,zero],[zero,zero,z],[zero,zero,w]])
    if name == 'symmetric':
        a,b,z,c,d,w,ratio,x = P
        h=k=i=j=u=v=y=delta=zero
        e = F('1e-16')*fraction
    else:
        a,b,z,c,d,w,x,h,k,i,j,u,v,y = P
        e = F('1e-25')
        delta = zero+interval(F(tab['delta'])-e, F(tab['delta'])+e)
        ratio = zero+interval(F(tab['ratio'])-e, F(tab['ratio'])+e)
    eps = Jet(interval(0,e), zero.b, interval(1), zero.d)
    V = ((delta+2)/8).sqrt()+eps*x
    return ([one,one+delta,eps,ratio*eps], [[zero,zero,one],[zero,zero,-one],[a,b,h],[c,d,k]],
            [[V,zero,eps*y],[-V,zero,-eps*y],[i,j,z],[u,v,w]])


def evaljet(name, tab, width, grad, order, fraction=1):
    vals = list(map(F, tab[name]))
    d = len(vals) if grad else 0
    family = name in ('symmetric','distinct')
    P = []
    for i,x in enumerate(vals):
        a = interval(x-width,x+width)
        b = [Ball(int(i==j)*S) for j in range(d)]
        P.append(Jet(a,b,Ball(0),[Ball(0)]*d) if family else Jet(a,b))
    m,q,v = state(name,P,tab,fraction)
    if not family:
        ensure(min(y.a.lo for y in m)>0, 'positive masses')
    else:
        ensure(m[1].a.lo>m[2].a.hi and (name=='symmetric' or m[1].a.hi<S), 'heavy masses')
        bracket(m[3].c,'0.69','0.70')
    vol = det(*(sub(r,q[0]) for r in q[1:])).a
    approach = dot(sub(q[0],q[2]),sub(v[0],v[2])).a
    ensure(abs(vol.m)>vol.r and approach.hi<0, 'geometry')
    d14 = sub(q[0],q[3])
    ensure(dot(d14,d14).a.lo > F('1.237')**2*4*S,'shell ratio')
    I = taylor(m,q,v,order)[1]
    return [Jet(t.c, t.d) for t in I] if family else I

def precondition(J):
    """Rational row elimination. Verify the inverse against the midpoint exactly."""
    A = [[F(q.m,S) for q in row] for row in J]
    n = len(A)
    eye = [[F(int(i==j)) for j in range(n)] for i in range(n)]
    B = [a+e for a,e in zip(A,eye)]
    for k in range(n):
        v = next(i for i in range(k,n) if B[i][k])
        B[k],B[v] = B[v],B[k]
        row = [q/B[k][k] for q in B[k]]
        for j in range(n):
            if j != k:
                B[j] = sub(B[j], [B[j][k]*q for q in row])
        B[k] = row
    C = [r[n:] for r in B]
    ensure([[dot(r,c) for c in zip(*A)] for r in C]==eye, 'inverse')
    return [[interval(q) for q in row] for row in C]


def isolate(name,tab):
    # An independent existence check may use a smaller box within the pinned one.
    exponents = {'increasing':60, 'decreasing':60, 'distinct':15}
    orders = {'increasing':20, 'decreasing':20, 'symmetric':18, 'distinct':15}
    bounds = {'increasing':('2.09700975e-15','2.09700977e-15'),
              'decreasing':('-6.5575787e-12','-6.5575786e-12'),
              'symmetric':('7.85e-14','7.89e-14'),
              'distinct':('1.33738e-12','1.33739e-12')}
    radius = F('5.5e-10') if name=='symmetric' else F(1,10**exponents[name])
    step = 1 if name == 'distinct' else 2
    K = orders[name]
    print('solving',name,flush=True)
    # For each allowed epsilon, t*epsilon lies in [0,j*epsilon_max/4]
    # on quarter j of [0,1]. Average the four derivative enclosures.
    parts = 4 if name=='symmetric' else 1
    centers = [evaljet(name,tab,0,False,K,F(j,parts)) for j in range(1,parts+1)]
    values = evaljet(name, tab, radius, True, K)
    if name in ('increasing','decreasing'):
        # The exact printed decimals are distinguishable from a root.
        c2 = centers[0][2].a
        ensure(c2.hi<0, 'rounded center test')
        print('center I2 x 2^384',c2.lo,c2.hi,flush=True)
    resid = [sum(center[i].a for center in centers)/parts for i in range(step,K,step)]
    J = [x.b for x in values[step:K:step]]
    n = len(tab[name])
    ensure(len(resid)==len(J)==n and all(len(row)==n for row in J), 'dimension')
    C = precondition(J)
    correction = max(dot(row,resid).norm for row in C)
    norm = max(sum((dot(row,col)-int(i==j)).norm for j,col in enumerate(zip(*J))) for i,row in enumerate(C))
    print('correction/radius, slope', float(correction/(radius*S)),norm/S,flush=True)
    ensure(correction+radius*norm < radius*S, 'contraction')
    # Mean value form over the coordinate box for the first surviving coefficient.
    mid = sum(center[K].a for center in centers)/parts
    coeff = mid + Ball(0,interval(radius).hi)*Ball(sum(q.norm for q in values[K].b))
    print('first nonzero sign',K,coeff.lo/S,coeff.hi/S,flush=True)
    bracket(coeff,*bounds[name])


def enclosure(m,p,v,h):
    span = ends(0,h.hi)
    A = [[0]*3 for _ in range(4)]
    tube = [[x+span*y+Ball(0,(h*h).hi) for x,y in zip(q,u)] for q,u in zip(p,v)]
    for i,j in PAIRS:
        d = sub(tube[i],tube[j])
        s = dot(d,d)
        ensure(s.lo>S, 'separation bound')
        B = (s.sqrt()*s).inv()
        for l,dx in enumerate(d):
            A[i][l] -= B*dx*m[j]
            A[j][l] += B*dx*m[i]
    ensure(max(a.norm for row in A for a in row)<2*S,'acceleration bound')
    velocity = [[x+span*y for x,y in zip(q,a)] for q,a in zip(v,A)]
    # Subdivide for a tighter determinant and edge derivative enclosure.
    margins = []
    for j in range(8):
        t = ends(j*h.hi//8, (j+1)*h.hi//8)
        X = [[x+t*y+t*t*b/2 for x,y,b in zip(q,u,a)] for q,u,a in zip(p,v,A)]
        Y = [[x+t*b for x,b in zip(u,a)] for u,a in zip(v,A)]
        volume = -det(*(sub(r,X[0]) for r in X[1:])).hi
        speed = -dot(sub(X[2],X[0]),sub(Y[2],Y[0])).hi
        ensure(volume>0 and speed>0, 'orientation or edge')
        margins.append((volume,speed))
    return tube, velocity, margins


def inertia(m,p):
    bary = [dot(m,coord)*sum(m).inv() for coord in zip(*p)]
    return sum(mi*dot(sub(q,bary),sub(q,bary)) for mi,q in zip(m,p))


def propagate(tab):
    radius = F('1e-60')
    h = interval(F(1,16))
    ensure(h.r==0 and h.hi%8==0,'dyadic grid')
    m,p,v = state('increasing',[interval(F(x)-radius,F(x)+radius) for x in tab['increasing']],tab)
    start = inertia(m,p)
    geometry, signs = [], []
    for step in range(32):
        P,V,margins = enclosure(m,p,v,h)
        geometry.extend(margins)
        K = 40 if step<4 else 34
        q,i = taylor(m,p,v,K)
        R,J = taylor(m,P,V,K+1)
        # Taylor remainder from the full tube for the third time derivative of I.
        # Change to the Bernstein basis on the unit interval to limit
        # dependency. At zero first divide out the exact factor t^17.
        first = 20 if step==0 else 3
        c, power = [], interval(1)
        for k in range(first,K+2):
            coef = i[k] if k<=K else J[-1]
            c.append(coef*k*(k-1)*(k-2)*power)
            power = power*h
        D = len(c)-1
        lower = min(sum(c[k]*comb(j,k)/comb(D,k) for k in range(j+1)).lo
                    for j in range(D+1))
        ensure(lower>0, ('third derivative sign',step,lower/S))
        signs.append(lower)
        p = R[K]
        v = [[x*(K+1) for x in row] for row in R[K+1]]
        for k in range(K-1,-1,-1):
            p = [[x+h*r0 for x,r0 in zip(row,extra)] for row,extra in zip(q[k],p)]
            v = [[x*(k+1)+h*r0 for x,r0 in zip(row,extra)] for row,extra in zip(q[k+1],v)]
        diff = inertia(m,p)-start
        if step in (0,3,15,31):
            print('time, drift range', (step+1)/16,diff.lo/S,diff.hi/S,flush=True)
        if step == 15:
            bracket(diff,'1e-15','3e-15')
        if step == 31:
            bracket(diff,'1.12207e-9','1.12211e-9')
    print('Lower bounds shown as floats for negative determinant and negative edge dot product',
          *(min(column)/S for column in zip(*geometry)))
    print("Lower bounds shown as floats for I'''/t^17 to 1/16 and I''' thereafter", signs[0]/S,min(signs[1:])/S)
    print('I third derivative positive for 0<t<=2, orientation negative and edge 13 strictly shortening on [0,2].')


if __name__=='__main__':
    data = {name:Path(__file__).with_name(name).read_text() for name in ('roots.json','families.json')}
    tab = {key:x for txt in data.values() for key,x in json.loads(txt).items()}
    checked = set()
    for name in (sys.argv[1:] or ['increasing','decreasing','symmetric','distinct','propagate']):
        if name == 'propagate':
            if 'increasing' not in checked:
                isolate('increasing',tab)
            propagate(tab)
        else:
            isolate(name,tab)
        checked.add(name)
