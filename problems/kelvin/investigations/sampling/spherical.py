"""Outward integer enclosures of the sphere-pair graph. Standard library only.

Radius R = 2s/h is an integer. The result is the weight per offset, indexed
by orbit. See sampling.tex for the integral identities.
"""
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import isqrt, prod
from collections import defaultdict

if not __debug__:
    raise RuntimeError('Use assertions')
P = 10**56


class Box:
    """Interval with integer endpoints divided by P."""
    __slots__ = ('l','u')

    def __init__(self,l,u):
        assert isinstance(l,int) and isinstance(u,int) and l <= u
        self.l,self.u = l,u

    def __add__(self,other):
        y = box(other)
        return Box(self.l+y.l,self.u+y.u)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.u,-self.l)

    def __sub__(self,other):
        return self + (-other)

    def __rsub__(self,other):
        return (-self) + other

    def __mul__(self,other):
        if isinstance(other,int):
            a,b = self.l*other,self.u*other
            return Box(min(a,b),max(a,b))
        t = self.l*other.l,self.l*other.u,self.u*other.l,self.u*other.u
        return Box(min(t)//P,-((-max(t))//P))

    __rmul__ = __mul__

    def __truediv__(self,other):
        if isinstance(other,int):
            assert other > 0
            return Box(self.l//other,-((-self.u)//other))
        assert other.l > 0
        return self * Box(P*P//other.u,-((-P*P)//other.l))

    def __rtruediv__(self,other):
        return box(other)/self

    def sqrt(self):
        assert self.l >= 0
        lo,hi = isqrt(self.l*P),isqrt(self.u*P)
        return Box(lo,hi+(hi*hi < self.u*P))

    def intersects(self,other):
        y = box(other)
        return max(self.l,y.l) <= min(self.u,y.u)

    def bounds(self,scale=10**16):
        return self.l*scale//P,-((-self.u*scale)//P)


@cache
def integer(n):
    assert isinstance(n,int)
    return Box(n*P,n*P)


def box(x):
    return x if isinstance(x,Box) else integer(x)


@cache
def root(n):
    return integer(n).sqrt()


def atan(x):
    """Six positive half-angle steps and an alternating series."""
    t = box(x)
    assert t.l >= 0
    for _ in range(6):
        t = t/(1+(1+t*t).sqrt())
    assert 32*t.u <= P
    # Through degree 39, first omitted term positive, at most 32^-41/41.
    assert P < 41*32**41
    z = -t*t
    y = integer(0)
    for k in range(39,0,-2):
        y = integer(1)/k + z*y
    return 64*(t*y + Box(0,1))


PI = 4*atan(1)
assert PI.bounds(10**19) == (31415926535897932384,31415926535897932385)


def log_small(x):
    z = (x-1)/(x+1)
    assert z.l >= 0 and 2*z.u <= P
    # 2*sum z^k/k through degree 191, 0 <= tail <= 8/(3*193*2^193).
    assert 8*P < 3*193*2**193
    y,zz = integer(0),z*z
    for k in range(191,0,-2):
        y = integer(1)/k + zz*y
    return 2*z*y + Box(0,1)


LOG2 = log_small(integer(2))


def log_positive(x):
    assert x.l >= P
    e = (x.l//P).bit_length()-1
    return e*LOG2 + log_small(x/(1<<e))


def asinh(y,a,d):
    # y >= 0, a > 0, d = sqrt(a^2+y^2).
    if y.u == 0:
        return integer(0)
    return log_positive((y+d)/a)


def directions(k):
    """All distinct signed permutations."""
    return {tuple(a*b for a,b in zip(t,p)) for t in set(permutations(k))
            for p in product((-1,1),repeat=3)}


def norm2(k):
    return sum(x*x for x in k)


def weights(R):
    """Return the weights of the linear interpolation of the pair law."""
    assert isinstance(R,int) and R > 0
    R2 = R*R

    @cache
    def arc(a,b,c):
        return PI/2 - atan(b/root(R2-a*a-b*b)) - atan(c/root(R2-a*a-c*c))

    @cache
    def line(a,b,c):
        # b times the integral of (a + sqrt(a^2+b^2+y^2))^-1.
        if not b:
            return integer(0)
        A = root(a*a+b*b)
        def primitive(y,d):
            return b*asinh(y,A,d) - 2*a*atan(b*y/((A+d)*(A+a)))
        return primitive(root(R2-a*a-b*b),integer(R))-primitive(integer(c),root(a*a+b*b+c*c))

    @cache
    def disk(a,b,c,p,q):
        # Integral on the clipped face x=a, divided by distance.
        if not p:
            if q:
                return disk(a,c,b,q,p)
            return (R-a)*arc(a,b,c)-line(a,b,c)-line(a,c,b)
        B = a*a+b*b
        top = root(R2-B)
        end = root(B+c*c)
        if q:
            return integer(R*(R2-B-c*c))/2 - (R**3-end*(B+c*c))/3
        if not B:
            return R*(top-c)-integer(R2-c*c)/2
        A = root(B)
        return R*(top-c)-(top*R-c*end+B*(asinh(top,A,integer(R))-asinh(integer(c),A,end)))/2

    @cache
    def flat(a,b,c,p,q):
        # Same clipped disk, with no inverse distance.
        t = R2-a*a-b*b
        Y = root(t)
        if not p:
            if q:
                return flat(a,c,b,q,p)
            return ((R2-a*a)*arc(a,b,c)-b*(Y-c)-c*(root(R2-a*a-c*c)-b))/2
        if q:
            return integer((t-c*c)**2)/8
        return (t*(Y-c)-(t*Y-c**3)/3)/2

    @cache
    def area(a,b,c):
        turn = atan(a*b/(R*root(R2-a*a-b*b)))
        turn += atan(b*c/(R*root(R2-b*b-c*c)))
        turn += atan(c*a/(R*root(R2-c*c-a*a)))
        return R2*(PI/2-turn)-R*(a*arc(a,b,c)+b*arc(b,c,a)+c*arc(c,a,b))

    @cache
    def moment(pairs):
        # Integral prod x_i^p_i / |x|, over x_i>=a_i and |x|<=R.
        (a,i),(b,j),(c,k) = pairs
        if a*a+b*b+c*c >= R2:
            return integer(0)
        degree = i+j+k
        if degree:
            edge = next(u for u in range(3) if pairs[u][1])
            (v,_),(w,l),(z,m) = pairs[edge:]+pairs[:edge]
            cap = R*flat(v,w,z,l,m)
        else:
            cap = area(a,b,c)
        for u in range(3):
            (v,p),(w,q),(z,r) = pairs[u:]+pairs[:u]
            if v:
                cap -= v**(p+1)*disk(v,w,z,q,r)
        ans = cap/(degree+2)
        assert ans.l > 0
        return ans

    def hat(k):
        # Key (a,p) is x^p 1_{x>=a} in the positive octant.
        terms = defaultdict(int)
        for a,sign in [(k-1,1),(k,-2),(k+1,1)]:
            terms[max(0,a),1] += sign
            terms[max(0,a),0] -= sign*a
        return [(pair,coef) for pair,coef in terms.items() if coef and pair[0]<R]

    def one(k):
        v = integer(0)
        for polar in product(*(hat(i) for i in k)):
            pairs,coefficients = zip(*polar)
            v += prod(coefficients)*moment(tuple(sorted(pairs)))
        return v*(2**k.count(0))/(2*R2*PI)

    data = {}
    for k in combinations_with_replacement(range(R+1),3):
        if norm2([max(i-1,0) for i in k]) >= R2:
            continue
        v = one(k)
        assert 0 < v.l <= v.u <= P and v.u-v.l < P//10**34
        data[k] = v
    for obj in (moment,area,line,arc,disk,flat):
        obj.cache_clear()
    return data


def check(R,table):
    totals = [integer(0)]*4
    count = 0
    for k,v in table.items():
        for x,y,z in directions(k):
            count += 1
            for i,w in enumerate((1,x,x*y,x*y*z)):
                totals[i] += abs(w)*v
    for t,u in zip(totals,(1,integer(R)/3,R*R/(3*PI),R**3/(10*PI))):
        assert t.intersects(u) and t.u-t.l < P//10**32
    print('R',R,'orbits',len(table),'offsets',count,'four moments enclose',
          'origin x10^16',table[0,0,0].bounds(),flush=True)


if __name__ == '__main__':
    for r in (1,2,3,4,5,6,8,12):
        check(r,weights(r))
