"""Exact polynomial identities for the two formulations, with no dependencies."""
from collections import defaultdict


class P(dict):
    def __init__(self, x):
        if isinstance(x, int):
            x = {'': x}
        if isinstance(x, str):
            x = {x: 1}
        super().__init__((m, k) for m,k in x.items() if k)

    def __neg__(self):
        return P({m: -k for m,k in self.items()})

    def __add__(self, other):
        c = defaultdict(int, self)
        for m,k in P(other).items():
            c[m] += k
        return P(c)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        c = defaultdict(int)
        for a,i in self.items():
            for b,j in P(other).items():
                c[''.join(sorted(a+b))] += i*j
        return P(c)

    __rmul__ = __mul__

    def __pow__(self, n):
        result = P(1)
        for _ in range(n):
            result *= self
        return result


def zero(label, poly):
    if poly:
        raise ValueError(label, poly)
    print(label, "ok")


q,b,D,E,d,e,c,M = map(P,"qbDEdecM")
p, h = 1-q, 1-b
a, delta = p*h, q*h  # a=u^2;  b=v^2; delta=1-s
s = a+b
A = q*D+2*p*E
W = delta*D+2*s*E
B = h*d+2*b*e
H = D*W-c*q*B*A
V = D-c*q*d

# Hessian of M divided by 2, times delta^2. Mixed coefficient multiplies uv.
uu = delta*D + 2*a*E
vv = delta*D + 2*b*E - c*q**2*B
uv = 2*E
minor = uu*vv-a*b*uv**2
zero("coordinate map", 1-s-delta)
zero("middle entry", uu-h*A)
zero("bottom minor", minor-delta*H)
zero("Schur mixed", V*A - 2*p*D*E - q*(D**2-c*d*A))
zero("Schur diagonal", H - h*(D-c*q*d)*A - 2*b*(D*E-c*q*e*A))

# Expand the 3x3 determinant, scaled by delta^4. The first row consists
# of M and the gradient (2uD,2vV)/delta. Clear the denominator algebraically.
full = M*minor - 4*a*D**2*vv - 4*b*V**2*uu + 8*a*b*D*V*uv
G = H*M-4*s*D**3+4*c*q*(p*B+2*b*d)*D**2-4*c**2*q*b*d**2*A
zero("3x3 determinant", full-delta*G)
zero("agreement with Schur", G*A - H*(M*A-4*p*D**2) + 4*b*q*(D**2-c*d*A)**2)
zero("axis scalar", s*A-p*W-b*q*D)
zero("axis determinant", G*W - H*(M*W-4*s*D**2)
     -4*c*q*b*((2*d*D**2-c*d**2*A)*W-q*B*D**3))

s = P("s")
delta = 1-s
W = 1-2*delta*D
L = 1-(3-s)*D  # 2s delta D'
zero("r derivative", D*W**2-4*(delta*D**2+D*L)*W
     +4*delta*D**2*(2*s*D-L)-D*(8*D-3))
zero("r minimum", (4-3*s)*(1+3*s)-9*s*delta-4)
