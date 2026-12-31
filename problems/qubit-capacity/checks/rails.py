"""Exact quadratic scores for the physical qubit channels, using only Python.

Sparse computational-basis matrices. Each nonzero entry lies in Q(sqrt(3)).
Discarded coordinates are only identically zero rows and columns. The code
constructs both output operators from the physical damping rule. It does not
replace a rail register by an assumed erasure channel.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

@dataclass(frozen=True)
class K:
    a: F
    b: F = F(0)

    def __bool__(self):
        return bool(self.a or self.b)

    def __neg__(self):
        return K(-self.a, -self.b)

    def __add__(self, rhs):
        rhs = field(rhs)
        return K(self.a + rhs.a, self.b + rhs.b)

    __radd__ = __add__

    def __sub__(self, rhs):
        return self + (-rhs)

    def __mul__(self, rhs):
        rhs = field(rhs)
        return K(self.a*rhs.a + 3*self.b*rhs.b, self.a*rhs.b + self.b*rhs.a)

    __rmul__ = __mul__

    def __truediv__(self, rhs):
        rhs = field(rhs)
        d = rhs.a**2 - 3*rhs.b**2
        return self * K(rhs.a/d, -rhs.b/d)

def field(x):
    return x if isinstance(x, K) else K(F(x))

zero = field(0)
one = field(1)
root = K(F(0), F(1))
qstar = F(4873, 20000)

def check(condition, message):
    if not condition:
        raise ValueError(message)

def inner(x, y):
    return sum((a*y.get(i, zero) for i,a in x.items()), zero)

def push(u, v, t):
    """Apply D(t) x A^r to |u><v|. A key is (qubit bit, excitation mask)."""
    result = {}
    h, f = (1+t)/2, (1-t)/2
    for (i,s),x in u.items():
        for (j,r),y in v.items():
            k = s.bit_count()
            check(k == r.bit_count(), "both codewords need the same weight")
            # Lost excitations must agree on bra and ket.
            lost = s & r
            while True:
                d = s ^ lost
                e = r ^ lost
                opts = [(i,j,t)] if i != j else [(i,i,h),(1-i,1-i,f)]
                for a,b,c in opts:
                    ij = ((a,d),(b,e))
                    result[ij] = result.get(ij,zero) + x*y*c*F(1, 2**k)
                if lost == 0:
                    break
                lost = (lost-1) & s & r
    return {ij:a for ij,a in result.items() if a}

def components(rho, c):
    graph = {}
    for i,j in (*rho, *c):
        graph.setdefault(i, set())
        graph.setdefault(j, set())
    for i,j in rho:
        graph[i].add(j)
    labels = {}
    for i in graph:
        if i in labels:
            continue
        group, queue = set(), [i]
        while queue:
            j = queue.pop()
            if j not in group:
                group.add(j)
                queue.extend(graph[j])
        key = tuple(sorted(group))
        for j in key:
            labels[j] = key
    return sorted({(labels[i],labels[j]) for i,j in c})

def solve(rows):
    # Exact elimination, with zero free coordinates if there is a kernel.
    m = len(rows)
    piv = {}
    for j in range(m):
        h = len(piv)
        s = next((i for i in range(h,m) if rows[i][j]), None)
        if s is None:
            continue
        rows[s],rows[h] = rows[h],rows[s]
        rows[h] = [a/rows[h][j] for a in rows[h]]
        for i in range(m):
            if i != h and rows[i][j]:
                rows[i] = [a-rows[i][j]*b for a,b in zip(rows[i],rows[h])]
        piv[j] = h
    check(all(not row[-1] for row in rows[len(piv):]), "inconsistent")
    return [rows[piv[i]][-1] if i in piv else zero for i in range(m)]

def sylvester(rho, c):
    z = {}
    for left,right in components(rho,c):
        keys = list(product(left,right))
        rows = []
        for i,j in keys:
            a = [(rho.get((i,k),zero) if j == l else zero) +
                 (rho.get((l,j),zero) if i == k else zero) for k,l in keys]
            rows.append(a + [c.get((i,j),zero)])
        z.update({ij:value for ij,value in zip(keys,solve(rows)) if value})
    return z

def multiply(a,b):
    out = {}
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            if j == k:
                ij = (i,l)
                out[ij] = out.get(ij,zero) + x*y
    return out

def identity(rho, c, z):
    out = multiply(rho,z)
    for ij,b in multiply(z,rho).items():
        out[ij] = out.get(ij,zero) + b
    return {ij:a for ij,a in out.items() if a} == c

def code(size):
    if size == 2:
        # |001> +- |110>, scaled by sqrt(2).
        return {(0,1):one,(1,2):one}, {(0,1):one,(1,2):-one}
    check(size == 6, "unsupported register")
    # Two rails for F, four for G. The basis is |a> |f> |a,f>.
    basis = lambda a,f,g: (a, (1<<f) | (1<<(2+g)))
    u = {basis(a,f,2*a+f): (root if a == f else one)
         for a,f in product(range(2), repeat=2)}
    return u, {basis(0,0,3):one}

def certificate(size,t):
    u,v = code(size)
    check(not inner(u,v), "orthogonality")
    unorm,vnorm = inner(u,u),inner(v,v)
    check(unorm == field(2 if size == 2 else 8), "pole norm")
    check(vnorm == field(2 if size == 2 else 1), "tangent norm")
    rho,c = push(u,u,t),push(v,u,t)
    check(sum(a for (i,j),a in rho.items() if i == j) == unorm, "trace")
    z = sylvester(rho,c)
    check(identity(rho,c,z), "Sylvester equation")
    check(not identity(rho,c,{}), "empty negative control")
    bad = dict(z)
    bad[next(iter(z))] += one
    check(not identity(rho,c,bad), "unit perturbation negative control")
    score = inner(c,z)/vnorm
    check(not score.b, "nonrational score")
    return score.a, z

def excess(size, t):
    if size == 2:
        return (t*t + 2*t*t/(1+t) - 1)/2
    return (3*t-2)*(2*t+1)/(4*(2+t))

def formula(size,t):
    if size == 2:
        z = {((i,s),(i,s)): field((1 if s == 1 else -1)*F(1,2))
             for i,s in product(range(2),(1,2))}
        z[((0,0),(0,0))] = field(t/2)
        z[((1,0),(1,0))] = field(-t/2)
        z[((0,1),(1,2))] = field(t/(1+t))
        z[((1,2),(0,1))] = field(-t/(1+t))
        return z
    a,b,g = t/(2*(2+t)),(2-t)/(6*(2+t)),(2+3*t)/(6*(2+t))
    return {((0,1),(1,2)):a*root, ((0,8),(1,4)):field(-a),
            ((1,32),(1,4)):b*root, ((0,32),(0,4)):g*root,
            ((0,32),(1,16)):field(a), ((0,33),(0,5)):root/3,
            ((1,33),(1,5)):root/3}

def polynomial_checks(size):
    # After multiplication by 1+t or 2+t, Z has degree at most 2.
    # rho and C have degree 1, so all cleared identities have degree <=3.
    u,v = code(size)
    for t in map(F, (0, F(1,3), F(2,3), 1)):
        rho,c = push(u,u,t),push(v,u,t)
        z = formula(size,t)
        check(identity(rho,c,z), "polynomial matrix certificate")
        score = inner(c,z)/inner(v,v)
        check(2*score-one == field(excess(size,t)), "cleared polynomial trace")
        q = (1-t)*F(3,4)
        if size == 2:
            check(excess(size,t) == (32*q**3-144*q**2+144*q-27)/(18*(2*q-3)),
                  "cleared cubic identity")
        else:
            p,r = (1+t)/2,(1-t)/2
            a,b,g = t/(2*(2+t)),(2-t)/(6*(2+t)),(2+3*t)/(6*(2+t))
            check(score == field((1+4*t*a+3*r*b+3*p*g)/4), "seven-entry trace")
            check(excess(size,t) == (1-4*q)*(9-8*q)/(4*(9-4*q)),
                  "cleared six-rail identity")

def main():
    for size in (2,6):
        polynomial_checks(size)
        print("Half-damping uses",size)
        for q in (F(1,16), F(1,5), qstar, F(1,4), F(1,3)):
            t = 1-F(4,3)*q
            score,z = certificate(size,t)
            margin = 2*score-1
            check(margin == excess(size,t), "wrong analytic formula")
            if size == 2:
                cubic = 32*q**3-144*q**2+144*q-27
                check(margin == cubic/(18*(2*q-3)), "wrong cubic")
            if q == qstar:
                check(margin > 0, "no strict margin")
            if q == F(1,4):
                check(margin == 0 if size == 6 else margin < 0, "boundary")
            print(f"  q={q}   2R-1={margin}   nonzero Z entries={len(z)}")
    print("All sparse equations and negative controls passed.")

if __name__ == "__main__":
    main()
