"""Small exact linear programs with checkable primal and dual certificates.

minimize c.x subject to A.x <= b, x >= 0. Two-phase tableau with Bland pivots.
The verification function does not use the simplex code.
"""
from fractions import Fraction as Q


class Unbounded(ArithmeticError):
    """The objective can decrease without bound."""


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def verify(a, b, c, record):
    m, n = len(b), len(c)
    if len(a) != m or not m or not n or any(len(row) != n for row in a):
        raise ValueError("invalid dimensions")
    if not isinstance(record,dict):
        raise ValueError("certificate must be an object")
    fields = {"status","multipliers"}
    if record.get("status") == "optimal":
        fields.update(("lower","masses_and_offsets"))
        if not isinstance(record.get("lower"),str):
            raise ValueError("certificate objectives must be rational strings")
    if set(record)!=fields:
        raise ValueError("unexpected certificate fields")

    def vector(seq):
        if not isinstance(seq,list) or any(type(t) is not str for t in seq):
            raise ValueError("expected a list of rational strings")
        return list(map(Q,seq))

    y = vector(record['multipliers'])
    if len(y) != m or min(y) < 0:
        raise ValueError("invalid multipliers")
    coef = [dot(col, y) for col in zip(*a)]
    bound = -dot(b, y)
    if record['status'] == 'inconsistent':
        if min(coef) < 0 or bound <= 0:
            raise ValueError("no contradiction demonstrated")
        return None
    if record['status'] != 'optimal' or min(u+v for u,v in zip(c,coef)) < 0:
        raise ValueError("invalid dual inequality")
    x = vector(record['masses_and_offsets'])
    if len(x) != n or min(x) < 0 or any(dot(row,x) > rhs for row,rhs in zip(a,b)):
        raise ValueError("invalid primal point")
    if bound != Q(record['lower']) or bound != dot(c,x):
        raise ValueError("a primal-dual gap remains")
    return bound


def solve(a, b, c):
    m, n = len(b), len(c)
    bad = [i for i in range(m) if b[i] < 0]
    width = n+m+len(bad)
    basis, rows = [], []
    for i, orig in enumerate(a):
        sign = -1 if b[i] < 0 else 1
        line = [sign*Q(x) for x in orig]+[Q(0)]*(width-n)+[abs(Q(b[i]))]
        line[n+i] = Q(sign)
        basic = n+i if sign == 1 else n+m+bad.index(i)
        line[basic] = Q(1)
        rows.append(line)
        basis.append(basic)

    def pivot(i, j):
        row = [v/rows[i][j] for v in rows[i]]
        for k, other in enumerate(rows):
            if i != k and other[j]:
                rows[k] = [v-other[j]*u for u,v in zip(row,other)]
        rows[i], basis[i] = row, j

    def maximize(cost):
        while True:
            cb = [cost[i] for i in basis]
            rc = [cost[j]-dot(cb, [row[j] for row in rows]) for j in range(len(cost))]
            j = next((j for j,r in enumerate(rc) if r > 0), None)
            if j is None:
                return [-z for z in rc[n:n+m]]
            choices = [(row[-1]/row[j],basis[i],i) for i,row in enumerate(rows) if row[j] > 0]
            if not choices:
                raise Unbounded("unbounded problem")
            pivot(min(choices)[2], j)

    if bad:
        y = maximize([Q(0)]*(n+m)+[Q(-1)]*len(bad))
        if dot(b,y) < 0:
            cert = {'status':'inconsistent', 'multipliers':list(map(str,y))}
            verify(a,b,c,cert)
            return cert
        for i,j in enumerate(basis):
            if j >= n+m:
                pivot(i, next(k for k in range(n+m) if rows[i][k]))
    y = maximize([-Q(z) for z in c]+[Q(0)]*m)
    x = [Q(0)]*n
    for row,i in zip(rows,basis):
        if i < n:
            x[i] = row[-1]
    cert = {'status':'optimal', 'lower':str(dot(c,x)),
            'multipliers':list(map(str,y)), 'masses_and_offsets':list(map(str,x))}
    verify(a,b,c,cert)
    return cert
