"""Recover the coefficients of the weight tests by forward differences."""
from fractions import Fraction as F

def require(test):
    if not test:
        raise ArithmeticError("identity or sign test failed")

def rational_pair(d):
    # Horner's rule for value and derivative
    def horner(*coeff):
        a = b = 0
        for c in coeff:
            b, a = a + d*b, c + d*a
        return a, b
    L, Lp = horner(16384, 572519, 1922874, 1202984, 114064)
    N, Np = horner(99225, 1058400, 1905120, 725760, 40320)
    return L, Lp, N, Np

# Ten points identify the degree-at-most-nine derivative numerator.
for i in range(10):
    d = F(i, 9)
    L, Lp, N, Np = rational_pair(d)
    require(N*N - d*L*N + 2*d*(1-d)*(Lp*N-L*Np) == 1625702400*(1-d)**9)
    require(L-N == (1-d)*(73744 + 550968*d + 568722*d**2 + 82841*d**3))

def interpolate(values):
    # Forward-difference coefficients, basis binomial(t,k).
    lefts = []
    while values:
        lefts.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    # Convert to monomials by nested evaluation.
    out = [lefts.pop()]
    while lefts:
        k = len(lefts)-1
        # replace p(t) by lefts[k]+(t-k)/(k+1)*p(t)
        out = [(a-k*b)/(k+1) for a,b in zip([0]+out, out+[0])]
        out[0] += lefts.pop()
    return out

def verify_block(A,B,u,v,D):
    # H0 degree <= 6 and 4P0Q0-H0^2 degree <= 12 by the given formulas.
    def target(t):
        den = 100*(1+t)
        d = F(u+v*t,den)
        L,_,N,_ = rational_pair(d)
        a = N/L
        s = 1-d
        P = d*(1-A)*(1-B*a)
        Q = d*(1-B)*(1-A*a)
        H = P+Q-s*((A+B)*(a-d)-s)
        factor = A.denominator*B.denominator*L
        raw = factor*H if D == 6 else factor**2*(4*P*Q-H**2)
        return den**D*raw
    coeffs = interpolate([target(t) for t in range(D+1)])
    require(all(c.denominator == 1 and c > 0 for c in coeffs))
    for t in [F(-1,3), F(17,11), F(103)]:
        require(sum(c*t**i for i,c in enumerate(coeffs)) == target(t))
    print(u,v,D,int(min(coeffs)))
    return len(coeffs)

count = 0
for A,B,x,z,h,k,ch in [
    (F(76,77),F(23,27),F(69,73),F(4,27),30,44,(F(10861,11242),0,F(23,54))),
    (F(24,25),F(323,359),F(16,21),F(15,31),25,42,(F(452,525),F(4269,22258),F(323,718)))
]:
    require(0 <= B <= A <= 1)
    for u,v,D in [(0,h,6),(h,k,12),(k,50,12),(50,75,12),(75,100,6)]:
        count += verify_block(A,B,u,v,D)
    require(0 <= z <= x <= 1 and (2-x-z)**2 == (x-z)**2 + 4*x*z/3)
    m,c,y = (A+x)/2, (z+B-1)/2, B/2
    require((m,c,y) == ch)
    threshold = (1-m)/(c or y)
    margin = m + (c*F(29,40) if c else y*F(2,25)) - 1
    require(margin>0)
    if c:
        require(threshold == F(1624834,2241225))
    print('bound',m,c,y,'threshold',threshold,'margin',margin)
require(count == 106)
print(count, 'strictly positive coefficients')
