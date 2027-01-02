"""Exact checks for the finite envelopes, transfer rules and figure data."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

counts = Counter()


def check(b, name):
    if not b:
        raise ArithmeticError((name, counts))
    counts[name] += 1


def part(d, m):
    a, j = divmod(d,m)
    return (m-j)*a*a+j*(a+1)**2


def grid(k,m):
    c = (2*(k-1)*m+3*m)//(3*m+1)
    return 4*k*c-3*c*c-part(c,m)


# Direct enumeration using only the definition of the two staircase sums.
for k in range(2,15):
    for m in range(1,k):
        peak, base = 0,0
        for digits in combinations(range(1,k), m):
            S = (0,) + digits
            b = [2*max(j for j in S if j <= x) for x in range(k)]
            base = max(base, sum(b))
            val = max(sum(max(x,4*(d-k*(j<d))) for j,x in enumerate(b))
                      for d in S)
            peak = max(peak,val)
            check(val <= grid(k,m), "all subsets")
        check(peak == grid(k,m) and base == k*k-part(k,m+1),
              "all subset optima")

for k in range(2,125):
    for m in range(1,k+4):
        val = max(4*k*d-3*d*d-part(d,m) for d in range(k//2,k))
        check(val == grid(k,m) and val*(3*m+1) <= 4*k*k*m,
              "discrete optimizer and upper power")

def finite_power(k, u):
    """Exact J_k(u) for an integer width and rational clearance exponent."""
    if type(k) is not int or k < 2 or not isinstance(u,(int,Q)) or not 0 <= u <= 1:
        raise ValueError("integer width >= 2 and rational exponent in [0,1] required")
    u = Q(u)
    result = Q(k*k//4,2*k)
    if 4*u <= 1:
        return result
    target = 4*k*u/(9*u-1)
    for parity in (0,1):
        # Nearest integer b of this parity in [0,k]. Break ties upward.
        j = (target - parity + 1) // 2
        b = parity + 2*min(max(j,0),(k-parity)//2)
        this = (u*b*(k-b) + (1-u)*Q(b*b//4,2))/k
        result = max(result,this)
    return result


# Exact finite upper assignment. A mark means the label is missing the
# extra copy from the first site. Scale all scores by 2kd at s=l/d.
def J(k, l, d):
    h = (k*k//4)*d
    vals = [(2*l*a*(k-a)+(d-l)*((k-a)**2//4),a) for a in range(k+1)]
    return max(h,max(vals)[0])


def mark_score(k,a,c,l,d):
    n = min(a,k-c)
    both = n*max(0,2*l*(a-k)+(d-l)*c)
    mark_only = (k-c-n)*(2*l*a+(d-l)*c)
    neither = (c-a+n)*2*l*a
    return both+mark_only+neither


for k in range(2,72):
    for l in range(17):
        d = 16
        J0 = J(k,l,d)
        h = k*k//4
        check(finite_power(k,Q(l,d)) == Q(J0,2*d*k),
              "nearest integer of each parity")
        best = max(2*l*a*(k-a)+(d-l)*c*(k-a-c)
                   for a in range(k+1) for c in range(k-a+1))
        check(J0 == max(d*h,best), "integer objective")
        check(max(d,2*l)*h <= J0 <= 2*d*h, "two endpoints")
        if k == 3:
            check(J0 == max(2*d,d+3*l), "width three")
        if 5*l <= d:
            joint = Q(1,8)
        else:
            joint = max(Q(1,8),Q(2*l*l,d*(9*l-d)))
        check(Q(J0,2*d*k*k) <= joint
              and joint-Q(J0,2*d*k*k) <= Q(1,4*k*k),
              "continuous maximum and finite grid error")
        if J0 > d*h:
            a = next(i for i in range(1,k//2+1)
                     if 2*l*i*(k-i)+(d-l)*((k-i)**2//4)==J0)
            c = (k-a+1)//2
            check(4*c>=k and a+c<=k and 4*l>d
                  and (d-l)*c<=2*l*(k-a), "lower calibration conditions")
            for p in range(k+1):
                r = max(p,a)
                score = 2*l*((k-p)*a+k*(r-a)) + (d-l)*c*max(k-p-c,0)
                check(score>=J0, "unbounded positive deficits")
        for a in range(k):
            for c in range(k):
                out = mark_score(k,a,c,l,d)
                check(out <= J0, "simultaneous allocation")
                if k <= 11:
                    labels = list(range(c,k))+list(range(c))
                    e = set(labels[:a])
                    act = sum(max(0,2*l*(a-k*(i in e))+(d-l)*c*(i>=c))
                              for i in range(k))
                    check(out == act, "direct assignment vector")

for k in list(range(2,1002)) + [10**120,10**120 + 1,2**1200 + 111]:
    check(finite_power(k,Q(1,2)) == Q((4*k*k)//7,4*k),
          "half-clearance exact exponent")
    check(Q(k,4) - finite_power(k,1) == Q(k % 2,4*k),
          "sharp odd-width rounding error")

# Figure 1 uses exactly 1/7 at rho=1/2. Figure 2 has ten labels.
check(Q(2,4)/Q(7,2)==Q(1,7) and J(3,1,2)==5, "figure law")
b = [max(j for j in (0,2,4,6) if j <= x) for x in range(10)]
top = [max(z,12*(x>=6)) for x,z in enumerate(b)]
check(b == [0,0,2,2,4,4,6,6,6,6] and sum(b)==36
      and sum(top)==60 and grid(10,3)==120, "figure staircase")
for key in sorted(counts):
    print(key, counts[key])
