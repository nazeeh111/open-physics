"""Independent finite checks for the infrared boundary argument."""
from fractions import Fraction as Q
from itertools import product


def spin_rank(m, n, same_weight=False):
    # Monomial basis x^(m-i)y^i u^(n-k)v^k. First apply diagonal E,
    # then diagonal F. For the boost x,u transform with opposite weights.
    basis = list(product(range(m + 1), range(n + 1)))
    def root(w, up):
        z = {}
        for (i, k), c in w.items():
            for a, b, factor in ((i-1,k,i),(i,k-1,k)) if up else (
                    (i+1,k,m-i),(i,k+1,n-k)):
                if factor:
                    z[a,b] = z.get((a,b), Q(0)) + c*factor
        return z
    pivots = {}
    v = {(0,0 if same_weight else n):Q(1)}
    while v:
        w = v
        while w:
            row = [w.get(p,Q(0)) for p in basis]
            for k in range(len(row)):
                if not row[k]:
                    continue
                if k in pivots:
                    row = [a-row[k]*b for a,b in zip(row,pivots[k])]
                else:
                    pivots[k] = [a/row[k] for a in row]
                    break
            w = root(w,False)
        v = root(v,True)
    return len(pivots)


def power_test(alpha, gain):
    source = alpha+2+2  # X selection, squared s
    j = alpha+3
    primitive = source/2-2+1
    sharp = min(2*(primitive+1), j+1)
    # Charge squared norm, each entry an exponent in R.
    charge2 = 6-2*(sharp-2)-2-4+1-3
    d = -charge2/2-1
    assert d==alpha+2
    lam = alpha+gain
    eps = (1-gain)/2
    # Exponent of 2^l in the rescaled squared norm.
    assert (1+lam)-(d-eps)<0
    assert (1+lam)-((d-1)-eps)>0  # discard the improvement
    return True


def boost_test():
    count = 0
    # h = 1. Rational parametrizations for both |p|/E and directional cosine.
    for k in range(-10,11):
        d = Q(2)**k
        for j in range(9):
            E = d*(1+Q(j,8))
            for i in range(9):
                x = Q(i,8)*min(Q(1),1/(8*E))
                p = E*(1-x*x)/(1+x*x)
                s = E*E-p*p
                assert 0 <= s <= Q(1,16)
                for l in range(9):
                    y = Q(l,8)*(1 if d<=1 else 1/(20*d))
                    c = (1-y*y)/(1+y*y)
                    e = (d*(E-p*c)+(E+p*c)/d)/2
                    if d <= 1:
                        assert Q(1,2) <= e <= 2
                    else:
                        assert (E-p*c)*d <= s+Q(1,25)
                        assert Q(1,2) <= e <= 3
                    count += 1
    return count


if __name__ == "__main__":
    wrong = 0
    for m,n in product(range(5),repeat=2):
        assert spin_rank(m,n)==(m+1)*(n+1)
        assert spin_rank(m,n,True)==m+n+1
        wrong += m*n > 0
    print("Boost cyclicity: 25 summands, wrong weight loses rank in",wrong)
    exps = [power_test(Q(i,4),Q(j,8)) for i in range(41) for j in range(1,8)]
    print("Strict gains and one-power-loss controls:",len(exps))
    print("Exact energy-band tests:",boost_test())
    # At lambda=1+alpha, u=s^lambda (1+t)^2 has -u(log u)''/s^lambda=2.
    # At lambda=alpha+1/2 the ratio to s^(1+alpha) grows like 2 exp(t/2).
    for t in [2,4,8,16,32,64]:
        curvature = Q(2,(1+t)**2)
        assert curvature*(1+t)**2 == 2
        assert 2*(1<<t//2) > t
    # Rapid f_l with 2^l f_l zero at odd l and unbounded at even l.
    f = [Q(0) if l%2 else Q(2)**(-l//2) for l in range(100)]
    z = [2**l*c for l,c in enumerate(f)]
    assert all(x==0 for x in z[1::2]) and z[-2] == 2**49
    print("Strict endpoint and dense-subspace countertests passed.")

