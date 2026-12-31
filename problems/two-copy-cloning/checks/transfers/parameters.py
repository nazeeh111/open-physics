"""Recompute all numerical inequalities in the trace argument over the rationals."""

from fractions import Fraction as Q
from math import comb


def require(condition, purpose):
    if not condition:
        raise ArithmeticError(purpose)


def coefficients(poly, a, b, degree):
    """Convert samples at equally spaced points to Bernstein coefficients."""
    rows = []
    for j in range(degree+1):
        t = Q(j, degree)
        row = [comb(degree, i)*t**i*(1-t)**(degree-i) for i in range(degree+1)]
        rows.append(row + [poly(a + t*(b-a))])
    for j in range(degree+1):
        pivot = rows[j][j]
        require(pivot != 0, "Bernstein interpolation pivot")
        rows[j] = [x/pivot for x in rows[j]]
        for i in range(degree+1):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j], strict=True)]
    result = [r[-1] for r in rows]
    for j in range(1, degree+2):
        t = Q(2*j-1, 2*degree+2)
        value = sum(x*comb(degree, i)*t**i*(1-t)**(degree-i) for i, x in enumerate(result))
        require(value == poly(a+t*(b-a)), "independent interpolation node")
    return result


def floor_unit(x, unit):
    return x.numerator*unit//x.denominator


def verify():
    def polynomial(s):
        return s**3-2*s**2-17*s+2

    sl, sh = Q("5.19704249"), Q("5.19704250")
    require(polynomial(sl) < 0 < polynomial(sh), "root bracket")
    # The derivative is 38+26t+3t² at s=5+t.
    vl, vh = sl/2-1, sh/2-1
    gl, gh = 4/(sh-1), 4/(sl-1)
    ul, uh = vl-gh, vh-gl
    w, lam, V = Q(".211"), Q(".975"), Q("1.58")
    nl = (1+V)*vl/(1+vl)
    nh = (1+V)*vh/(1+vh)
    require(Q("1.59852") < vl < vh < Q("1.59853"), "v")
    require(Q(".64546") < ul < uh < Q(".64548"), "u")
    require(Q(".95305") < gl < gh < Q(".95306"), "gamma")
    require(Q("1.58712") < nl < nh < Q("1.58713"), "nu")
    require(nl/V > Q("1.0045"), "sigma")
    require(0 < w < ul and vh/(1+vh) < lam, "cap")
    require(ul > nh/(1+V) and gl-uh > nh/(1+V)**2, "upper branch")
    require((uh/gl)**2 < Q(".46") and gh**2/ul-ul < Q(".763") <
            nl/(1+V*Q(".46")), "lower branch")
    require(gh**2*((w+nh/4)/(ul+nh/4))**2 < lam*w*(1+4*w/nh), "slope")
    require(0 < lam*w*(1+4*w/nl) < gl**2, "large parameter")
    require((vl-nh)/((1+vh)*(1+V)) > Q(1, 600), "residual")
    require(2*(18+56+141)+9 <= 440 and 40**2*22 < 14**4, "rounding")
    out = []
    for i, (a, b) in enumerate(zip([Q(1, 2), Q(3, 4), Q(9, 10)],
                                   [Q(3, 4), Q(9, 10), Q(1)], strict=True)):
        slope, intercept = ((Q(".38"), Q(".0902")) if i == 0
                            else (Q(".4203"), Q(".0621")))
        require(slope**2+intercept**2*nh/w < lam*w, "affine lower bound")
        require(Q(".64546")/4 > lam*w/Q("1.58712"), "positive bracket")

        def poly(z):
            return ((Q(".64546")-w)*(Q("1.0045")*z*z*(1-z)**2+
                    Q(".64546")*z*z-lam*w/Q("1.58712")) -
                    ((Q(".95306")-slope)*z-intercept)**2)

        row = coefficients(poly, a, b, 4)
        require(min(row) > Q(".00008"), "quartic positivity")
        out.append([floor_unit(x, 10**6) for x in row])
    return out


if __name__ == "__main__":
    for row in verify():
        print(*row)
    print("All rational inequalities passed. Rows are rounded down in millionths.")
