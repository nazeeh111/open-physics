"""Check exported responses directly in rational coefficient space."""
from fractions import Fraction as Q
from math import lcm

from verify import positive_unit, require


def multiply(a, b):
    return [sum(a[j]*b[i-j] for j in range(max(0, i+1-len(b)), min(len(a), i+1)))
            for i in range(len(a)+len(b)-1)]


def inspect(poly, k, result):
    require(result["format"] == "pqsp-responses-1", "wrong response format")
    factors = result["factors"]
    require(len(factors) == k, "wrong number of responses")
    degrees = []
    squared = [Q(1)]
    cap = (len(poly)//2+k-1)//k
    for f in factors:
        a, b = zip(*((Q(x), Q(y)) for x, y in f["coefficients"]))
        d = len(a)-1
        require(d == f["degree"] and d <= cap and (a[-1] or b[-1]), "response degree")
        modulus = [x+y for x, y in zip(multiply(a, a), multiply(b, b))]
        squared = multiply(squared, modulus)
        unit = lcm(*(c.denominator for c in modulus))
        p = [-int(c*unit) for c in modulus]
        p[0] += unit
        # Prove 1-|F|^2 >= 0 on [0,1] and, by reflecting odd powers, on [-1,0].
        require(positive_unit(p) and positive_unit([x*(-1)**i for i, x in enumerate(p)]),
                "normalization not proven for an exported response")
        same = all(a[j] == b[j] == 0 for j in range(1-d%2, d+1, 2))
        require(same == f["definite_parity"], "incorrect parity")
        degrees.append(d if same else 2*d)
    require((max(degrees), sum(degrees)) == (result["depth"], result["queries"]),
            "resource mismatch")
    scale = Q(result["recovery_amplitude"])
    require(len(squared) == len(poly) and scale > 0, "incorrect recovered degree or scale")
    residual = sum(abs(x*scale-y) for x, y in zip(squared, poly))
    require(residual == Q(result["coefficient_bound"]), "incorrect residual")
    return scale, residual
