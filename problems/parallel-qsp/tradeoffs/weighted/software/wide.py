"""Rational checks for the full count range and the outlier estimates."""
from fractions import Fraction as Q
from functools import lru_cache


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


@lru_cache(None)
def exp_bounds(x):
    require(0 <= x <= 20, "exponential test domain")
    term = value = Q(1)
    for j in range(1, 77):
        term *= x/j
        value += term
    return value, value + term*x/77/(1-x/78)


def below_exp(a,x):
    require(a < exp_bounds(x)[0], "lower exponential bound")


def above_exp(a,x):
    require(a > exp_bounds(x)[1], "upper exponential bound")


def main():
    q, S = 512, 1023
    B = Q("1.009")
    require(B**S > Q("7.1")*(S+1), "trial parameter")
    require(B/(1+B) < Q(".5023"), "trial root")
    require(1/(Q(".28")*Q(".5023"))-Q(1,S+1) > Q("7.1"), "denominator")
    below_exp(1/Q(".28"), Q("1.28")-Q(1,2*S))
    print("Repeated-root trial passed at S =",S)

    # Squared inequality with 1/e < 1/2.
    above_exp(Q("7.1")*q/64, Q("3.02"))
    for a in [Q(1,3),Q(2,5),Q(1,2)]:
        h = Q("1.35") if a==Q(1,3) else Q("1.55")
        lo = Q("2.065") if a==Q(1,3) else Q("2.18")
        hi = Q("2.065") if a==Q(1,3) else Q("2.17")
        above_exp(Q("7.1")*q/a,lo/(a*(1-a)))
        below_exp(4,hi-(q-1)*h/(2*(q-1-2*h)))
        print("Short-interval bound and candidate separated at",a)
    require(Q("1.014")**(q-1)>2*(q-1)/Q("1.35"), "endpoint regime")
    require(2*Q("1.014")/Q("2.014")*(q-1)/(q-2*Q(".76"))<Q("1.01"),"power estimate")
    require(Q("2.02")/Q("1.35")<Q(3,2), "loss in a packet")
    require(Q("2.02")*Q(2,3)/Q("1.35")<1, "three packets")
    require(Q("2.02")*Q(".76")/Q("1.55")<1, "remaining counts")
    above_exp(25,3*Q(q,q-1))
    below_exp(4,Q(3,2))
    print("Endpoint comparisons passed at q =",q)

    require(Q(13,5)**3>16, "elementary lower test")
    require(Q(8,25)*(1+Q(8,25))>Q(27,64), "elementary trial")
    e=exp_bounds(Q(1))[1]
    require((Q(8,9)*(1+e)*2)**5 < 24**3, "q >= 3")
    require((3*(1+e))**5 < 24**4, "q=2 and d>=3")
    A=Q(728,27)
    require(((A-1)**2/(4*A))**3<16**2,"d=q=2")
    require((4**2*Q(4,3)**3)**3 < 16**4, "binary boundary at q=2")
    require((4**2*e)**5 < 24**6, "binary boundary at q=3")
    require((8*Q(3,4)**4)**4>36,"binary tail")
    print("One-outlier and binary comparisons passed")


if __name__=="__main__":
    main()
