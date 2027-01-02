"""Check the eight-root example with rational arithmetic only."""
from fractions import Fraction as F

B, b = F(8, 3), F(8, 11)
a, c = F(1, 43), F(8, 43)


def require(test):
    if not test:
        raise ArithmeticError("eight-root example failed")


def product(u):
    return B**6 * (1-u)**6 * (u-a) * (u-c) / ((1/b-a)*(1/b-c))


def residual(r, Z):
    s, z = 8-r, 1/Z
    return (r*(1-z**8)/(8*(1+z**r)))**r * (s*(1-z**8)/(8*(1+z**s)))**s / z**(r*s)


def main():
    require(product(1/b) == 1)
    for u in (F(0), F(29,344), F(15,43)):
        require(u==0 or (1-u)*(2*u-a-c) == 6*(u-a)*(u-c))
        require(abs(product(u)) < F(97,100))
        print("scaled point",u,"signed value",product(u))
    for v in (b*a,b*c):
        require(B*max(v,(b-v)**2/(4*b)) < 1-v)
        print("mixed packet peaks at one for root",v)
    for r,Z in [(1,F(7,4)),(2,F(13,8))]:
        require(residual(r,Z)>1 and Z**(2*r*(4-r)) <= F(13,8)**8 < B**4)
        print("minority count",r,"inverse parameter below",Z)
    print("balanced cost",B**4)


if __name__ == "__main__":
    main()
