"""Check the coordinate score and quantitative margins of the finite restriction."""

from fractions import Fraction as F


def require(b):
    if not b:
        raise ArithmeticError("finite comparison")


def main():
    side = 2048
    k = side * (side + 1)
    b = [k - j * (j + 1) for j in range(side + 1)]
    den = sum((2 * j + 1) * u * u for j, u in enumerate(b))
    num = 2 * sum((j + 1) * u * w for j, (u, w) in enumerate(zip(b, b[1:])))
    require(b[-1] == 0 and 3 * den == k * k * (k + 1) and den - num == k * k)
    r = F(num, den)
    v = F(173, 250)
    floor = F(691999, 10**6)
    cap = F(53279524261, 96096000000) + F(38392636, 10**8) * F(3, 4)
    require(cap < F(843, 1000))
    require(r * r > F(68, 100))
    require(v * r * r - floor > F(1, 10**8))
    require((v * r * r - floor) / (F(843, 1000) - floor) > F(69, 10**9))
    require((v - floor) / (F(843, 1000) - floor) > F(66, 10**7))
    print("Finite axis count", side**2, "degree-one multiplier", r)
    print(
        "Finite restricted margin",
        v * r * r - floor,
        "classical cap without symmetry",
        cap,
    )


if __name__ == "__main__":
    main()
