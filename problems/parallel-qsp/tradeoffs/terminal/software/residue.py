"""Checks for the vertical-bisector and rounded count arguments."""

from fractions import Fraction as Q
from random import Random


def require(condition, text):
    if not condition:
        raise ArithmeticError(text)


def bisector():
    cases = 0
    for j in range(-128, 129):
        a, b = Q(1, 2), Q(j, 13)
        orig = a * a + b * b
        real, imag = a / orig, -b / orig
        norm = real**2 + imag**2
        require(2 * real == norm, "first reciprocal moment")
        require(real**2 - imag**2 == norm**2 / 2 - norm, "second reciprocal moment")
        for i in range(33):
            x = Q(i, 32)
            dist = (x - a) ** 2 + b * b
            require(dist == orig - x * (1 - x), "vertical log relation")
            require((dist == orig) == (i in (0, 32)), "extreme set")
            cases += 1
    print(f"{cases} exact bisector identities at 257 conjugate locations")


def grouped():
    rng = Random(230)
    rows = 0
    for width in range(17, 118):
        for _ in range(199):
            k = rng.randint(width, 1500 * width)
            q = rng.randint(2, 10000000)
            n = k * q + rng.randrange(k)
            start = rng.randrange(k - width + 1)
            size = ((start + width) * n) // k - (start * n) // k
            X = rng.randrange(n + 1)
            y = (size * X) // n
            for Y in (y, y + int((size * X) % n != 0)):
                require(abs(k * size - width * n) < k, "group size")
                require(abs(k * Y - width * X) <= 2 * k, "count ratio")
                d = min(
                    abs(k * (Y % width) - width * (X % k)),
                    k * width - abs(k * (Y % width) - width * (X % k)),
                )
                require(d <= 2 * k, "circular residue distance")
                rows += 1
    print(
        f"{rows} exact group residue comparisons, allowing both neighboring roundings"
    )


if __name__ == "__main__":
    bisector()
    grouped()
