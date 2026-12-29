"""Check the sharp product-start example on the full physical Hilbert space.

Run python3 -B checks/product.py. Only the standard library is required.
The operators tested are n sqrt(2) H and sqrt(2) C. The state vectors
are unnormalized and all numbers are Gaussian integers exactly within the
integer range of binary64.  Index order is block 1, block 2, auxiliary.
"""

from fractions import Fraction
from math import sqrt


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def combine(*summands):
    result = {}
    for multiplier, vector in summands:
        for key, value in vector.items():
            result[key] = result.get(key, 0) + multiplier * value
    return {key: value for key, value in result.items() if value}


def scale(multiplier, vector):
    return combine((multiplier, vector))


def linear(operator, vector):
    return combine(*((v, operator(*key)) for key, v in vector.items()))


def squared_length(vector):
    return sum((z.real * z.real + z.imag * z.imag) for z in vector.values())


def replay(n):
    mask = (1 << n) - 1
    logical = (0, mask)
    loads = [Fraction()] * (2 * n)
    for active in range(2):
        for r in range(n):
            for site in [active * n + j for j in range(n)] + [(1 - active) * n + r]:
                loads[site] += Fraction(1, n)
    check(all(value == Fraction(n + 1, n) for value in loads), ("g", n))

    def z(bits, r=0):
        return 1 - 2 * ((bits >> r) & 1)

    def term(active, r, bits1, bits2, auxiliary):
        # Pauli Y sends |s> to i(-1)^s |1-s>. Both logical operators
        # annihilate the complement of the repetition code.
        if active == 0 and bits1 in logical:
            return {(bits1 ^ mask, bits2, auxiliary): -1 + 1j * z(bits1) * z(bits2, r)}
        if active == 1 and bits2 in logical:
            return {(bits1, bits2 ^ mask, auxiliary): -1 - 1j * z(bits2) * z(bits1, r)}
        return {}

    def battery(bits1, bits2, auxiliary):
        return combine(
            *(
                (1, term(active, r, bits1, bits2, auxiliary))
                for active in range(2)
                for r in range(n)
            )
        )

    def charger(bits1, bits2, auxiliary):
        return {(bits1, bits2, auxiliary ^ 1): z(bits1) + 1j * z(auxiliary) * z(bits2)}

    for x in range(mask + 1):
        for y in range(mask + 1):
            for a in (0, 1):
                key = (x, y, a)
                basis = {key: 1}
                cx = charger(*key)
                check(linear(charger, cx) == scale(2, basis), ("C^2", key))
                # Check H^2 in all sectors, including invalid logical blocks.
                if x in logical and y in logical:
                    multiplier = 4 * n * n
                elif x in logical or y in logical:
                    invalid = y if x in logical else x
                    multiplier = n * n + (n - 2 * invalid.bit_count()) ** 2
                    check(multiplier <= 2 * n * n, ("invalid", key))
                else:
                    multiplier = 0
                hx = battery(*key)
                check(linear(battery, hx) == scale(multiplier, basis), ("H^2", key))
                for op, image in ((charger, cx), (battery, hx)):
                    for target, amplitude in image.items():
                        check(
                            op(*target).get(key, 0) == amplitude.conjugate(),
                            ("adjoint", op.__name__, key, target),
                        )
                for active in range(2):
                    for r in range(n):
                        image = term(active, r, *key)
                        check(
                            squared_length(image)
                            == (2 if key[active] in logical else 0),
                            ("term norm", key, active, r),
                        )

    initial = {(x, y, 0): 1 for x in logical for y in logical}
    final = linear(charger, initial)
    check(linear(battery, initial) == scale(-2 * n, initial), "ground")
    check(linear(battery, final) == scale(2 * n, final), "upper")
    check(squared_length(final) == 2 * squared_length(initial), "full transfer")
    commutator = combine(
        (1, linear(battery, final)), (-1, linear(charger, linear(battery, initial)))
    )
    check(commutator == scale(4 * n, final), "commutator")
    # Reverse the phase of the auxiliary state. There is then no gain.
    reversed_phase = {(x, y, 1): 1 for x in logical for y in logical}
    reversed_final = linear(charger, reversed_phase)
    check(
        linear(battery, reversed_final) == scale(-2 * n, reversed_final),
        "phase control",
    )
    print(
        f"L={n}  basis={2 * (mask + 1) ** 2:5d}  g={loads[0]!s:>3}  "
        f"peak/(g ||C||)={2 * sqrt(2) / float(loads[0]):.10f}"
    )


if __name__ == "__main__":
    for size in range(2, 7):
        replay(size)
    print("All sector, norm, load, transition and phase checks passed.")
