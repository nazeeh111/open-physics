"""Negative controls for the Gaussian transition certificate."""
from kernel_game import certify


def reject(data, expected):
    try:
        certify(data)
    except ValueError as err:
        if str(err) == expected:
            return
        raise
    raise ArithmeticError("accepted corrupted certificate")


def main():
    data = dict(order=2, den=1, lower=[1, 2], upper=[1, 1])
    reject(data, "mass bracket")
    reject(dict(data, lower=[0, 0]), "weights")
    reject(dict(data, upper=[-1, 5]), "weights")
    reject(dict(data, upper=[False, 2]), "weights")
    reject(dict(data, lower=[1]), "weights")
    reject(dict(data, den=0), "sizes")
    reject(dict(data, order=513), "sizes")
    reject(dict(data, score=1), "certificate fields")
    print("Rejected eight malformed or insufficient mass witnesses")


if __name__ == "__main__":
    main()
