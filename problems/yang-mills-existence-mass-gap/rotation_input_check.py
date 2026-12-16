"""Finite independent constants and failure controls in the momentum norm proof."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F


def check_guard(count, width):
    with localcontext() as ctx:
        ctx.prec = 50
        pair = 0
        for j in range(count):
            assert (D(2)**j).sqrt() >= 1 + D(j)/3
            for k in range(width):
                jump = D(2)**14 * D(4)**j * (D(2)**(-j-1)+D(k))
                raw = 4*D(k+3).sqrt() - D("0.4")*jump.sqrt()
                target = -29 * D(k+1).sqrt() - 12*j
                assert raw < target, (j, k)
                pair += 1
        assert (2*D(2).sqrt()).exp() < 32
        assert 16*D(2).ln() < 12
        assert D(4).ln()/D(8).sqrt() > D("0.4")
        assert (D(2)**13).sqrt()*D("0.4") > 36
        assert 4*D(3).sqrt() < 7
        assert D("0.4")*(D(2)**12).sqrt() < 36
        assert D(2).sqrt() > D(4)/3
    print("High energy exponents", pair, "pairs, 50 decimal digits")


def constants():
    assert F(8,29**2)<1
    assert 32*F(22,7) < 2**7
    for j in range(40):
        lo = F(1,2**77)
        m = 32*lo*F(1,2**(8*j))
        raw = F(2**(63+8*j)) * (m*m + lo**2*F(1,2**(16*j)))
        assert raw <= m*F(1,2**8)
        assert 2*raw > m*F(1,2**8)
    print("Recurrence bounds hold at 40 rational test scales")
    print("Doubling the smallness threshold fails in the indicated induction at all 40 scales")


if __name__ == "__main__":
    check_guard(35,39)
    constants()
