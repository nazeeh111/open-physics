"""Check ordered growth with the boundary count at each short two-variable step."""
from collections import Counter
from functools import cache
from freedom import block, lower, star

if not __debug__:
    raise SystemExit("Enable assertions.")


@cache
def required(n, t):
    return lower(n, t)


@cache
def place(n, T, s, edges, marked, limit, d):
    """Find possible sizes of the boundary, permitting any consistent earlier counts."""
    outside = n-s
    for g in range(max(1, 3*s+1-2*edges), outside+1):
        i = outside-g
        for b in range(g//2+1):
            if 2*(g-b) > i:
                continue
            for k in range(marked, min(T, limit)+1):
                if 2*s+3*k+b > 2*edges+g:
                    continue
                if d == 4 or 3*(T-k) <= star(i)+2*(i//2)+b:
                    return True
    return False


@cache
def capacity(d, p):
    edges = block(d, p == 2)
    return edges, min(edges//3, max(a+min((d-(p == 2))//2, star(d)-3*a)
                                    for a in range(star(d)//3+1)))


def main():
    totals = Counter()
    def walk(n, cost, edges, t, sequence):
        if cost >= 11:
            totals['ordered'] += 1
            for T in range(14, t+1):
                if edges < required(n, T):
                    continue
                totals["orders with T"] += 1
                p, d = sequence[-1]
                if sequence[0][0] == 1 or (p == 2 and d <= 5):
                    totals["endpoints"] += 1
                    continue
                s = e = 3
                r = known = 1
                previous = None
                for p, d in sequence:
                    if p == 2 and d <= 4 and not place(n, T, s, e, known, r, d):
                        totals["boundary"] += 1
                        break
                    inc, cap = capacity(d, p)
                    if previous == (2, 3) and (p, d) == (1, 3):
                        inc -= 1
                    previous = (p, d)
                    s += d
                    e += inc
                    r += cap
                    known += int(p == 2 and d == 3)
                else:
                    assert e < required(n, T), (n, T, sequence)
                    totals["lost edge"] += 1
        for p in (1, 2):
            for d in range(3, 31-n):
                if cost+p+2*((30-n-d)//3) < 11:
                    break
                de, dt = capacity(d, p)
                walk(n+d, cost+p, edges+de, t+dt, sequence+((p, d),))
    walk(3, 0, 3, 1, ())
    assert totals["orders with T"] == sum(totals[k] for k in ("endpoints", "boundary", "lost edge"))
    print("Ordered enumeration", dict(totals))
    print("No surviving growth history with at least eleven variables.")


if __name__ == "__main__":
    main()
