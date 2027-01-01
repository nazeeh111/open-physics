"""Small unordered partitions for STARTS.md. Costs 1 and 2 use distinct colours."""
from functools import cache
from freedomcheck import integer_partitions, f, full, lower

if not __debug__:
    raise SystemExit("Enable assertions.")


@cache
def possible_costs(sizes):
    # For a string of equal sizes put all cost-one blocks before cost-two.
    if not sizes:
        return ((),)
    out = []
    for suffix in possible_costs(sizes[1:]):
        for price in (1, 2):
            if suffix and sizes[0] == sizes[1] and price > suffix[0]:
                continue
            out.append((price,) + suffix)
    return tuple(out)


@cache
def allowance(d, cost):
    edges = d + f[d] if cost == 1 else full(d)
    # Enumerate all internal and mixed triangles explicitly.
    tri = max(a + b for a in range(d+1) for b in range(d)
              if 3*a+b <= f[d] and 2*b <= d-(cost == 2) and 3*(a+b) <= edges)
    return edges, tri


def main():
    table = []
    total = 0
    for n in range(21, 31):
        for k in range(6, (n-3)//3+1):
            for sizes in integer_partitions(n-3, k):
                for costs in possible_costs(sizes):
                    if sum(costs) < 11:
                        continue
                    total += 1
                    row = list(zip(sizes, costs))
                    M, T = 3, 1
                    for d, p in row:
                        e, t = allowance(d, p)
                        M += e
                        T += t
                    feasible = [t for t in range(14, T+1) if M >= lower(n, t)]
                    if feasible:
                        tag = tuple(tuple(d for d, p in row if p == q) for q in (2, 1))
                        table.append((n, M, T, feasible, tag))
    print("Unordered partitions", total, "remaining", len(table))
    for n, M, T, feasible, (paid, single) in sorted(table):
        print(n, M, T, feasible, paid, single)
    assert len(table) == 11


if __name__ == "__main__":
    main()
