"""Path-group test for the closed three-chart component with contact triangles."""
from collections import Counter
from itertools import combinations


def inverse(w):
    return tuple(-a for a in reversed(w))


def cyclic(w):
    stack = []
    for a in w:
        if stack and stack[-1] == -a:
            stack.pop()
        else:
            stack.append(a)
    while stack and stack[0] == -stack[-1]:
        stack = stack[1:-1]
    if not stack:
        return ()
    return min(u[j:] + u[:j] for u in (tuple(stack), inverse(stack)) for j in range(len(u)))


def eliminate(n, relators):
    """Eliminate one generator occurring once in a cyclic relator."""
    R = {cyclic(r) for r in relators} - {()}
    letters = set(range(1, n+1))
    while True:
        chosen = next((w for w in sorted(R, key=lambda u: (len(u), u))
                       if 1 in Counter(map(abs, w)).values()), None)
        if chosen is None:
            break
        t = next(j for j, a in enumerate(chosen)
                 if chosen.count(a) + chosen.count(-a) == 1)
        a = chosen[t]
        rest = chosen[t+1:] + chosen[:t]
        repl = {a: inverse(rest), -a: rest}
        letters.remove(abs(a))
        R = {cyclic(v for b in r for v in repl.get(b, (b,))) for r in R} - {()}
    ids = {a: j+1 for j, a in enumerate(sorted(letters))}
    assert len(ids) == 3
    # Verify involutions before dropping signs.
    assert all(cyclic((a, a)) in R for a in letters)
    return {tuple(ids[abs(a)] for a in r) for r in R}


def presentation(T, degree):
    queue = [0]
    visited = {0}
    label = {}
    for h in queue:
        for j, k in enumerate(T[h]):
            assert T[k][j] == h
            if k not in visited:
                visited.add(k)
                queue.append(k)
                label[h, j] = label[k, j] = 0
    assert len(visited) == len(T) == 234
    R = []
    n = 0
    for h in range(len(T)):
        for j, k in enumerate(T[h]):
            if (h, j) in label:
                continue
            n += 1
            label[h, j] = n
            label[k, j] = -n
            if h == k:
                R.append((n, n))
    for h in range(len(T)):
        for a, b in combinations(range(4), 2):
            repeats = 2 if b > a+1 else 3 if a < 2 else degree[h]
            g = h
            word = []
            for j in (a, b) * repeats:
                if label[g, j]:
                    word.append(label[g, j])
                g = T[g][j]
            assert g == h
            R.append(word)
    rel = eliminate(n, R)
    assert {(j, j) for j in (1, 2, 3)} <= rel
    readable = sorted("".join("abc"[i-1] for i in r) for r in rel)
    assert readable == ["aa", "bb", "cabababcababab", "cbababcacbababcbabab", "cbcb", "cc"]
    # With a = xb, c = db and b inverting x and commuting with d,
    # move all b letters to the right. Integers are powers of x.
    def rewrite(word):
        assert len(word) % 2 == 0
        n = 0
        for i, c in enumerate(word):
            if c == "a":
                n += (-1)**i
            if c == "c":
                if n:
                    yield n
                n = 0
                yield "d"
        if n:
            yield n

    assert tuple(rewrite(readable[2])) == ("d", -3, "d", 3)
    assert tuple(rewrite(readable[3])) == ("d", 2, "d", -1, "d", 2, "d", 2)
    print("Path presentation", readable)


def check(catalog):
    from contacts import flags, prune
    types, triples, moves, rows = flags(catalog)
    live, U = prune(types, moves, rows)
    assert len(live) == 3
    T = [[next(iter(row)), *(m[h] for m in moves)] for h, row in enumerate(U)]
    assert all(len(row) == 1 for row in U)
    degree = [len(x.sphere.N[t[0]]) for x, t in zip(types, triples)]
    presentation(T, degree)


if __name__ == "__main__":
    from reduce import charts
    check([x for x in charts() if x.name in {"12-01234679", "12-01235768", "14-012368"}])
