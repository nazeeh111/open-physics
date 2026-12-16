"""Exact tests of grouped finite differences on additive and wrapped path functions."""
from collections import Counter
from itertools import product


def value(y):
    # A sum of character-one edge terms with arbitrary invariant amplitudes.
    return Counter(y[i] for i in range(len(y)-1)
                   if (i+2*y[i+1]-2*y[i]) % h < h-1)


def shift(y, *indices):
    return tuple((x + (i in indices)) % h for i, x in enumerate(y))


def difference(y, grouped=True):
    total = Counter()
    for i in range(len(y)):
        if grouped and i+1 < len(y):
            total.update(value(shift(y,i,i+1)))
            total.subtract(value(shift(y,i+1)))
        else:
            total.update(value(shift(y,i)))
            total.subtract(value(y))
    return total


count = errors = wraps = 0
for h, k in ((3,4),(5,3),(7,3),(9,2)):
    for y in product(range(h),repeat=k+1):
        exact = value(shift(y, *range(k+1)))
        exact.subtract(value(y))
        assert difference(y) == exact
        errors += difference(y,False) != exact
        count += 1

        def phi_sum(y):
            m = h//2
            return ((k+1)*y[0]+sum((k-j)*((y[j+1]-y[j]+m)%h-m)
                                    for j in range(k))) % (h*(k+1))

        base = phi_sum(y)
        assert (phi_sum(shift(y, *range(k+1))) - base - k-1) % (h*(k+1)) == 0
        for i in range(k+1):
            w = phi_sum(shift(y,i))-base
            affected = ((i > 0 and (y[i]-y[i-1])%h == h//2)
                         or (i < k and (y[i+1]-y[i])%h == h//2+1))
            if not affected:
                assert (w-1) % (h*(k+1)) == 0
            else:
                wraps += (w-1) % (h*(k+1)) != 0
assert errors > 0 and wraps > 0
print(count, "paths,",errors,"ungrouped failures,",wraps,"detected phase wraps")
