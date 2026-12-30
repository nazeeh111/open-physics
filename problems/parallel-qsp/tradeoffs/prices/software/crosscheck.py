"""Compare the solver and checker with the independent Bernstein dynamic program.

The generated instances are the same 24 as in small_tests.random_trials(24).
The new calls here run both search modes at 48 bits and enclose their chosen
and minimum squared costs independently. This script has no timing criterion.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from random import Random

from exhaust import audit
from price_check import dump, need, verify
from price_solve import Search
from resources import resources


def problems(ncases):
    rng = Random(121)
    for i in range(ncases):
        k, q = rng.choice([(2, 4), (3, 3), (4, 2), (5, 2), (3, 2)])
        n = rng.randint(1, min(7, k * q))
        s = rng.randint(1, min(n, 5))
        m = [1] * s
        for _ in range(n - s):
            m[rng.randrange(s)] += 1
        sites = []
        for a, v in zip(rng.sample(range(-16, 17), s), m, strict=True):
            item = [str(Q(a, 11))]
            if i % 3 == 1 or (i % 3 == 2 and v % 2):
                item.append(str(Q(rng.randint(-6, 6), 9)))
            sites.append(item + [v])
        p = {"k": k, "q": q, "sites": sites}
        if i % 2:
            p["degrees"] = [0] * k
            for _ in range(n):
                options = [j for j, x in enumerate(p["degrees"]) if x < q]
                p["degrees"][rng.choice(options)] += 1
        yield p


def main():
    counts = Counter()
    digest = sha256()
    for i, problem in enumerate(problems(24)):
        digest.update(dump(problem).encode())
        counts["inputs"] += 1
        for interval in (False, True):
            proof = Search(problem, 48, interval=interval).run()
            ans = verify(problem, proof, bits=48, complete=True)
            ref = audit(problem, ans["rows"], bits=128)
            bounds = resources(ans, digits=58)
            need(ref["exact"], f"independent optimality unresolved at {i}")
            for key in ("chosen", "minimum"):
                a, b = map(Q, bounds[key]["K2"])
                l, h = ref[key]
                need(a <= l <= h <= b, f"failed {key} interval at {i}")
                counts["checked_ranges"] += 1
            counts["exact_choice" if ans["exact_choice"] else "interval_only"] += 1
            if not interval:
                counts["labeled"] += ref["labeled_tables"]
                counts["unordered"] += ref["tables"]
            print(i, "interval" if interval else "strict", ans["exact_choice"], ref["tables"])
    need((counts["labeled"], counts["unordered"]) == (2032, 84), "wrong input set")
    print(dump(dict(counts, input_sha256=digest.hexdigest())), end="")


if __name__ == "__main__":
    main()
