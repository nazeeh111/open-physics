"""Run the independent cosine proof and check precision and rejection paths."""

import json
from pathlib import Path

from check import D, N, cosine_grid, dct, need, prove, residual, values, verify

HERE = Path(__file__).resolve().parent


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("altered comparison accepted")


def replay():
    answer = json.loads((HERE / "answer.json").read_bytes())
    objective = (HERE / "objective.md").read_text()
    print(verify({"objective": objective, "response": answer})["detail"], flush=True)
    # Independent small transform checks by direct enclosure using all entries,
    # not only the frequencies in the claim.
    grid = cosine_grid(N)
    for n in (16, 32, 64):
        a = [(j * j - 7) * D for j in range(n // 2 + 1)]
        v, e = dct(a, grid)
        for j, w in enumerate(v):
            low = high = 0
            for i, c in enumerate(a):
                k = (i * j) % n
                if 2 * k > n:
                    k = n - k
                if 4 * k > n:
                    k = n // 2 - k
                    c = -c
                x, y = grid[k * (N // n)]
                low += min(c * x, c * y) // D
                high += max(c * x, c * y) // D
            need(low <= w + e and high >= w - e, "direct transform")
    doc = json.loads((HERE / "tone-4096.json").read_bytes())
    bad = doc["even"].copy()
    bad[-1] += 1 << 70
    bad[-2] += 1 << 70
    reject(residual, bad)
    samples = list(values(doc["even"], grid))
    # A vanishing contrast has no margin. Increasing either trial ceiling
    # by one is beyond the separation certified by these weights.
    reject(prove, [0] * (N // 4), grid, samples, 1, answer["certificate"][0])
    for r, (a, w) in enumerate(answer["certificate"], 1):
        reject(prove, doc["duals"][r - 1], grid, samples, r, (a + 1, w))
    print("Checked three direct transforms and rejected four alterations.")


if __name__ == "__main__":
    replay()
