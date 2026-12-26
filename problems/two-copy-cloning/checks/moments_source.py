"""Check that the manuscript, the JSON input and the Lean constants agree.

Run from the repository or by absolute path. Requires Python 3.10 or later.
"""
from pathlib import Path
import json
import re


def require(ok):
    if not ok:
        raise ValueError("printed, formal and machine-readable arrays disagree")


def inputs(text, q):
    require(r"10^8" in text and q == 10**8)
    data = []
    for block in re.findall(r"\\begin\{verbatim\}(.+?)\\end\{verbatim\}", text, re.S):
        lines = [r.split() for r in block.strip().splitlines()]
        require(len(lines) == 9)
        h, *d = map(int, lines[0])
        n = len(d)
        require(n in (2, 3) and h == len(data)+1)
        u, b = [], []
        for sign, *tail in lines[1:5]:
            require(len(sign) == n and set(sign) <= set("+-"))
            w = list(map(int, tail))
            v = []
            for j in range(n):
                v.append(w[:4-j])
                w = w[4-j:]
            require(not w)
            u.append([[1 if t == "+" else -1 for t in sign], v])
        for prefix, *tail in lines[5:]:
            require(prefix == "B" and 2*len(tail) == n*(n+1))
            a = [[0]*n for i in range(n)]
            z = iter(map(int, tail))
            for i in range(n):
                for j in range(i, n):
                    a[i][j] = a[j][i] = next(z)
            b.append(a)
        data.append([d, u, b])
    require(len(data) == 7)
    return data


def formal(lean, q, data):
    require(f"def q : ℤ := {q}" in lean)
    def encode(x):
        return json.dumps(x, separators=(",", ":"))
    for i, (d, u, b) in enumerate(data):
        frames = ["⟨"+encode(s)+","+encode([[0]*j+v for j, v in enumerate(vs)])+"⟩"
                  for s, vs in u]
        literal = "⟨"+encode(d)+",["+",".join(frames)+"],"+encode(b)+"⟩"
        pre = f"def trial{i} : Trial :="
        require(lean.count(pre) == 1)
        body = lean.split(pre)[1].split("\n\n", 1)[0]
        require("".join(body.split()) == literal)


def check(folder):
    path = folder / "checks" / "moments.json"
    q, data = json.loads(path.read_text())
    tex = (folder / "paper" / "moments.tex").read_text()
    lean = (folder / "lean" / "Cloning" / "MomentData.lean").read_text()
    require(inputs(tex, q) == data)
    formal(lean, q, data)
    print("The seven input arrays agree in the appendix, moments.json and MomentData.lean.")


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1])
