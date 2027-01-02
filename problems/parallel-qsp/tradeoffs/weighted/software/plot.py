"""Regenerate the two-panel figure from the first certified witness."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
from pathlib import Path
import sys

this = Path(__file__).resolve().parent
sys.path.insert(0, str(this))
from check import BASE, GRID, UNIT, power, read, require, verify


rec = read(this/"records"/"d9q1024.json")
verify(rec)
row = rec["rows"][3]
B = Q(row["B"]-1, BASE)
N = 9212
A = N*(1+1/B)
roots = [Q(x, GRID) for x in row["roots"]]
contacts = [Q(0)]+[Q(x, GRID) for x in row["peaks"]]


@lru_cache(maxsize=4096)
def value(t, side):
    x = t if side == "left" else A-t
    a = abs(B*(1-x/N))
    c = prod((x-z)/(A-z) for z in roots)
    v, w = [Q(power(a.numerator, a.denominator, N, up), UNIT)*c for up in (False, True)]
    require(abs(v-w) < Q(1, 10**50) and -1 <= v <= 1, "plot evaluation")
    return v


def number(q):
    j = round(q*100000)
    return ("-" if j < 0 else "")+f"{abs(j)//100000}.{abs(j)%100000:05d}"


def coords(axis, side):
    def point(x):
        return f"({number(x)},{number(value(x,side))})"

    def refine(a, b):
        c = (a+b)/2
        err = abs(value(c, side)-(value(a, side)+value(b, side))/2)
        if b-a <= Q(1, 8) and err < Q(1, 1200):
            return [point(a)]
        return refine(a, c)+refine(c, b)

    points = []
    for a, b in zip(axis, axis[1:]):
        points.extend(refine(a, b))
    points.append(point(axis[-1]))
    return "\n".join(" ".join(points[j:j+5]) for j in range(0, len(points), 5))


print(r"""\begin{figure}[tb]
\centering
\begin{tikzpicture}[font=\footnotesize,line join=round,line cap=round]
\definecolor{wcInk}{RGB}{25,47,66}
\definecolor{wcBlue}{RGB}{0,91,97}
\definecolor{wcRust}{RGB}{157,57,24}
\definecolor{wcGrid}{RGB}{195,205,211}
\begin{scope}[x=.90cm,y=1.25cm,text=wcInk]
\node[font=\small\bfseries] at (5,1.48) {Four simple roots near zero};
\foreach \y in {-1,0,1}{
  \draw[wcGrid] (0,\y)--(10,\y);
  \node[anchor=east] at (-.08,\y) {$\y$};
}
\foreach \x in {0,2,...,10}{
  \draw[wcGrid] (\x,-1.04)--(\x,1);
  \node[anchor=north] at (\x,-1.08) {$\x$};
}
\draw[wcBlue,line width=1pt] plot coordinates {""")
print(coords(sorted(contacts+roots+[Q(10)]), "left"))
print("};")
for x in contacts:
    print(r"\fill[wcRust] ("+number(x)+","+number(value(x,"left"))+r") circle[radius=1.6pt];")
for x in roots:
    print(r"\draw[wcBlue,fill=white] ("+number(x)+r",0) circle[radius=1.6pt];")
print(r"""\node at (5,-1.64) {$t=Nx/b$};
\end{scope}
\begin{scope}[x=-1cm,y=1.25cm,xshift=13.63cm,text=wcInk]
\node[font=\small\bfseries] at (2,1.48) {Peak at one};
\foreach \y in {-1,0,1} \draw[wcGrid] (0,\y)--(4,\y);
\foreach \x in {0,1,...,4}{
  \draw[wcGrid] (\x,-1.04)--(\x,1);
  \node[anchor=north] at (\x,-1.08) {$\x$};
}
\draw[wcBlue,line width=1pt] plot coordinates {""")
print(coords([Q(0), Q(4)], "right"))
print(r"""};
\fill[wcRust] (0,1) circle[radius=1.6pt];
\node at (2,-1.64) {$s=N(1-x)/b$};
\end{scope}
\end{tikzpicture}
\caption{Two endpoint windows of the certified rational example at
$d=9$, $q=1024$, $r=4$. The curve is the signed polynomial.
The open circles mark simple roots. The filled points at the left
are alternating witnesses and the final point has value one.
The $N=9212$ copies of the common root lie between the windows.
The separate horizontal scales are distances from the endpoints.}
\label{wm:windows}
\end{figure}""")
