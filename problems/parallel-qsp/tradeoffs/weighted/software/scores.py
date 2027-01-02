"""Regenerate the two views of the degree-32768 count comparison."""
from decimal import Decimal, localcontext
from pathlib import Path
from check import UNIT, read, require, verify, winner


def number(pair):
    # Check that the two integer enclosures yield the same display point.
    with localcontext() as ctx:
        ctx.prec=64
        vals = [(Decimal(n)/UNIT).log10().quantize(Decimal(".0001")) for n in pair]
    require(vals[0] == vals[1], "display precision")
    return vals[0]


def line(vals, start, offset, style):
    pts = [f"({i},{vals[i-1]-offset})" for i in range(start,33)]
    print("\\draw["+style+"] plot coordinates {")
    print("\n".join(" ".join(pts[i:i+6]) for i in range(0,len(pts),6))+"};")


def main():
    data = read(Path(__file__).resolve().parent/"records"/"d64q512.json")
    require((data["d"],data["q"]) == (64,512), "wrong example")
    w,a = zip(*verify(data))
    require(winner(w)[0] == 30 and winner(a)[0] == 30, "unexpected peak")
    first, second = list(map(number,w)), list(map(number,a))
    print(r"""\begin{figure}[tb]
\centering
\begin{tikzpicture}[panel]
\node[head] at (0,186) {All candidate counts};
\node[head] at (242,186) {Near the maximum};
\begin{scope}[shift={(18,25)},x=5.95pt,y=2.05pt]
  \foreach \i in {1,8,16,24,32}{
     \draw[guide] (\i,0)--(\i,70);
     \node[anchor=north] at (\i,-1.5) {$\i$};}
  \foreach \i in {0,20,40,60}{
     \draw[guide] (1,\i)--(32,\i);
     \node[anchor=east] at (.5,\i) {$\i$};}""")
    line(first,1,0,"maincurve")
    line(second,1,0,"secondcurve")
    print(r"""  \draw[axis] (26,61) rectangle (32,65);
  \draw[axis] (26,65)--(23,70);
  \node[anchor=east] at (23,70) {detail};
  \node at (16.5,-11.5) {exceptional count $r$};
\end{scope}
\begin{scope}[shift={(256,25)},x=26pt,y=34pt]
  \foreach \i in {26,...,32}{
    \draw[guide] (\i-26,0)--(\i-26,4.2);
    \node[anchor=north] at (\i-26,-.09) {$\i$};}
  \foreach \i/\v in {0/61,1/62,2/63,3/64,4/65}{
    \draw[guide] (0,\i)--(6,\i);
    \node[anchor=east] at (-.12,\i) {$\v$};}
  \begin{scope}[shift={(-26,0)}]""")
    line(first,26,61,"maincurve")
    line(second,26,61,"secondcurve")
    for i in range(26,33):
        print(r"    \fill[sea] ("+str(i)+","+str(first[i-1]-61)+r") circle[radius=1.85pt];")
        print(r"    \draw[rust,fill=white,line width=.9pt] ("+str(i)+","+
              str(second[i-1]-61)+r") circle[radius=1.85pt];")
    print(r"""  \end{scope}
  \node[fill=white,text=sea] at (2.3,2.9) {weighted};
  \node[fill=white,text=rust] at (2.3,1.5) {two sites};
  \node at (3,-.69) {exceptional count $r$};
\end{scope}
\end{tikzpicture}
\caption{Base-ten logarithms of the certified scores at $d=64$,
$q=512$. Both families peak at $r=30$. The right panel expands
the last seven counts. The plotted scores at the maximum differ
by over two and a half orders of magnitude.
Lines connect consecutive integer counts.}
\label{fig:counts}
\end{figure}""")


if __name__ == "__main__":
    main()
