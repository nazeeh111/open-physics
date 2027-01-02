"""Generate figure-price.tex. Only the plotting coordinates use floats."""
from fractions import Fraction as Q
from math import log2, sqrt
from benchmark import checks, squared_norms, UNIT

d, q, B, C = 128, 3, 32, 512
worst, target = checks(d, q, B, C)
raw = worst([(2, 1)]+[(0, 1)]*(d-1))
low, high = squared_norms(d, q, B, C)(d, 2, d)
D = Q(low+high, 2*UNIT)


def curve(style, points):
    print('\\draw['+style+'] plot coordinates {')
    for x, y in points:
        print(f'  ({x:.3f},{y:.3f})')
    print('};')


def cost(f, p):
    lo, hi = f(p)
    return 21+27*log2(p), 20+sqrt((lo+hi)/2)


def response(i):
    x = Q(i, 60)
    z = ((1-x)**4*((B+x)/(1+B))**(2*d)
         * ((C*C+x*x)/(C*C+1))**(2*d-2)/D)
    return float(323+82*x), float(20+100*z)


print(r"""\begin{figure}[t]
\centering
\begin{tikzpicture}[diagram]
\node[tag] at (0,143) {Worst norm ratio};
\node[tag] at (222,143) {Normalized polynomial};
\foreach \y in {0,50,100}{
  \draw[frame](21,20+\y)--(183,20+\y);
  \node[left] at (21,20+\y) {$\y$};}
\foreach \y/\label in {20/0,70/{.5},120/1}{
  \draw[frame](241,\y)--(405,\y);
  \node[left] at (241,\y) {$\label$};}
\draw[rule] (21,131)--(21,20)--(183,20);
\foreach \p/\tx in {1/21,2/48,4/75,8/102,16/129,32/156,64/183}
  \node[below]at (\tx,18){$\p$};
\draw[rule] (241,131)--(241,20)--(405,20);
\foreach \x/\tx in {-1/241,0/323,.5/364,1/405}
  \node[below]at (\tx,18){$\x$};
\node at (102,-7) {Selected packets $p$};
\node at (323,-7) {Signal $x$};
\draw[frame,dashed] (364,20)--(364,120);""")
curve("sand,densely dashed", [cost(raw.__getitem__, i) for i in range(1, 5)])
curve("tide", [cost(target, i) for i in range(1, 65)])
for p in (1, 2, 3, 4, 8, 16, 32, 64):
    x, y = cost(target, p)
    print(f'\\fill[sea] ({x:.3f},{y:.3f}) circle[radius=1.75pt];')
for p in (1, 2, 3):
    x, y = cost(raw.__getitem__, p)
    print(f'\\draw[rust,fill=white] ({x:.3f},{y:.3f}) circle[radius=1.9pt];')
curve("tide", [response(i) for i in range(-60, 61)])
print(r"""\node[anchor=west,text=rust,fill=white] at (87,127) {Raw LD};
\draw[rust,->] (84,126)--(53,121);
\node[anchor=west,text=sea] at (61,45) {Optimal};
\draw[sea,->] (59,46)--(30,50);
\fill[rust] (364,119.954) circle[radius=2.4pt];
\node[anchor=west] at (255,95) {$R(1/2)>0.999$};
\draw[rust,->] (320,97)--(360,117);
\end{tikzpicture}
\caption{The degree-$384$ input of Section~\ref{sec:measurement}.
Left, the horizontal scale is logarithmic. Lines join integer
packet counts. From $p=4$ onward both rules give the same value.
Right, the value at the eigenvalue of the maximally mixed qubit
is close to the normalized maximum.}
\label{fig:price}
\end{figure}""")
