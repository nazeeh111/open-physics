"""Print the optional article figure from the verified ratio intervals."""
from csv import DictReader
from pathlib import Path


def coordinates(rows, d, s):
    points = []
    for row in rows:
        k = int(row["degree"])
        if k > 32 or k % 2 != s or int(row["error_percent"]) != d:
            continue
        upper = int(row["cost_ratio_upper"].replace(".", ""))
        gain = 10**7 - upper
        points.append(f"({k},{gain // 10**5}.{gain % 10**5:05d})")
    return " ".join(points)


def display(rows):
    print(r"""\begin{figure}[ht]
\centering
\begin{tikzpicture}[pFigure]
\node[pHeader,anchor=west] at (0,4.7) {Certified saving};
\draw[pCurve] (6.1,4.7)--(6.9,4.7);
\fill[pTeal] (6.5,4.7) circle (1.65pt);
\node[anchor=west] at (7.0,4.7) {even $k$};
\draw[pDash] (9.9,4.7)--(10.7,4.7);
\draw[pRust,fill=white,line width=.85pt] (10.3,4.7) circle (1.65pt);
\node[anchor=west] at (10.8,4.7) {odd $k$};""")
    for shift, d in ((0, 25), (7.3, 40)):
        print(r"\begin{scope}[xshift=" + str(shift) + r"cm]")
        print(r"\node[pHeader] at (3.1,4.05) {$\delta=0." + str(d) + r"$};")
        print(r"""\begin{scope}[xshift=-.88cm,x=.22cm,y=.066cm]
\foreach \v in {0,10,...,50}{
 \draw[pGuide] (4,\v)--(32,\v);
 \node[anchor=east] at (3.65,\v) {\v\%};
}
\draw[pAxis] (4,0)--(32,0);
\foreach \v in {4,8,...,32}{
 \node[anchor=north] at (\v,-1) {\v};
}""")
        for parity, curve, mark in ((0, "pCurve", "draw=pTeal,fill=pTeal"),
                                     (1, "pDash", "draw=pRust,fill=white")):
            pts = coordinates(rows, d, parity)
            print(r"\def\pts{" + pts + "}")
            print(r"\draw[" + curve + r"] plot coordinates {\pts};")
            print(r"\draw[" + mark +
                  r",line width=.8pt] plot[only marks,mark=*,mark size=1.55pt] coordinates {\pts};")
        print(r"""\end{scope}
\end{scope}""")
    print(r"""\node at (6.73,-.78) {Polynomial degree $k$};
\end{tikzpicture}
\caption{Percentage saved by the supplied pair relative to the
elementary mixture. Lines join certified lower bounds for successive
degrees of the same parity. The level of saving depends on the
degree and error tolerance.}\label{fig:finite-savings}
\end{figure}""")


if __name__ == "__main__":
    with Path(__file__).with_name("ratios.csv").open(encoding="ascii") as stream:
        display(list(DictReader(stream)))
