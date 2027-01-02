"""Build the illustrative Fourier comparison of the two smoothed densities."""
from math import cos, pi
from fractions import Fraction as Q

S = 3
h = 3
s = Q(17,18)
rho = Q(1,7)


def P(r, phi):
    r = float(r)
    return (1-r*r)/(1-2*r*cos(phi)+r*r)


def print_curve(style, vals):
    picture = [f"({u:.6f},{v:.6f})" for u,v in vals]
    print("\\draw["+style+"] plot coordinates {")
    print("\n".join(" ".join(picture[j:j+5]) for j in range(0,len(picture),5))+"};")


def main():
    # The six equally spaced source points sum to the kernel at frequency six.
    atomic=[]
    smooth=[]
    for j in range(601):
        t=pi*j/600
        x=P(s**6,6*t-pi)
        direct=sum(P(s,t-(2*k+1)*pi/6) for k in range(6))/6
        ref=4-3*P(rho*s,t)
        if abs(x-direct)>2e-11 or not (0<x<6 and 0<ref<2):
            raise ArithmeticError("density check")
        atomic.append((j/600,x))
        smooth.append((j/600,ref))
    print(r"""\begin{figure}[tb]
\centering
\begin{tikzpicture}[panel]
\draw[maincurve] (17,157)--(43,157);
\node[anchor=west] at (47,157) {three sites, $P_s*\mu$};
\draw[secondcurve] (216,157)--(242,157);
\node[anchor=west] at (246,157) {comparison density, $P_s*\mu_*$};
\begin{scope}[shift={(18,24)},x=380pt,y=20pt]""")
    for j in range(3):
        mid=(2*j+1)/6
        print(r"  \fill[sea!9] ("+f"{mid-1/(18*pi):.6f},0) rectangle ({mid+1/(18*pi):.6f},6);")
    print(r"""  \foreach \v in {0,2,4,6}{
    \draw[guide] (0,\v)--(1,\v);
    \node[anchor=east] at (-.01,\v) {$\v$};}
  \foreach \x/\tickname in {0/0,.166667/{\pi/6},.5/{\pi/2},.833333/{5\pi/6},1/{\pi}}{
    \draw[axis] (\x,0)--(\x,-.18);
    \node[anchor=north] at (\x,-.25) {$\tickname$};}""")
    print_curve("maincurve",atomic)
    print_curve("secondcurve",smooth)
    print(r"""\end{scope}
\end{tikzpicture}
\caption{Poisson smoothing on the upper semicircle, $S=h=3$.
With equal masses at angles $\pi/6,\pi/2,5\pi/6$ and their
reflections, the solid curve is $P_{s^6}(6\theta-\pi)$.
The dashed curve is $4-3P_{s/7}(\theta)$.
The shaded arcs of radius $1/18$ capture a fixed excess of
the atomic mass after smoothing at $s=17/18$. Both densities
are relative to normalized angular measure.}
\label{fig:poisson}
\end{figure}""")


if __name__ == "__main__":
    main()
