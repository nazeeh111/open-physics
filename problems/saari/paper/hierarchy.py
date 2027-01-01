"""Build the paper on ordered masses and check its source archive.

Uses the repository's small Markdown-to-LaTeX functions in technical.py.
The archived TeX is self-contained.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile
import technical as typeset

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

HEADER=typeset.HEADER.split(r'\title[')[0].replace(
    "Constant scalar inertia for four Newtonian bodies in space",
    "Constant inertia with successively smaller masses in space").replace(
    "Proposed proof, 31 December 2026","Research draft, 1 January 2027") + r"""
\title[Constant inertia and ordered masses]{Constant inertia with successively smaller masses in space}
\author{Open Physics research notes}
\date{1 January 2027. Research manuscript for independent review.}
\subjclass[2020]{70F10, 70F15, 34C25, 14P10}
\keywords{Saari's conjecture, circular restricted problem, ordered masses, relative equilibria, Puiseux series}
\begin{document}
\begin{abstract}
We propose a rigidity theorem for an arbitrary finite number of positive Newtonian masses in three dimensions. The two largest masses have arbitrary ratio. Each subsequent mass is sufficiently small compared with its predecessor. Assuming a bound on the largest-to-smallest distance ratio at one time, constant barycentric inertia forces relative equilibrium. The maximum body count is seven, or five if the largest mass also dominates the second. Both bounds are attained. The proof combines a relative velocity estimate, a theorem for a spatial test particle with any number of collinear rotating centers and the exclusion of extreme harmonics in a family of positive-mass motions. We also give a quantitative limitation on fitting rapid motion by polynomial trends and a local theorem near collinear relative equilibria with additional light bodies.
\end{abstract}
\maketitle

\begin{theorem}[Ordered masses]\label{main}
Fix $N\ge3$ and $A\ge1$. There is a $\delta>0$ depending on $N,A$ such that the following holds. Consider positive masses $m_1\ge\cdots\ge m_N$ with
\[
 \max_{2\le j<N}m_{j+1}/m_j<\delta .
\]
If a collision-free spatial Newtonian orbit has constant scalar inertia about its center of mass on an interval of positive duration, and the ratio of its longest to shortest distance at one instant of that interval is at most $A$, it is a relative equilibrium. For $N\ge8$ no such orbit exists. If also $m_2/m_1<\delta$, no such orbit exists for $N\ge6$.
\end{theorem}

\noindent\textbf{The threshold is qualitative.}
The two largest masses can be equal. No geometry is prescribed beyond the distance ratio at a single instant. A binary with two comparable satellites, or configurations with collapsing distance scales, can fall outside this theorem. The unrestricted conjecture remains open here.

\medskip\noindent\textbf{Why the number eight appears.}
A limiting circular binary has five stationary sites for lighter bodies. A single dominant mass instead forces the satellites onto one common circle, with only three possible angles relative to the first satellite. We must also prove that no motion survives at small positive masses.

\begin{center}
\begin{minipage}[c]{0.51\linewidth}
\setlength{\unitlength}{1pt}%
\begin{picture}(212,130)%
\color{deep!45}\linethickness{.55pt}%
\qbezier(10,65)(106,65)(202,65)%
\qbezier(73,65)(89.5,93.579)(106,122.158)%
\qbezier(139,65)(122.5,93.579)(106,122.158)%
\qbezier(73,65)(89.5,36.421)(106,7.842)%
\qbezier(139,65)(122.5,36.421)(106,7.842)%
\color{deep}%
\put(73,65){\circle*{8}}%
\put(139,65){\circle*{8}}%
\put(73,52){\makebox(0,0){\footnotesize $m_1$}}%
\put(139,52){\makebox(0,0){\footnotesize $m_2$}}%
\color[RGB]{166,61,30}\linethickness{1.2pt}%
\put(26.905,65){\circle{6}}%
\put(106,65){\circle{6}}%
\put(185.095,65){\circle{6}}%
\put(106,122.158){\circle{6}}%
\put(106,7.842){\circle{6}}%
\put(26.905,76){\makebox(0,0){\footnotesize $L_3$}}%
\put(106,76){\makebox(0,0){\footnotesize $L_1$}}%
\put(185.095,76){\makebox(0,0){\footnotesize $L_2$}}%
\put(119,122.158){\makebox(0,0){\footnotesize $L_4$}}%
\put(119,7.842){\makebox(0,0){\footnotesize $L_5$}}%
\end{picture}
\end{minipage}%
\hfill
\begin{minipage}[c]{0.455\linewidth}
\small\color{dim}\textbf{Five sites in the limit.}
The filled points show two equal primaries at unit separation.
A stationary light particle must occupy one of the five open sites.
Two are the third vertices of equilateral triangles. The other three
are the unique force balances on the three intervals of the line.
For unequal primaries the locations change but the count stays five.
\end{minipage}
\end{center}

\clearpage
\section{From the physical motion to the two limiting problems}

Use inertial coordinates $q_i$ centered at the barycenter. With $r_{ij}=|q_i-q_j|$, total mass $M$, and $G>0$ the equations and basic scalars are
\[
 \ddot q_i=G\sum_{j\ne i}m_j\frac{q_j-q_i}{r_{ij}^3},\qquad
 I=\sum_i m_i|q_i|^2,\quad K=\sum_i m_i|\dot q_i|^2,\quad
 U=G\sum_{i<j}m_i m_j/r_{ij}.
\]
A relative equilibrium has $\dot q_i=\Omega\times q_i$ for one constant vector $\Omega$. The energy $E=K/2-U$ and angular momentum $L=\sum m_i q_i\times\dot q_i$ are conserved by pair cancellation. The inertia satisfies $I''=2K-2U=4E+2U$. Hence constancy on an open interval makes $U=K$ constant too. The bounds $r_{ij}\ge Gm_i m_j/U$, $m_i|q_i|^2\le I$ and $m_i|\dot q_i|^2\le K$ give compactness away from collisions on each such orbit. Analyticity and continuation give a complete orbit in real time. These bounds deteriorate when a mass goes to zero.

The first task is to control velocities without dividing by the least mass. Section~\ref{sec:rate} proves the bound needed for Theorem~\ref{main}. Section~\ref{sec:pair} sharpens its time scale to the largest actual pair frequency. Section~\ref{sec:trend} bounds the error of polynomial approximation on an interval when this rate condition fails. These arguments only use positivity, Newton's equations and the form of the potential.

The second task is to identify the motions seen at small mass. In Section~\ref{sec:plane} we adapt the complex zero method for the planar restricted problem \cite{zhou}. Section~\ref{sec:array} treats a spatial particle with any finite array of at least two collinear centers. The observable contains the full squared norm of the position, including its height. It differs from the potential in the spatial Jacobi integral. The zeros of a complex distance have two possible forms. When the coordinates diverge, the speed relative to a single moving center is decisive. Section~\ref{sec:ordered} applies the resulting rigidity when the two leading masses have bounded ratio. Section~\ref{sec:planet} allows that ratio to grow without bound and completes the proof of Theorem~\ref{main}. Two different time scales enter this argument. Section~\ref{sec:sites} proves sharpness and exhibits two certified solutions at positive masses.

Section~\ref{sec:line} is independent. It gives a spectral test near collinear relative equilibria and proves that it applies simultaneously to all orderings outside a proper real algebraic set of masses. Section~\ref{sec:several} adds successively smaller masses to such a system, using a count of its stationary test locations. Section~\ref{sec:space} gives a second proof of the spatial test-particle result for a binary, based on an obstruction at a pair of opposite frequencies.

\subsection*{Conventions}
We use the polynomial lift of the equations by adjoining inverse lengths $s_{ij}=1/r_{ij}$ with $\dot s_{ij}=-s_{ij}^3(q_i-q_j)\cdot(\dot q_i-\dot q_j)$. The polynomial ideals generated by successive Lie derivatives of an observable stabilize. If all positive-order derivatives at a regular instant vanish, the observable is locally constant by analyticity. The condition therefore has a finite semialgebraic description. We use semialgebraic projection, choice and curve selection as in \cite{bcr}, and the characteristic-zero Newton--Puiseux theorem \cite{puiseux}. A complex square in the calculations is bilinear. Letters and equation numbers are local to the section, and we specify the units in each argument.
"""

CHAPTERS=[
 ("rate","Velocity control without a lower mass bound","notes/rate.md"),
 ("pair","The fastest gravitational pair frequency","notes/pair-frequency.md"),
 ("trend","A rapid passage cannot be hidden in a polynomial trend","notes/observation-bound.md"),
 ("plane","A planar restricted problem with an exponential-polynomial observable",
  "notes/restricted/restricted-plane.md"),
 ("array","A spatial particle with collinear rotating centers",
  "notes/restricted/collinear-centers.md"),
 ("ordered","Returning to positive masses","notes/restricted/hierarchy.md"),
 ("planet","A single dominant mass and the slow angular equation",
  "notes/restricted/one-dominant.md"),
 ("sites","Sharpness of the two limiting counts","notes/restricted/sites.md"),
 ("line","Local rigidity near collinear relative equilibria","notes/collinear-local.md"),
 ("several","Several leading masses near a collinear relative equilibrium",
  "notes/restricted/several-leading.md"),
 ("space","An independent frequency argument for a circular binary",
  "notes/restricted/two-centers.md"),
]

ENDING=r"""
\section*{Scope of the checks}
The ancillary files include \fileref{check\_restricted.py} for the spatial identities and \fileref{check\_collinear.py} for the spectral test. The first differentiates the equations symbolically, checks coefficients at simultaneous zeros and a single zero with unbounded positions, and derives the coefficient at the exceptional frequency. The second encloses eigenvalues at specified masses. The two rotating examples use \fileref{sites.py} with \fileref{sites.json}. These are separate from the arguments using valuation theory, analytic dependence and genericity. The file \fileref{Restricted.lean} verifies a selection of algebraic implications after the leading equations have been obtained. It assumes those displayed equations. The full dynamical and algebraic arguments have not been formalized.

\begin{thebibliography}{9}
\bibitem{zhou} Q. Zhou, \emph{Equilibrium finiteness and Saari's conjecture for the planar circular restricted $N$-body problem}, \href{https://arxiv.org/abs/2611.33570}{arXiv:2611.33570}, 2026.
\bibitem{bcr} J. Bochnak, M. Coste and M.-F. Roy, \emph{Real Algebraic Geometry}, Springer, 1998. \href{https://doi.org/10.1007/978-3-662-03718-8}{DOI}.
\bibitem{puiseux} B. Mannaa and T. Coquand, \emph{Dynamic Newton-Puiseux theorem}, \href{https://arxiv.org/abs/1304.6770}{arXiv:1304.6770}.
\end{thebibliography}
\end{document}
"""

def section_text(no,key,path):
    text=(ROOT/path).read_text().split("\n",1)[1].strip()
    text=text.replace("**Theorem proposed for review.**","**Theorem.**")
    text=re.sub(r"(?m)^## [1-9]\. ","## ",text)
    if key=="space":
        text=text.replace("In Section 5","In Subsection 12.5")
    if key=="array":
        text=text.replace("Sections 4 and 5","Subsections 6.4 and 6.5")
        text=text.replace("Sections 2 and 3","Subsections 6.2 and 6.3")
        text=text.replace("Section 3 of the mass hierarchy proof","the planar paragraph of Subsection 7.3")
        text=re.sub(r"Section ([2-4])\b",r"Subsection 6.\1",text)
        text=text.replace("the [two-center calculation](two-centers.md)","the binary calculation in Section 12")
        text=text.replace("the [planar theorem](restricted-plane.md)","the planar theorem in Section 5")
    if key=="several":
        text=text.replace("the [spectral test](../collinear-local.md)","the spectral test of Section 10")
        text=text.replace("the [ordered hierarchy](hierarchy.md)","Section 7")
        text=text.replace("the [collinear array theorem](collinear-centers.md)","the collinear array theorem of Section 6")
    if key=="planet":
        text=text.replace("Section 5 of the collinear array proof","Subsection 6.5")
        text=text.replace("induction of Section 5","induction of Subsection 8.5")
        text=text.replace("the [two-leading-mass theorem](hierarchy.md)","the two-leading-mass theorem of Section 7")
        text=text.replace("the [collinear array proof](collinear-centers.md)","Subsection 6.6")
        text=text.replace("the [two-leading-mass proof](hierarchy.md)","Section 7")
    if key=="sites":
        text=text.replace("the [two-leading-mass regime](hierarchy.md)","the regime of Section 7")
        text=text.replace("the [single-primary regime](one-dominant.md)","the regime of Section 8")
        text=text.replace("[the data](sites.json)","the data in "+chr(96)+"sites.json"+chr(96))
    if key=="trend":
        text=re.sub(r"Section ([1-3])\b",r"Subsection 4.\1",text)
    if key=="ordered":
        text=text.replace("By Section 2","By Subsection 7.2")
        text=text.replace("the [spatial restricted theorem](two-centers.md)","the spatial restricted theorem of Section 6 with two centers")
        text=text.replace("of the [spatial restricted proof](two-centers.md)","of the binary proof")
        text=text.replace("Sections 4–5","Subsections 12.4–12.5").replace("Section 6 then","Subsection 12.6 then")
        text=text.replace("notation of (1) of the restricted theorem","notation of (1) of Section 12")
    if key=="pair":
        text=text.replace("the [bound using total mass](rate.md)","the bound of Section 2")
    if key=="plane":
        text=text.replace("Zhou’s November 2026 preprint","Zhou's November 2026 preprint")
    return text


def checked_sites():
    # Planar points in the certified boxes. Translate to barycentric axes.
    rows=json.loads((ROOT/"notes/restricted/sites.json").read_text())
    out=[r"\begin{center}\small\setlength{\unitlength}{1pt}",
         r"\begin{picture}(410,146)"]
    for name,origin,title in [("binary",100,"Two leading masses"),
                              ("primary",310,"One dominant mass")]:
        v=list(map(Q,rows[name]))
        points=[(Q(0),Q(0)),(v[0],Q(0))]+list(zip(v[1::2],v[2::2]))
        first=2 if name=="binary" else 1
        weights=[Q(1,100**max(i+1-first,0)) for i in range(len(points))]
        assert (len(v),len(points))==((11,7) if first==2 else (7,5))
        c=[sum(p[d]*w for p,w in zip(points,weights))/sum(weights) for d in range(2)]
        pt=[(float(origin+(x-c[0])*65),float(72+(y-c[1])*65)) for x,y in points]
        def edge(a,b):
            x,y=pt[a]
            X,Y=pt[b]
            return (r"\qbezier(%.3f,%.3f)(%.3f,%.3f)(%.3f,%.3f)"%
                    (x,y,(x+X)/2,(y+Y)/2,X,Y))
        out.append(r"\color{deep!42}\linethickness{.5pt}")
        lines=([(3,4),(0,5),(0,6),(1,5),(1,6)] if first==2
               else [(0,1),(0,2),(0,3),(0,4),(1,3),(1,4)])
        out.extend(edge(a,b) for a,b in lines)
        for i,(x,y) in enumerate(pt):
            col=r"\color{deep}" if i<first else r"\color[RGB]{166,61,30}"
            out.append(col+r"\put(%.3f,%.3f){\circle*{%d}}"%(x,y,7 if i<first else 5))
            dx,dy=(12,0) if abs(y-72)>30 else (0,11)
            out.append(r"\put(%.3f,%.3f){\makebox(0,0){\footnotesize $%d$}}"%(x+dx,y+dy,i))
        out.append(r"\color{deep}\put(%d,0){\makebox(0,0){%s}}"%(origin,title))
    out.extend([r"\end{picture}\par\smallskip",
                r"\begin{minipage}{.95\linewidth}\small\color{dim}",
                r"Both rotations have unit angular speed. Numbers give body indices in the two mass lists. Coordinates use the same scale, centered at each barycenter. The segments help locate the points and marker sizes distinguish the leading masses.",
                r"\end{minipage}\end{center}"])
    return "\n".join(out)

def manuscript():
    # Diagram on the opening page. The exterior equal-mass collinear root
    # is bracketed to within 0.001 pt at the drawing scale.
    def balance(x):
        return 2*x-1/(x-Q(1,2))**2-1/(x+Q(1,2))**2
    assert balance(Q(79094,66000))<0<balance(Q(79096,66000))
    assert Q(57157,1000)**2 < 3*33**2 < Q(57159,1000)**2
    parts=[HEADER]
    for no,(key,title,path) in enumerate(CHAPTERS,2):
        if key in {"plane","array"}:
            parts.append(r"\clearpage")
        parts.append(r"\section{"+title+r"}\label{sec:"+key+"}")
        parts.append(typeset.body("mass-"+key,section_text(no,key,path)))
        if key=="sites":
            parts.append(checked_sites())
    parts.append(ENDING)
    return "\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()).rstrip()+"\n"

INPUTS=[
    "notes/restricted/check_restricted.py","notes/check_collinear.py",
    "notes/restricted/sites.py","notes/restricted/sites.json",
    "lean/Saari/Restricted.lean","lean/lean-toolchain","lean/lakefile.toml",
    "lean/lake-manifest.json",
]

def write_archive(tex,check):
    names={"hierarchy.tex":tex}
    names.update({"anc/"+p:(ROOT/p).read_bytes() for p in INPUTS})
    out=HERE/"hierarchy-source.zip"
    if not check:
        with zipfile.ZipFile(out,"w") as a:
            for name,data in names.items():
                e=zipfile.ZipInfo(name,date_time=(2027,1,1,0,0,0))
                e.external_attr=0o100644<<16
                a.writestr(e,data,compress_type=zipfile.ZIP_DEFLATED)
    with zipfile.ZipFile(out) as a:
        assert a.testzip() is None and a.namelist()==list(names)
        for name,b in names.items():
            assert a.read(name)==b
    print("Verified",len(names),"archive members",flush=True)
    return out


def compile_pdf(tex,folder):
    env=dict(os.environ,SOURCE_DATE_EPOCH="1798761600",FORCE_SOURCE_DATE="1")
    cmd=["pdflatex","-no-shell-escape","-halt-on-error","-interaction=nonstopmode",
         "-file-line-error","-output-directory="+str(folder),str(tex)]
    for _ in range(3):
        p=subprocess.run(cmd,cwd=folder,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
        if p.returncode:
            print(p.stdout.decode(errors="replace")[-1300:])
            p.check_returncode()
    log=(folder/"hierarchy.log").read_text(errors="replace")
    for msg in ("LaTeX Warning:","Overfull","Missing character","undefined references","Package amsmath Warning"):
        if msg in log:
            print("\n".join(l for l in log.splitlines() if msg in l)[:580])
            raise ValueError(msg)
    return (folder/"hierarchy.pdf").read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--build",type=Path,help="Directory for TeX intermediates")
    parser.add_argument("--clean",action="store_true",help="Rebuild from the exact source archive")
    args=parser.parse_args()
    tex=HERE/"hierarchy.tex"
    pdf=HERE/"hierarchy.pdf"
    src=manuscript().encode()
    if args.check or args.clean:
        assert tex.read_bytes()==src
    else:
        tex.write_bytes(src)
    bundle=write_archive(src,args.check or args.clean)
    print("TeX",len(src),hashlib.sha256(src).hexdigest(),flush=True)
    if args.build:
        out=args.build.resolve()
        out.mkdir(parents=True,exist_ok=True)
        data=compile_pdf(tex,out)
        if args.check or args.clean:
            assert pdf.read_bytes()==data
        else:
            pdf.write_bytes(data)
        print("PDF",len(data),hashlib.sha256(data).hexdigest(),flush=True)
    if args.clean:
        with tempfile.TemporaryDirectory(prefix="hierarchy-") as t:
            out=Path(t)
            # The archive paths and every byte have been verified above.
            with zipfile.ZipFile(bundle) as a:
                a.extractall(out)
            data=compile_pdf(out/tex.name,out)
            assert data==pdf.read_bytes()
            print("PASS byte-identical clean PDF",hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    main()
