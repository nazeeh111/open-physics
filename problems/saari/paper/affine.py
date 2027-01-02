"""Build the manuscript on Newtonian affine relations, with ancillary sources.

Only the builder needs the neighboring technical.py. The TeX compiles alone.
"""
import argparse
import hashlib
import json
from math import sqrt, fsum, dist
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile
import technical as typeset

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

HEADER = typeset.HEADER.split(r'\title[')[0].replace(
    "Constant scalar inertia for four Newtonian bodies in space",
    "Which shapes can gravity deform affinely?").replace(
    "Proposed proof, 31 December 2026","Research manuscript, 1 January 2027") + r"""
\title[Affine relations in Newtonian motion]{Which shapes can gravity deform affinely?}
\author{Open Physics research notes}
\date{1 January 2027. Research manuscript for independent review.}
\subjclass[2020]{70F10, 70F15, 14H05, 34M35}
\keywords{Saari's conjecture, affine dependence, Newtonian gravity, force cancellation}
\begin{document}
\begin{abstract}
For each fixed set of positive masses, consider a generic configuration spanning three-space. If at least five bodies keep all their affine relations, their scalar inertia cannot stay constant. With six or more bodies we obtain homothety without the inertia hypothesis. With eight or more, the exceptional templates can be chosen independently of the masses. The five-body argument uses the time derivatives of a Gram matrix at a pole of an algebraic distance curve. We also prove a linear test in Lean~4, certify a six-body motion where affine prediction fails before scalar inertia detects the change, and bound complex force cancellation for up to six spatial bodies at generic masses.
\end{abstract}
\maketitle

\noindent\textbf{A prediction that lasts for three derivatives.}
The first three bodies determine a prediction for the fourth by their initial affine relation. A tilt of the common starting spin makes the scalar inertia stationary through order five. Body four leaves the prediction at order four.
"""

def figure():
    data=json.loads((ROOT/"visualization"/"six.json").read_text())
    assert len(data["frames"])==66 and data["dt"]==.1
    def dot(x,y):
        return fsum(a*b for a,b in zip(x,y))
    def unit(x):
        return tuple(a/sqrt(dot(x,x)) for a in x)
    u=unit((-.71199214526598,-.32765736179779,.62105381275640))
    v=unit(( .64178603558943, .05521976610323,.76489310491983))
    assert abs(dot(u,v))<1e-12
    out=[r"\begin{center}\setlength{\unitlength}{1pt}\begin{picture}(414,128)"]
    def segment(p,q):
        x,y=p
        a,b=q
        out.append(r"\qbezier(%.3f,%.3f)(%.3f,%.3f)(%.3f,%.3f)"%
                   (x,y,(x+a)/2,(y+b)/2,a,b))
    for k,i in enumerate((0,45,65)):
        frame=data["frames"][i]
        points=frame["q"]
        assert abs(dist(points[3],frame["predict"])-frame["error"])<1e-11
        cx=69+138*k
        def xy(x):
            return cx+22*dot(u,x),74+22*dot(v,x)
        pts=list(map(xy,points))
        out.append(r"\color{deep!65}\linethickness{.65pt}")
        for j,l in ((0,1),(1,2),(2,0)):
            segment(pts[j],pts[l])
        out.append(r"\color[RGB]{161,60,27}\linethickness{.85pt}")
        pred=xy(frame["predict"])
        if dist(pts[3],pred)>.5:
            segment(pts[3],pred)
        out.append(r"\put(%.3f,%.3f){\circle{11}}"%pred)
        for j,(x,y) in enumerate(pts):
            assert cx-64<x<cx+64 and 29<y<125, (x,y)
            out.append(r"\color{deep}" if j<3 else r"\color[RGB]{161,60,27}" if j==3 else r"\color{dim!65}")
            out.append(r"\put(%.3f,%.3f){\circle*{%d}}"%(x,y,(6,6,6,7,5,5)[j]))
        out.append(r"\color{deep}\put(%d,20){\makebox(0,0){\small $t=%.1f$}}"%(cx,i/10))
        out.append(r"\put(%d,6){\makebox(0,0){\small error $%.4f$}}"%(cx,frame["error"]))
    out.append(r"""\end{picture}
\par\smallskip
\begin{minipage}{.93\linewidth}\small\color{dim}
The open circle is the predicted position, the orange dot is body four. All six bodies gravitate. The camera is fixed and the errors use the full three-dimensional positions. At the last frame the prediction misses by almost one length unit while inertia has increased by less than one percent.
\href{https://github.com/nazeeh111/open-physics/blob/main/problems/saari/visualization/six.gif}{Watch the certified orbit.}
\end{minipage}\end{center}""")
    return "\n".join(out)


INTRO=r"""
\section{A fixed relation is a constraint on acceleration}

Take $N$ point masses $m_i>0$ and gravitational constant $G>0$. In a barycentric inertial frame,
\[
 \ddot q_i=-G\sum_{j\ne i}m_j(q_i-q_j)/r_{ij}^3,\qquad
 r_{ij}=|q_i-q_j|,\qquad I=\sum_i m_i|q_i|^2 .
\]
The solutions considered here are collision-free on an interval with interior. A relative equilibrium has $\dot q_i=\omega\times q_i$ for a single constant vector $\omega$. Saari's conjecture asks whether constancy of $I$ implies relative equilibrium. The virial equation $I''=4E+2U$ and conservation of energy $E=T-U$ give $2T=U$ constant, where $T$ is kinetic energy and $U=G\sum_{i<j}m_i m_j/r_{ij}$. Each $r_{ij}$ is bounded below by $Gm_i m_j/U$. Position and velocity bounds follow from $I$ and $T$. Hence every such real orbit continues for all time and its centered phase closure is compact and avoids collisions.

A stronger constraint is to keep a whole list of distances. Between this and a single scalar lies a different experiment. Place the first four bodies as an affine frame. Measure the remaining bodies in that frame. The frame itself can tilt, stretch, shear and turn. Can the rest follow with their coordinates fixed?

A template $b$ is a labeled configuration. An affine relation is a real list $a$ with $\sum a_i=\sum a_i b_i=0$, with the second zero a vector. If all such relations hold on $q$ then $q_i=Xb_i+y$ by linear extension on the columns $(b_i,1)$. If a relation persists, it holds also on velocities and accelerations. Differentiating through the equations of motion thus gives a measurement of the inverse cubes of the lengths. This yields the following three conclusions.

\begin{theorem}\label{thm:fixed}
For each fixed positive mass vector and $N\ge5$, consider a generic real template spanning three-space. No constant-inertia Newtonian solution through the template keeps all of its affine relations. For $N\ge6$ keeping those relations forces homothety in the center frame without assuming constant inertia. For $N\ge8$ a single generic set of templates suffices for all positive mass vectors.
\end{theorem}

Generic here means away from a proper algebraic subset. In the second assertion the allowed metric up to scale belongs to a finite set for each template and mass vector. Section~\ref{sec:many} proves both larger-body assertions. For five bodies the three scalar constraints from just one relation leave more freedom. In Section~\ref{sec:five} the constraints at complex infinity first reduce the distance record to an algebraic curve. The leading term of a fourth-order differential identity then prevents a pole.

\begin{theorem}\label{thm:local}
For an individual template, injectivity of the inverse-cube measurement on trace-free quadratic changes, with weights given in Section~\ref{sec:rank}, at any one instant implies rigidity under the affine and constant-inertia hypotheses there.
\end{theorem}

This statement admits an elementary proof with divided differences, formalized in Lean~4. A separate argument also tests finite-order persistence of the relations at a single point. Section~\ref{sec:six} quantifies the distinction on the trajectory in the opening figure.

\begin{theorem}\label{thm:force}
For $2\le N\le6$ and generic positive masses, constant inertia and an entire continuation of the centered Cartesian positions imply a relative equilibrium in three-space.
\end{theorem}

This last assertion imposes no affine condition on the labels. It follows from a lower bound on the forces at a complex distance zero. The inverse cubes again enter as edge coefficients. In Section~\ref{sec:plane} we establish the needed planar estimate. In Section~\ref{sec:space} we differentiate a formal leading balance with respect to the mass parameters and classify the small ranks that evade reduction to a plane.

\subsection*{Context and limitations}
The planar work of Mitra and Cao \cite{mitra} motivates using projective distance closures and eliminating velocities at infinity. Liu and Liu \cite{liu} use a graph of valuations in the planar central configuration problem. Their subsequent work \cite{dziobek} studies central configurations in affine dimension $N-2$ using an affine dependence. Here a relation can persist without centrality, and a common matrix of force coefficients controls the permitted changes of metric. We use the usual reduction to Gram matrices, as in Chenciner \cite{chenciner}. Unless stated otherwise, equation numbers refer to the current section.

Neither a fixed dependence nor long-range analytic continuation in complex time follows from the real virial identity. In particular every four-point configuration spanning space has no nontrivial affine dependence. The results here do not assume a resolution for that case or imply the unrestricted conjecture.
"""

CHAPTERS=[
    ("rank","A test at one real configuration","affine/rank"),
    ("six","The fourth point leaves its predicted path","affine/six"),
    ("many","Six or more bodies and finitely many metrics","affine/fixed-affine"),
    ("five","Five bodies and one fixed relation","affine/five"),
    ("plane","Force across a cut in the complex plane","continuation/force-cuts"),
    ("space","Force cancellation at a complex collision in space","affine/spatial-forces")
]


ENDING=r"""
\section{What the checks certify}\label{sec:replay}

\subsection*{The role of a linear test}
In Section~\ref{sec:rank}, suppose an inverse cube is measured twice, with lengths $x_e$ and $y_e$ on edge $e$. Its difference is the product of the decrease in the squared length and a positive divided difference. The Lean proof treats diagonal entries separately as permanent zeros. It proves that injectivity of the weighted measurement persists near the tested record on a connected parameter space. Each original record is recovered exactly whenever the perturbed record is close enough. The Newtonian application then verifies the two required linear constraints from the actual accelerations and the pair expression for inertia. In the center frame, constancy of distances supplies a skew generator. The three-dimensional conclusion gives one angular velocity for all labels throughout the interval.

In the ancillary directory \fileref{lean} use Lean~4 and Mathlib at the pinned versions. After the Mathlib cache is available, run
\begin{verbatim}
lake build Saari.AffineTest
lake env lean -DwarningAsError=true Verify.lean
\end{verbatim}
The theorem \fileref{affine\_rank} takes a positive-mass solution, constant scalar inertia, the template relations, existence of the injective affine representations throughout the interval and injectivity of the linear test at one time. There is no numerical tolerance in the rank assumption. The statement is conditional on that rank, and gives no general assertion about the set of templates satisfying it. Neither the genericity arguments nor the analysis of poles has been formalized.

\subsection*{Exact and interval computations}
Run the following from the ancillary directory with Python 3.10 or newer and assertions enabled. Only the standard library is needed.
\begin{verbatim}
python3 -B notes/affine/check_lines.py
python3 -B notes/affine/check_five.py
python3 -B notes/affine/check_stress.py
python3 -B visualization/six.py
\end{verbatim}
The first check certifies the line incidence statement in Section~\ref{sec:many}. The second tests three actual fixed relations in Section~\ref{sec:five}. The third certifies the five polynomial nonvanishings in Section~\ref{sec:space}. The fourth checks the numerical inputs and the entire interval of the six-body example, including the final frame. The optional renderer requires Pillow and Matplotlib.

\subsection*{The question left by these tests}
At a full-rank instant, form the row space of the centered positions in the space of labels, using square roots of the masses as column weights. Keeping that row space fixed is the same as keeping the affine relations. Theorem~\ref{thm:fixed} says that for a generic template with five or more labels, a constant-inertia motion would have to move this subspace. The force estimate in Theorem~\ref{thm:force} does allow this motion. Its extra assumption concerns the domain of complex time. Neither result covers unrestricted real-time changes of shape. The \href{https://github.com/nazeeh111/open-physics/tree/main/problems/saari}{project page} separates these tests from the proposed proof for four bodies.

\begin{thebibliography}{9}
\bibitem{mitra} A. Mitra and P. M. Cao, \emph{Saari's conjecture for four equal masses in the plane}, \href{https://arxiv.org/abs/2612.01111v2}{arXiv:2612.01111v2}, December 2026.
\bibitem{liu} K. Liu and Y. Liu, \emph{Generic finiteness of planar central configurations in the Newtonian $N$-body problem}, \href{https://arxiv.org/abs/2612.21783}{arXiv:2612.21783}, December 2026.
\bibitem{dziobek} K. Liu and Y. Liu, \emph{Finiteness of Newtonian Dziobek central configurations with two mass values}, \href{https://hexagonmath.org/2701.00186v1}{Hexagon 2701.00186v1}, January 2027.
\bibitem{chenciner} A. Chenciner, \emph{The Lagrange reduction of the $N$-body problem, a survey}, \href{https://arxiv.org/abs/1111.1334}{arXiv:1111.1334}.
\bibitem{bcr} J. Bochnak, M. Coste and M.-F. Roy, \emph{Real Algebraic Geometry}, Springer, 1998. \href{https://doi.org/10.1007/978-3-662-03718-8}{DOI}.
\bibitem{shape} Open Physics, \emph{How slowly can a Newtonian system change shape?} \href{https://github.com/nazeeh111/open-physics/blob/main/problems/saari/paper/shape.pdf}{Companion manuscript}, January 2027.
\end{thebibliography}
\end{document}
"""


def section_text(no,key,path):
    text=(ROOT/"notes"/(path+".md")).read_text().split("\n",1)[1].strip()
    text=text.replace("**Theorem for review.**","**Theorem.**")
    text=text.replace("The following is a proposed local estimate for review. ","")
    text=text.replace("See the [complex-time consequences](holomorphic.md).",
                      "See the companion manuscript for this application.")
    text=text.replace("> For seven generic","**Incidence statement.** For seven generic")
    if key=="plane":
        text=text.replace("Sections 2 and 3","Subsections 6.2 and 6.3")
    if key in ("space","five"):
        delta=int(key=="space")
        text=re.sub(r"Section ([1-6])\b",lambda m: f"Subsection {no}.{int(m[1])+delta}",text)
    text=re.sub(r"(?m)^## [1-9]\. ","## ",text)
    for url,sec in [("fixed-affine.md",4),("rank.md",2),("six.md",3),
                    ("../continuation/force-cuts.md",6)]:
        text=re.sub(r"\[([^\]]+)\]\("+re.escape(url)+r"\)",rf"\1 of Section {sec}",text)
    text=text.replace("the [velocity method](../two-modes.md) of the four-body analysis",
                      "the velocity method of Mitra and Cao")
    text=text.replace("The induction and the refinements in this section have not been formalized.",
                      "The induction and the refinements in this section have not been formalized. "
                      "The separate tests are proved in the companion manuscript.")
    text=text.replace("[the two-pattern argument](../two-modes.md)",
        "[the two-pattern argument](https://github.com/nazeeh111/open-physics/blob/main/problems/saari/notes/two-modes.md)")
    text=text.replace("[mechanical conclusion](../continuation/entire.md)",
        "[mechanical conclusion](https://github.com/nazeeh111/open-physics/blob/main/problems/saari/lean/Saari/MechanicsRigid.lean)")
    return text

def manuscript():
    parts=[HEADER,figure(),INTRO]
    for no,(key,title,path) in enumerate(CHAPTERS,2):
        parts.append(r"\section{"+title+r"}\label{sec:"+key+"}")
        parts.append(typeset.body("affine-"+key,section_text(no,key,path)))
    parts.append(ENDING)
    full="\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()).rstrip()+"\n"
    full=full.replace("companion manuscript.",r"companion manuscript~\cite{shape}.")
    full=full.replace("Real semialgebraic curve selection and",r"Real semialgebraic curve selection~\cite{bcr} and")
    return full

def downstream():
    text=(ROOT/"lean/Acceptance.lean").read_text()
    part=text[text.index("abbrev R3 :="):text.index("theorem fixed_spatial")]
    test=text[text.index("/-- A single rank test"):text.index("theorem two_spatial")]
    return ("import Saari.AffineTest\n\nnoncomputable section\n"
        "namespace Saari.Mechanics.Acceptance\n\n"+part+test+
        "end Saari.Mechanics.Acceptance\nend\n").encode()

def lean_sources(name="Saari.AffineTest"):
    seen=set()
    def visit(s):
        if s in seen:
            return
        seen.add(s)
        f="lean/"+s.replace(".","/")+".lean"
        yield f
        for l in (ROOT/f).read_text().splitlines():
            if l.startswith("import Saari."):
                yield from visit(l.split()[1])
    return list(visit(name))

INPUTS=[
    "visualization/six.py","visualization/six.json","visualization/render_six.py",
    "checks/jets/check.py","notes/affine/check_lines.py","notes/affine/check_five.py",
    "notes/affine/check_stress.py",
    "lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json",*lean_sources(),
]

def write_archive(tex,check):
    names={"affine.tex":tex, "anc/lean/Verify.lean":downstream()}
    names.update({"anc/"+p:(ROOT/p).read_bytes() for p in INPUTS})
    out=HERE/"affine-source.zip"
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
    log=(folder/"affine.log").read_text(errors="replace")
    for msg in ("LaTeX Warning:","Overfull","Missing character","undefined references","Package amsmath Warning"):
        if msg in log:
            print("\n".join(l for l in log.splitlines() if msg in l)[:580])
            raise ValueError(msg)
    return (folder/"affine.pdf").read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--build",type=Path,help="Directory for TeX intermediates")
    parser.add_argument("--clean",action="store_true",help="Rebuild from the exact source archive")
    args=parser.parse_args()
    tex=HERE/"affine.tex"
    pdf=HERE/"affine.pdf"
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
        with tempfile.TemporaryDirectory(prefix="affine-") as t:
            out=Path(t)
            # The archive paths and every byte have been verified above.
            with zipfile.ZipFile(bundle) as a:
                a.extractall(out)
            data=compile_pdf(out/tex.name,out)
            assert data==pdf.read_bytes()
            print("PASS byte-identical clean PDF",hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    main()
