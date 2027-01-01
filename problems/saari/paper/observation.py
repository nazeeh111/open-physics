"""Build the paper on inertia observations and check its source archive.

Uses the repository's small Markdown-to-LaTeX functions in technical.py.
The archived TeX is self-contained.
"""
import argparse
import hashlib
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
    "What the moment of inertia reveals about a Newtonian orbit").replace(
    "Proposed proof, 31 December 2026","Research draft, 1 January 2027") + r"""
\title[What the moment of inertia reveals]{What the moment of inertia reveals about a Newtonian orbit}
\author{Open Physics research notes}
\date{1 January 2027. Research manuscript for independent review.}
\subjclass[2020]{70F10, 70F15, 93B07, 34C25}
\keywords{Saari's conjecture, scalar moment of inertia, observability, Newtonian dynamics, high-order contact}
\begin{document}
\begin{abstract}
For $N\ge4$ positive Newtonian masses in three dimensions, a list of $6N-9$ consecutive measurements beginning with the scalar inertia and continuing with its time derivatives generically determines the relative state locally up to rotation. This holds at every fixed mass vector. With the masses also unknown the count becomes $7N-9$. Yet for open sets of fixed masses a changing spatial orbit can agree with a relative equilibrium through the penultimate entry of the first list. It can also have the same inertia at any $6N-10$ prescribed distinct times. We construct the long contacts by perturbing resonant circular motions and certify particular examples with integer intervals. For exactly constant inertia we give a sixth derivative test at central configurations subject to a velocity condition, a restriction on low observation ranks, and angular momentum and potential bounds at a transverse collinear instant.
\end{abstract}
\maketitle

\noindent\textbf{The 32nd derivative.}
Seven bodies start in a plane, moving perpendicular to it.
A tetrahedral volume starts to change immediately.
The scalar inertia has zero derivatives of every order from 1 through 31.
The first change is negative, at order 32.
At this very state, all 33 entries of the observation list are locally independent.

\begin{center}
\setlength{\unitlength}{1pt}
\begin{picture}(388,100)
\color{dim}
\put(0,85){\makebox(0,0)[l]{\small Order of derivative}}
\put(0,61){\makebox(0,0)[l]{\small Inertia $I$}}
\put(0,37){\makebox(0,0)[l]{\small Squared edge length}}
\put(0,13){\makebox(0,0)[l]{\small Oriented volume}}
\color{deep!24}\linethickness{.6pt}
\qbezier(124,61)(252,61)(380,61)
\qbezier(124,37)(132,37)(140,37)
\qbezier(124,13)(128,13)(132,13)
\color{deep}
\put(124,61){\circle*{5}}
\put(124,37){\circle*{5}}
\put(124,13){\circle{5}}
\put(132,37){\circle{5}}
\multiput(132,61)(8,0){31}{\circle{4.3}}
\put(124,85){\makebox(0,0){\footnotesize $0$}}
\put(156,85){\makebox(0,0){\footnotesize $4$}}
\put(188,85){\makebox(0,0){\footnotesize $8$}}
\put(220,85){\makebox(0,0){\footnotesize $12$}}
\put(252,85){\makebox(0,0){\footnotesize $16$}}
\put(284,85){\makebox(0,0){\footnotesize $20$}}
\put(316,85){\makebox(0,0){\footnotesize $24$}}
\put(348,85){\makebox(0,0){\footnotesize $28$}}
\put(380,85){\makebox(0,0){\footnotesize $32$}}
\color[RGB]{161,60,27}
\put(380,61){\circle*{6.5}}
\put(140,37){\circle*{6.5}}
\put(132,13){\circle*{6.5}}
\put(154,37){\makebox(0,0)[l]{\footnotesize first change at order 2}}
\put(146,13){\makebox(0,0)[l]{\footnotesize first change at order 1}}
\end{picture}
\par\smallskip
\begin{minipage}{.945\linewidth}\small\color{dim}
Open circles mark exact zeros. The filled end of each row marks the first nonzero derivative of positive order. Horizontal position counts successive differentiations. Section~\ref{sec:boxes} gives the certificate for this example.
\end{minipage}
\end{center}

\clearpage
\section{Two questions about one scalar}

In the barycentric inertial frame put $v_i=\dot q_i$ and $r_{ij}=|q_i-q_j|$. With masses $m_i>0$, total mass $M$ and $G>0$, use
\[
 \ddot q_i=G\sum_{j\ne i}m_j\frac{q_j-q_i}{r_{ij}^3},\qquad
 I=\sum_i m_i |q_i|^2=\frac1M\sum_{i<j}m_i m_j r_{ij}^2 .
\]
The question of Saari is whether constancy of $I$ on a nontrivial interval forces rotation of the entire configuration at constant angular velocity. With $K=\sum_i m_i |v_i|^2$, $U=G\sum_{i<j}m_i m_j/r_{ij}$ and energy $E=K/2-U$, we have $I''=2K-2U=4E+2U$. Thus on such an orbit $K=U=-2E$ is constant. The real phase closure is compact and collision-free by the bounds $r_{ij}\ge Gm_i m_j/U$, $m_i |q_i|^2\le I$ and $m_i|v_i|^2\le K$. Analyticity propagates the identities and the same bounds give continuation over all real time.

A different question is how much one can infer from a \emph{finite} list of measurements of $I$. Count the initial value as the first entry and differentiate consecutively from it. In the language of nonlinear observability \cite{hk} we are testing a particular output on the quotient by rotations. Each entry contributes one scalar. There are $6N-9$ initial coordinates left after translation, boost and common rotation at a state with two independent vectors. We show that this dimension count is attained. We also exhibit motions on which all but the last entry agree with the list of a relative equilibrium at the same masses and inertia.

\begin{theorem}[Local recovery and long contact]\label{main}
Let $N\ge4$ and $d=6N-10$. For every positive mass vector, the map to $(I,\ldots,I^{(d)})$ is locally invertible up to common rotation on an open dense set of relative data. For a nonempty open set of mass vectors there are regular points of this map with
\[
       I'=\cdots=I^{(d-1)}=0,\qquad (-1)^{N-2} I^{(d)}>0.
\]
For each mass vector in the latter set and any $d$ distinct prescribed real times there is a nonconstant inertia taking one and the same value at all those times with nonzero slopes. The solution is collision-free on an interval containing the times.
\end{theorem}

The two constructions use different initial states. The sampling times can be far apart by Newtonian scaling. No conditioning estimate is asserted. In particular, an invertible derivative matrix can have an extremely small least singular value.

\subsection*{Why the construction works}
Start with light satellites whose limiting orbits are circles. Each is free to move with constant radius at zero mass. On giving the satellites positive mass the interaction changes their radii. Corrections to their initial speeds can cancel the first changes in the total spread. The next responses are more interesting. By placing neighboring mean motions close to a ratio of two, one can control the contribution at the doubled frequency. Tilting the orbital planes gives a separate control on two other frequencies. The equations left after these cancellations become interpolation equations at distinct real nodes. Proving the required signs at the nodes is essential because the physical masses must be positive.

Sections~\ref{sec:line} and \ref{sec:space} give the perturbations, including the independent control of the odd derivatives. Section~\ref{sec:recover} proves the generic assertion using a different limit in which the velocities become large. It then proves full rank at the long contacts themselves, completing Theorem~\ref{main}. Section~\ref{sec:mass} allows unknown masses and treats periodic signals. Section~\ref{sec:boxes} describes the independent calculations.

\subsection*{What is missing for constancy}
With reciprocal lengths adjoined the force equations form a polynomial field, since
\[
   (1/r_{ij})'=-r_{ij}^{-3}(q_i-q_j)\cdot(v_i-v_j).
\]
For fixed $N$, even keeping masses as constant variables, the ideals generated by successively more positive-order derivatives of $I$ stabilize by Noetherianity. One may multiply $I$ by $M$ to avoid a denominator. All derivatives zero then imply constancy by analyticity. Some finite list therefore suffices for testing constancy. The dimension count and the examples give no such upper bound. For instance, the separate four-body example in \cite{op} has 19 zero derivatives, beyond the order $d=14$ used here.

Section~\ref{sec:sing} studies rank loss along the entire orbit. Sections~\ref{sec:time} and \ref{sec:bounds} impose a symmetry only on the distance history and then analyze the remaining collinear possibility. The latter argument uses a continuation motivated by Jandhyala \cite{vj}, with bounded functions whose derivatives would have a strict sign outside specified parameter ranges. These results leave the unrestricted conjecture open. They do not require a four-body classification or the planar results of \cite{mc,illinois}. We use standard facts on real semialgebraic sets \cite{bcr}. Letters and equation numbers are local to each section. The results are presented for independent review.

\tableofcontents
"""

CHAPTERS=[
 ("line","Long contact at a transverse collinear instant","notes/transverse-contact.md"),
 ("space","Spatial contact and independent derivative controls","notes/spatial-contact.md"),
 ("recover","Recovering the relative state from inertia","notes/observability.md"),
 ("mass","Unknown masses and periodic signals","notes/unknown-masses.md"),
 ("boxes","Interval certificates and independent rank checks","checks/contact/turning.md"),
 ("sing","The singular part of the observation map","notes/singular-observation.md"),
 ("time","An imaginary-time rank test","notes/reversal.md"),
 ("bounds","Uniform bounds at a transverse collinear instant","notes/transverse.md"),
]

ENDING=r"""
\section*{Reproduction and scope}
The ancillary folder in the source archive contains the five input boxes and the programs for Section~\ref{sec:boxes}. From that folder run \fileref{python3 -B checks/contact/turning.py space7} to check the largest spatial example. The other data names in the table select the other cases. The verification uses Python integer arithmetic with outward rounding. The optional search for a new center uses decimal arithmetic and the same independent check. The files \fileref{resonance.py} and \fileref{inclinations.py} in the same directory test the limiting linear systems. Run \fileref{notes/check\_observability.py} for rational full-rank examples.

The program \fileref{notes/check\_singular.py} checks (1) and (2) of Section~\ref{sec:sing} on eight central data sets by direct Taylor expansion of the positions through order six. A higher transverse mode gives the opposite sign in (1) when the spectral assumption fails. The file \fileref{notes/check\_transverse.py} checks algebraic identities in Section~\ref{sec:bounds}. In the ancillary Lean directory use the pinned toolchain and Mathlib, then \fileref{lake env lean Saari/Transverse.lean} for the scalar implications specified there. The singular limits, inverse function arguments and imaginary-time dynamics are mathematical proofs for review. They are outside this formalization.

\begin{thebibliography}{9}
\bibitem{hk} R. Hermann and A. J. Krener, \emph{Nonlinear controllability and observability}, IEEE Trans. Automat. Control \textbf{22} (1977), 728--740. \href{https://doi.org/10.1109/TAC.1977.1101601}{DOI}.
\bibitem{mc} A. Mitra and P. M. Cao, \emph{Saari's conjecture for four equal masses in the plane}, \href{https://arxiv.org/abs/2612.01111v2}{arXiv:2612.01111v2}, December 2026.
\bibitem{illinois} Illinois Saari Project, \href{https://saariproject.web.illinois.edu/}{\emph{The impossible dance}}, project page and formalization.
\bibitem{vj} V. Jandhyala, \emph{Saari's conjecture when all bodies but one stay on a moving line}, \href{https://hexagonmath.org/pdf/2612.09343v1}{preprint 2612.09343v1}, December 2026.
\bibitem{bcr} J. Bochnak, M. Coste and M.-F. Roy, \emph{Real Algebraic Geometry}, Springer, 1998. \href{https://doi.org/10.1007/978-3-662-03718-8}{DOI}.
\bibitem{op} Open Physics, \href{https://github.com/nazeeh111/open-physics/tree/main/problems/saari/checks/jets}{\emph{Four-body high-order contact certificates}}, computational supplement.
\end{thebibliography}
\end{document}
"""

def section_text(no,key,path):
    text=(ROOT/path).read_text().split("\n",1)[1].strip()
    text=text.replace("**Theorem proposed for review.**","**Theorem.**")
    text=re.sub(r"(?m)^## [1-9]\. ","## ",text)
    text=re.sub(r"Section ([1-6])\b",rf"Subsection {no}.\1",text)
    text=text.replace("Sections 1 and 2",f"Subsections {no}.1 and {no}.2")
    if key=="line":
        text=text.split("[A different construction]")[0].rstrip()
    if key=="time":
        text=text.split("## A quantitative restriction")[0].rstrip()
    if key=="bounds":
        text=text.replace("The [collinear spectral argument](collinear-local.md) gives the matrix entries.",
            "Indeed in the row for gap $i$ a gap $j<i$ has coefficient "
            r"$\sum_{k\le j}m_k(r_{i+1,k}^{-3}-r_{i,k}^{-3})<0$, "
            "and a gap to the right has the reflected formula.")
    for url,sec in [("transverse-contact.md",2),("spatial-contact.md",3),
                    ("observability.md",4),("reversal.md",8)]:
        text=re.sub(r"\[([^\]]+)\]\((?:\.\./\.\./notes/)?"+re.escape(url)+r"\)",
                    rf"\1 of Section {sec}",text)
    return text

def manuscript():
    parts=[HEADER]
    for no,(key,title,path) in enumerate(CHAPTERS,2):
        if key in {"recover","sing","time"}:
            parts.append(r"\clearpage")
        parts.append(r"\section{"+title+r"}\label{sec:"+key+"}")
        parts.append(typeset.body("obs-"+key,section_text(no,key,path)))
    parts.append(ENDING)
    return "\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()).rstrip()+"\n"

INPUTS=[
    "checks/contact/turning.py","checks/contact/encounter.py","checks/jets/check.py",
    "checks/contact/resonance.py","checks/contact/inclinations.py",
    *["checks/contact/"+k+".json" for k in ("line6","line6wide","line7","space6","space7")],
    "notes/check_transverse.py","notes/check_observability.py","notes/check_singular.py",
    "lean/Saari/Transverse.lean","lean/lean-toolchain","lean/lakefile.toml",
    "lean/lake-manifest.json",
]

def write_archive(tex,check):
    names={"observation.tex":tex}
    names.update({"anc/"+p:(ROOT/p).read_bytes() for p in INPUTS})
    out=HERE/"observation-source.zip"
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
    log=(folder/"observation.log").read_text(errors="replace")
    for msg in ("LaTeX Warning:","Overfull","Missing character","undefined references","Package amsmath Warning"):
        if msg in log:
            print("\n".join(l for l in log.splitlines() if msg in l)[:580])
            raise ValueError(msg)
    return (folder/"observation.pdf").read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--build",type=Path,help="Directory for TeX intermediates")
    parser.add_argument("--clean",action="store_true",help="Rebuild from the exact source archive")
    args=parser.parse_args()
    tex=HERE/"observation.tex"
    pdf=HERE/"observation.pdf"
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
        with tempfile.TemporaryDirectory(prefix="observation-") as t:
            out=Path(t)
            # The archive paths and every byte have been verified above.
            with zipfile.ZipFile(bundle) as a:
                a.extractall(out)
            data=compile_pdf(out/tex.name,out)
            assert data==pdf.read_bytes()
            print("PASS byte-identical clean PDF",hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    main()
