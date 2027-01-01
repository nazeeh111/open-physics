"""Build the paper on the variation of shape and check its source archive.

Uses the repository's small Markdown-to-LaTeX functions in technical.py.
The archived TeX is self-contained.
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

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

HEADER=typeset.HEADER.split(r'\title[')[0].replace(
    "Constant scalar inertia for four Newtonian bodies in space",
    "How slowly can a Newtonian system change shape?").replace(
    "Proposed proof, 31 December 2026","Research draft, 1 January 2027") + r"""
\title[How slowly can a Newtonian system change shape?]{How slowly can a Newtonian system change shape?}
\author{Open Physics research notes}
\date{1 January 2027. Research manuscript for independent review.}
\subjclass[2020]{70F10, 70F15, 30D35, 34M35}
\keywords{relative equilibrium, Saari's conjecture, mutual distances, angular momentum, complex time}
\begin{document}
\begin{abstract}
For positive Newtonian masses in three dimensions, the first four derivatives of all squared distances at a single instant vanish exactly on relative equilibria. This test is sharp and its sufficiency is verified in Lean~4. Under the additional assumption of constant scalar inertia we prove that three derivatives suffice, two suffice at a coplanar instant, and at zero angular momentum the first derivatives cannot all vanish. A quantitative estimate controls the angular momentum deficit without a lower bound on any volume. We then bound the distance to a complex singularity for a hypothetical nonrigid constant-inertia orbit. For planar motion at generic masses a force estimate across cuts rules out cancellation at a regular point of the distance record. Entire Cartesian positions in that case imply circular rotation even without a constant-inertia hypothesis.
\end{abstract}
\maketitle

\noindent\textbf{A triangle that passes three tests.}
Three bodies start with velocities perpendicular to their plane.
The plane tilts immediately. At the initial instant the first, second
and third derivatives of each side length are exactly zero. The first
change in length occurs at order four, and in scalar inertia at order eight.
"""


INTRO=r"""
\clearpage
\section{Measuring motion at one instant}

Let $N\ge2$. For positive masses $m_i$ and gravitational constant $G>0$ write $q_i$ for positions in a barycentric inertial frame, $v_i=\dot q_i$ and $s_{ij}=|q_i-q_j|^2$. The equations and two measures of spread are
\[
 \ddot q_i=G\sum_{j\ne i}m_j\frac{q_j-q_i}{s_{ij}^{3/2}},\qquad
 I=\sum_i m_i |q_i|^2=\frac1M\sum_{i<j}m_i m_j s_{ij},\qquad M=\sum_i m_i .
\]
We study collision-free motion on a real interval of positive length. A relative equilibrium means $v_i=\Omega\times q_i$ for one fixed vector $\Omega$ throughout the interval.

\begin{theorem}[Four derivatives]\label{four}
A motion is a relative equilibrium if and only if, at one interior instant,
\[
                 s_{ij}^{(k)}=0\qquad(i<j,\ 1\le k\le4).
\]
No smaller order works uniformly over all such motions.
\end{theorem}

The criterion is local in time and uses the \emph{whole array}. Saari's conjecture asks whether constancy of just the weighted sum $I$ forces the same conclusion. This remains open here. That hypothesis does sharpen the criterion. For instance, if the positions are coplanar at one instant then the first two derivative arrays at that instant suffice under the constant-inertia assumption. There is no hypothesis of planarity at other times.

Let $K=\sum m_i |v_i|^2$, $U=G\sum_{i<j}m_i m_j/\sqrt{s_{ij}}$ and $L=\sum m_i q_i\times v_i$. Pair cancellation conserves $L$ and energy $E=K/2-U$. The virial identity $I''=2K-2U=4E+2U$ shows that constant $I$ forces $K=U=-2E>0$. Then every distance is at least $Gm_i m_j/U$ for its own pair. The two fixed norms bound both positions and velocities. Real analyticity and continuation yield a complete real orbit with compact collision-free closure. The same levels hold on the closure. The number
\[
                           d=1-\frac{|L|^2}{IK}
\]
is the fraction of twice the kinetic energy left over after accounting for the angular momentum bound. On a nonrigid constant-inertia orbit it is a strictly positive constant.

\begin{theorem}[Nearby singularities]\label{radius}
Suppose a nonrigid constant-inertia motion exists. In time units $\tau=t\sqrt{K/I}$, at every real instant the common Taylor radius of $(s_{ij},1/s_{ij})_{i<j}$ is bounded above by a finite constant depending only on $N,G,I,K,d$ and the masses. For motion in a fixed plane it is at most
\[
        \frac{4}{\sqrt d}\left(\frac{\Gamma(1/4)^4}{4\pi^2}
                  +\frac{1}{2}\log\frac{M}{2\min_i m_i}\right).
\]
For generic masses in the planar case one can discard the reciprocals.
\end{theorem}

The radius in Theorem~\ref{radius} concerns analytic continuation. It does not bound the time to a real collision. A complex squared distance can vanish between two distinct complex positions. The reciprocal detects such an event even if the squared distance itself is regular. We use the complex bilinear extension of the spatial dot product.

\subsection*{Reading the proofs}
Section~\ref{sec:turn} gives the one-instant argument. With the first two arrays stationary, the force matrix is constant to second order in time. This leaves just enough information to compare the next two derivatives with a linear system. For the stronger tests, one coefficient from the dynamics must agree with a binomial coefficient from the potential. Section~\ref{sec:imag} supplies an imaginary-time restriction, motivated by Jandhyala \cite{vj}. Section~\ref{sec:gram} makes the four-derivative argument quantitative. Section~\ref{sec:example} proves sharpness.

Sections~\ref{sec:cut}--\ref{sec:spin} transfer the depth argument of Liu and Liu \cite{liu} to accelerating planar bodies. We use semialgebraic projection and curve selection as in \cite{bcr}. The problem of Liu and Liu concerns finiteness of central configurations. The estimate here bounds the force between complementary groups, for arbitrary configurations with a choice of sign for each complex length. Section~\ref{sec:rad} uses a theorem of Cartan \cite{cartan,ext} and the angular momentum estimate to prove Theorem~\ref{radius}. It also gives a restriction on the frequencies of any invariant probability on the orbit closure.

The elementary formal proof in Section~\ref{sec:formal} takes a different route through the real dynamics. It works directly with ordinary derivatives of the measured squared distances. It does not rely on a classification of constant-inertia solutions, on the complex arguments, or on numerical integration. Symbols and equation numbers are local to each section.

\tableofcontents
"""


CHAPTERS=[
    ("turn","How slowly can the shape change?","shape-turns"),
    ("imag","Even distance histories and imaginary time","../reversal"),
    ("gram","A quantitative test in three dimensions","four-derivatives"),
    ("example","A triangle that passes three derivative tests","triangle"),
    ("cut","The complex force across a cut","force-cuts"),
    ("entire","Planar orbits with entire distance data","holomorphic"),
    ("spin","Bounding a hidden rotation at a complex singularity","hidden-rotation"),
    ("rad","Complex disks and real frequencies","radius"),
]

def figure():
    data=json.loads((ROOT/"visualization"/"three.json").read_text())
    assert len(data["frames"])==81 and data["dt"]==.05
    def dot(x,y):
        return fsum(a*b for a,b in zip(x,y))
    def unit(x):
        return tuple(a/sqrt(dot(x,x)) for a in x)
    u=unit((-.72720918,.18143817,.66200226))
    a=(-.64125026,-.5236323,-.56089867)
    v=unit(tuple(b-c*dot(u,a) for b,c in zip(a,u)))
    assert abs(dot(u,v))<1e-12
    out=[r"\begin{center}\setlength{\unitlength}{1pt}\begin{picture}(414,128)"]
    def segment(p,q):
        x,y=p
        a,b=q
        out.append(r"\qbezier(%.3f,%.3f)(%.3f,%.3f)(%.3f,%.3f)"%
                   (x,y,(x+a)/2,(y+b)/2,a,b))
    for k,i in enumerate((0,40,80)):
        frame=data["frames"][i]
        points=frame["q"]
        assert abs(dist(points[1],points[2])-frame["lengths"][2])<1e-12
        cx=66+139*k
        def xy(x):
            return cx+27*dot(u,x),77+27*dot(v,x)
        pts=list(map(xy,points))
        out.append(r"\color{dim}\put(%d,77){\makebox(0,0){\small $+$}}"%cx)
        out.append(r"\color{dim!70}\linethickness{.6pt}")
        for j in (1,2):
            segment(pts[0],pts[j])
        out.append(r"\color[RGB]{161,60,27}\linethickness{1.5pt}")
        segment(pts[1],pts[2])
        for j,(x,y) in enumerate(pts):
            assert cx-60<x<cx+60 and 32<y<118
            out.append(r"\color{deep}" if j==0 else r"\color[RGB]{161,60,27}")
            out.append(r"\put(%.3f,%.3f){\circle*{%d}}"%(x,y,(7,5,6)[j]))
        out.append(r"\color{deep}\put(%d,20){\makebox(0,0){\small $t=%d$}}"%(cx,i//20))
        out.append(r"\put(%d,6){\makebox(0,0){\small $r_{23}=%.4f$}}"%(cx,frame["lengths"][2]))
    out.append(r"""\end{picture}
\par\smallskip
\begin{minipage}{.93\linewidth}\small\color{dim}
The orange side shortens by more than 28 percent while inertia rises by less than 0.22 percent. Each cross marks the center of mass. The fixed orthographic projection can foreshorten the triangle. The lengths below the frames use all three coordinates. Section~\ref{sec:example} certifies the motion. \href{https://github.com/nazeeh111/open-physics/blob/main/problems/saari/visualization/three.gif}{Watch the orbit.}
\end{minipage}\end{center}""")
    return "\n".join(out)


ENDING=r"""
\section{The single-instant test in Lean 4}\label{sec:formal}

Here is a second proof of sufficiency in Theorem~\ref{four}. It describes the proof checked in the ancillary Lean sources. In a finite-dimensional real inner product space take a collision-free solution on a convex time interval with nonempty interior. Center the positions and velocities. Let $x,w$ be those lists at the instant tested, and define a linear operator on lists by
\[
    (S y)_i=\sum_j m_j c_{ij}(y_j-y_i),\qquad
    c_{ij}=G/|x_i-x_j|^3\quad(i\ne j),\quad c_{ii}=0 .
\]
Set $a=Sx,\ b=Sw,\ d=Sa$. In this section $d$ denotes a vector list. Vanishing of the first two derivatives of the squared distances implies that the first two derivatives of every coefficient $c_{ij}$ vanish. The first four position derivatives are therefore $w,a,b,d$. In \fileref{DistanceDerivatives.lean} the variable coefficient is differentiated first, including a separate case for diagonal entries. The operator $S$ is frozen only after the two tests have been used.

\subsection*{From pairs to a skew generator}
Write $(y,z)_{ij}=\langle y_i,z_j\rangle$ for an array of products. The derivatives of the pair squares encode the derivatives of the centered Gram matrix by double centering. The file \fileref{EdgeJets.lean} performs this step. The four vanishing arrays are
\[
 \begin{aligned}
 &(x,w)+(w,x),\\
 &(x,a)+(a,x)+2(w,w),\\
 &(x,b)+(b,x)+3(w,a)+3(a,w),\\
 &(x,d)+(d,x)+4(w,b)+4(b,w)+6(a,a).
 \end{aligned}
\]
Apply $S$ separately to the left and right labels in the first two identities and use the last two. The results are
\[
     (w,a)+(a,w)=0,\qquad (w,b)+(b,w)+2(a,a)=0.
\]
These are the first two derivatives of the velocity Gram matrix. Weighted summation by parts, using $c_{ij}=c_{ji}$, now gives $(x,a)+(w,w)=0$. To see the last step put $D_{ij}=\langle x_i,a_j\rangle+\langle w_i,w_j\rangle$ and
\[
 F_{ij}=\langle x_i,x_j\rangle
       \big(\langle a_i,a_j\rangle+\langle b_i,w_j\rangle\big)
        -\langle a_i,x_j\rangle D_{ij}.
\]
The two second derivative identities give $F_{ij}+F_{ji}=2D_{ij}^2$.
For each fixed $j$, self-adjointness in the mass metric gives $\sum_i m_i F_{ij}=0$. Multiply by $m_j$, sum, and use positivity to conclude $D=0$.

Thus the rule on the list $R=(x,w)$ assigning $T=(w,a)$ satisfies
$\langle T_i,R_j\rangle+\langle R_i,T_j\rangle=0$ for every pair of entries. Each $T_i$ is in the span of $R$. Every dependence among $R_i$ therefore gives the same dependence among $T_i$, by testing against that span. This defines a skew linear map $J$ on the span. Extend by zero on its orthogonal complement. The file \fileref{FourGram.lean} proves the existence of $J$.

\subsection*{Why one instant controls the full interval}
On the centered phase space write $\mathcal F(x,w)=(w,a(x))$ for the actual Newtonian vector field. Let $\mathcal J$ act by $J$ on each component. Off collisions the field is continuously differentiable. Since $\langle h,Jh\rangle=0$, differentiating the inverse cubes in the direction of $\mathcal J$ gives zero. In particular
\[
                  D\mathcal F(y)\mathcal J y=\mathcal J\mathcal F(y).
\]
Along the actual trajectory $y$ the vector $z=\mathcal F(y)-\mathcal J y$ satisfies $z'=D\mathcal F(y)z$. It vanishes at the instant tested by $Jx=w,\ Jw=a$. Linear uniqueness propagates this zero forward and backward to every point of the given interval. The proof in \fileref{GeneratorOrbit.lean} bounds the operator on each compact subinterval separately. No global bound on the accelerations is assumed. In three dimensions a skew generator is cross product by a fixed vector.

\subsection*{Replay and boundary of the formal result}
Use the pinned Lean and Mathlib versions in the ancillary directory \fileref{lean}. After obtaining Mathlib's compiled cache, run \fileref{lake build Saari.DistanceDerivatives} and \fileref{lake env lean Verify.lean}. The theorem takes ordinary derivatives of the actual squared distances at an interior time. The proof does not assume constant scalar inertia. The converse is immediate for a rotation because the pair squares are constant. The numerical example, improvements to the order under extra hypotheses, quantitative bounds and complex continuation arguments are separate from this formalization.

The interval checker in the ancillary directory can be run with \fileref{python3 -B visualization/three.py}. It uses the standard library. The renderer also uses Pillow and Matplotlib. The \href{https://github.com/nazeeh111/open-physics/tree/main/problems/saari}{project page} gives the full verification instructions and the other manuscripts. The unrestricted scalar-inertia conjecture requires an additional argument.

\begin{thebibliography}{9}
\bibitem{vj} V. Jandhyala, \emph{Saari's conjecture when all bodies but one stay on a moving line}, \href{https://hexagonmath.org/pdf/2612.09343v1}{preprint 2612.09343v1}, December 2026.
\bibitem{liu} K. Liu and Y. Liu, \emph{Generic finiteness of planar central configurations in the Newtonian $N$-body problem}, \href{https://arxiv.org/abs/2612.21783}{arXiv:2612.21783}, December 2026.
\bibitem{bcr} J. Bochnak, M. Coste and M.-F. Roy, \emph{Real Algebraic Geometry}, Springer, 1998. \href{https://doi.org/10.1007/978-3-662-03718-8}{DOI}.
\bibitem{cartan} H. Cartan, \emph{Sur les systèmes de fonctions holomorphes à variétés linéaires lacunaires et leurs applications}, Ann. Sci. École Norm. Sup. (3) \textbf{45} (1928), 255--346. \href{https://doi.org/10.24033/asens.786}{DOI}.
\bibitem{ext} A. Eremenko, Z. Xu and T. Zhang, \emph{The modified Cartan conjecture}, \href{https://arxiv.org/abs/2609.23674}{arXiv:2609.23674}, 2026.
\bibitem{be} W. Bergweiler and A. Eremenko, \href{https://www.math.purdue.edu/~eremenko/dvi/radial-distr5.pdf}{\emph{Radially distributed values and normal families}}, Lemma 2.4.
\end{thebibliography}
\end{document}
"""


def section_text(no,key,path):
    text=(ROOT/"notes"/"continuation"/(path+".md")).read_text().split("\n",1)[1].strip()
    text=text.replace("**Theorem proposed for review.**","**Theorem.**")
    text=text.replace("**Result proposed for review.**","**Theorem.**")
    text=re.sub(r"(?m)^## [1-9]\. ","## ",text)
    if key=="example":
        text=text.split("## Replay")[0].split("\n",2)[-1].strip()
        text=text.replace("in the second case of","in the tilted case of")
    if key=="cut":
        text=text.replace("Sections 2 and 3","Subsections 6.2 and 6.3")
    if key=="entire":
        text=text.replace("from Section 1","from Subsection 7.1")
        text=text.split("For comparison the [finite exponential")[0].rstrip()
    if key=="spin":
        text=text.replace("Section 2 of the holomorphic proof","Subsection 7.2")
    if key in ("turn","spin"):
        text=re.sub(r"Section ([1-4])\b",rf"Subsection {no}.\1",text)
    for url,sec in [("four-derivatives.md",4),("shape-turns.md",2),("force-cuts.md",6),
                    ("holomorphic.md",7),("../reversal.md",3),("../transverse.md",3)]:
        text=re.sub(r"\[([^\]]+)\]\("+re.escape(url)+r"\)",rf"\1 of Section {sec}",text)
    return text

def manuscript():
    parts=[HEADER,figure(),INTRO]
    for no,(key,title,path) in enumerate(CHAPTERS,2):
        if key=="gram":
            parts.append(r"\clearpage")
        parts.append(r"\section{"+title+r"}\label{sec:"+key+"}")
        parts.append(typeset.body("shape-"+key,section_text(no,key,path)))
    parts.append(ENDING)
    return "\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()).rstrip()+"\n"

def downstream():
    text=(ROOT/"lean/Acceptance.lean").read_text()
    part=text[text.index("abbrev R3 :="):text.index("theorem fixed_spatial")]
    test=text[text.index("/-- At one interior instant"):text.index("theorem plane_spatial")]
    return ("import Saari.DistanceDerivatives\n\nnoncomputable section\n"
        "namespace Saari.Mechanics.Acceptance\n\n"+part+test+
        "end Saari.Mechanics.Acceptance\nend\n").encode()

def lean_sources(name="Saari.DistanceDerivatives"):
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
    "visualization/three.py","visualization/three.json","visualization/render_three.py",
    "checks/jets/check.py","notes/continuation/check_four.py",
    "lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json",*lean_sources(),
]

def write_archive(tex,check):
    names={"shape.tex":tex, "anc/lean/Verify.lean":downstream()}
    names.update({"anc/"+p:(ROOT/p).read_bytes() for p in INPUTS})
    out=HERE/"shape-source.zip"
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
    log=(folder/"shape.log").read_text(errors="replace")
    for msg in ("LaTeX Warning:","Overfull","Missing character","undefined references","Package amsmath Warning"):
        if msg in log:
            print("\n".join(l for l in log.splitlines() if msg in l)[:580])
            raise ValueError(msg)
    return (folder/"shape.pdf").read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--build",type=Path,help="Directory for TeX intermediates")
    parser.add_argument("--clean",action="store_true",help="Rebuild from the exact source archive")
    args=parser.parse_args()
    tex=HERE/"shape.tex"
    pdf=HERE/"shape.pdf"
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
        with tempfile.TemporaryDirectory(prefix="shape-") as t:
            out=Path(t)
            # The archive paths and every byte have been verified above.
            with zipfile.ZipFile(bundle) as a:
                a.extractall(out)
            data=compile_pdf(out/tex.name,out)
            assert data==pdf.read_bytes()
            print("PASS byte-identical clean PDF",hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    main()
