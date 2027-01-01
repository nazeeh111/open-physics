"""Assemble the independent arbitrary-body manuscript and check its archive."""
import argparse
import hashlib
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
    "Long contact and force bounds for the Newtonian moment of inertia").replace(
    "Proposed proof, 31 December 2026","Analytical results, 1 January 2027") + r"""
\title[Contact and force bounds in celestial mechanics]{Long contact and force bounds for the Newtonian moment of inertia}
\author{Open Physics research notes}
\date{1 January 2027. Research manuscript for independent review.}
\subjclass[2020]{70F10, 70F15, 34A34, 33C45}
\keywords{Saari's conjecture, angular momentum, Legendre polynomials, central configurations, finite contact}
\newcommand{\Nbody}{\textit{N}-body}
\begin{document}
\begin{abstract}
For every $N\ge3$ we construct spatial Newtonian motions with positive masses, zero angular momentum and a prescribed first sign of change in the scalar moment of inertia at order $4N-6$. All preceding positive-order derivatives vanish. At fixed masses these derivatives and the angular momentum have independent differentials. The construction uses nearby Kepler circles and interpolation on consecutive Legendre nodes. It also gives motions having exactly the same inertia at any $4N-6$ prescribed distinct times. For a truly constant-inertia trajectory we obtain a quantitative lower bound on the tangential force and, when $N\ge4$, a forbidden interval above the absolute minimum of the normalized potential. We also exclude persistent near-equidistance of the centers of four tight groups of arbitrary sizes.
\end{abstract}
\maketitle
\section*{Why instantaneous evidence can mislead}
Saari's question concerns an identity on a time interval. How long can an actual nonrigid orbit evade a test based on a finite record? How does exact constancy constrain the forces? We study both questions for arbitrary finite body count in real three-space. The sensitivity is already visible in the following five-body example.
\begin{center}
\renewcommand{\arraystretch}{1.17}\setlength{\tabcolsep}{8pt}
\begin{tabular}{@{}ll@{}}
\toprule
\textbf{Five distinct positive masses}&\textbf{Certified observation}\\\midrule
Barycentric angular momentum & zero\\
Initial spatial rank & three\\
First thirteen derivatives of inertia & zero\\
First nonconstant Taylor coefficient & $10^{-71}<[t^{14}] I<2\cdot10^{-71}$\\
One edge at $t=1/500$ & more than three times its initial length\\
Relative inertia change on $[0,1/500]$ & less than $10^{-20}$ in absolute value\\\bottomrule
\end{tabular}
\end{center}
The numbers refer to the units and exact root in Section~\ref{sec:cert}.
The coefficient alone proves nonconstancy. For $N\ge4$ the general construction can have full affine rank, and the permitted masses include an open set. We do not claim the same contact at every mass vector.

The results here are independent of the proposed proof for four bodies in space. No argument in this paper settles Saari's conjecture for all finite $N$. In particular, the examples concern finite contact, and the force estimate constrains what a genuine counterexample would have to do.
\clearpage
\section{Setting and guide to the results}
For a collision-free Newtonian motion take the gravitational constant $G>0$, positive masses $m_i$ with sum $M$, and coordinates $q_i$ relative to the center of mass in an inertial frame. Write $r_{ij}=|q_i-q_j|$. Newton's equations and the positive magnitude of the potential are
\[
 \ddot q_i=G\sum_{j\ne i}m_j\frac{q_j-q_i}{r_{ij}^3},\qquad
 U=G\sum_{i<j}m_i m_j/r_{ij}.
\]
Let $I=\sum m_i|q_i|^2$, $K=\sum m_i|\dot q_i|^2$ and $E=K/2-U$.
Summing pairwise forces gives $\sum m_i q_i\cdot\ddot q_i=-U$ and differentiating gives energy conservation. Thus $I''=2K-2U=4E+2U$. If $I$ is constant on a time interval with interior, $K=U=-2E$ is also constant. Analyticity propagates these identities through the maximal collision-free interval. Every $r_{ij}$ is at least $Gm_i m_j/U$, while the inertia and speed bounds give a compact set of phase states. Real solutions therefore extend in both time directions.

The angular momentum $L=\sum m_i q_i\times \dot q_i$ is conserved by pair cancellation. With $\Omega=L/I$ one has
\[
 IK-|L|^2= I\sum_i m_i
 \big(|\dot q_i-\Omega\times q_i|^2+(\Omega\cdot q_i)^2\big).
\]
On a constant-inertia orbit, equality at one time therefore gives uniform rotation about a fixed axis. Conversely in a uniform rotation the axial accelerations vanish. Multiplying their equations by the mass-weighted axial positions and summing forces all axial positions to agree, hence to vanish by centering. Equality follows.

The inverse distances $s_{ij}=1/r_{ij}$ satisfy
$\dot s_{ij}=-s_{ij}^3(q_i-q_j)\cdot(\dot q_i-\dot q_j)$. With these coordinates Newton's field is polynomial. Section~\ref{sec:detector} deduces a finite test from that fact. Sections~\ref{sec:jets}--\ref{sec:obs} show why both high order and the number of bodies matter. Section~\ref{sec:cert} gives explicit finite calculations. The force and group estimates in Sections~\ref{sec:gradient} and~\ref{sec:clusters} can be read independently.

The three-body theorem \cite{moe} and the planar work \cite{mc,spine} illustrate the algebraic difficulty of excluding a varying distance array. The use of Gram matrices is related to the reduction in \cite{lag}. Our contact argument uses the real initial-value problem and two ordered limits. It assumes no algebraic continuation of positions or distances beyond local real analyticity.

Letters and equation numbers are local to each section. We spell out the scalings when they change. Ordinary physical time is used unless a rescaled time is specified.
"""
CHAPTERS = [
    ("detector","A single polynomial on an inertia level","notes/detector.md"),
    ("jets","Arbitrarily long contact as the body count grows","notes/jet-families.md"),
    ("zero","The zero angular momentum condition","notes/zero-contact.md"),
    ("obs","Recording a common inertia at prescribed times","notes/observations.md"),
    ("cert","Five and seven positive masses with certified derivatives","checks/contact/README.md"),
    ("gradient","A tangential force estimate and an exclusion near the minimum","notes/gradient-gap.md"),
    ("clusters","The centers of four tight groups","notes/clusters/centers.md"),
]

def section_text(k,path):
    text=(ROOT/path).read_text().split("\n",1)[1].strip()
    text=text.split("## Reproduce these certificates")[0]
    text=text.replace("**Theorem proposed for review.**","**Theorem.**")
    text=text.replace("This note gives two proposed quantitative results","We give two quantitative results")
    text=text.replace("The [Lean theorem](../../lean/Saari/Clusters.lean)", "The formal theorem")
    text=text.replace("In this note", "In this section")
    if k=="cert":
        text=text.replace("[five.json](five.json)",r"\fileref{five.json}").replace(
            "[seven.json](seven.json)",r"\fileref{seven.json}")
    # References to numbered steps within a section become local subsection references.
    no=2+[a for a,b,c in CHAPTERS].index(k)
    auto = 1 if k in {"jets","clusters"} else 0
    text=re.sub(r"(?m)^## [1-9][.] ","## ",text)
    text=re.sub(r"Section ([1-9])\b",lambda m:"Subsection "+str(no)+"."+str(int(m[1])+auto),text)
    text=text.replace("in (6) of that construction","in (6) of Section 3").replace(
        "the preceding note","Section 3")
    if k=="detector":
        text=text.replace("Use [the usual polynomial lift](continuation/recurrence.md)", "Use the polynomial lift of Section 1")
    if k=="clusters":
        text=text.replace("As in the [single-interval estimate](../../checks/shell/shell128.md), whenever","Whenever")
        text=text.replace("Each modified ray has norm at most",r"""To verify the lower bound expand $|Yc|^2=-\sum_{i<j}c_i c_j |x_i-x_j|^2$. The opposite-sign absolute products sum to one and the like-sign products to $1-T_c/2$. Each modified ray has norm at most""")
        text=text.replace("The cosine rule gives",r"""Indeed $s-\omega^{-2}s^{-2}$ increases from $-E$ to $E$ on $[1,h]$. Two distinct rays from the same vertex have cosine in $[0,q]$ by the cosine law. The lower bound uses $h^2<2$. For the upper bound set the opposite side to one and maximize in the two adjacent sides. Both partial derivatives are positive since twice the minimum squared length exceeds the maximum squared length. Expansion of the square, retaining the diagonal terms, gives""")
    return text


def five_motion():
    """Vector figure with a fixed camera centered at body 1.

    The paper proves an error below 2*t^2 on each relative displacement
    from the straight prediction. Use constant reference units on all panels.
    """
    import json
    import math
    data=json.loads((ROOT/"checks/contact/five.json").read_text())
    t=list(map(float,data["center"]))
    plane=[t[15],-.05,0.]
    points=[(1.,0.,0.)]
    for y,z,r in zip(plane,t[10:13],[1.,t[8],t[9]]):
        x=math.sqrt(1-y*y-z*z)
        points.append((1+r*t[13]*x,r*t[13]*y,r*t[13]*z))
    def unit(x):
        d=math.hypot(*x)
        return tuple(u/d for u in x)
    velocities=[]
    for i,x in enumerate(points):
        e=unit(x)
        if i==0:
            b=(0.,0.,1.)
        else:
            a=(0.,t[14],-1.)
            d=sum(v*w for v,w in zip(a,e))
            b=unit([v-d*w for v,w in zip(a,e)])
        speed=(1+t[i])/math.sqrt(math.hypot(*x))
        velocities.append(tuple(speed*u+t[4+i]*w for u,w in zip(b,e)))
    lines=[r"\begingroup\setlength{\unitlength}{1pt}",
           r"\definecolor{edge}{RGB}{170,67,29}",
           r"\begin{center}\begin{picture}(405,181)"]
    def line(a,b,col,lw):
        mid=[(x+y)/2 for x,y in zip(a,b)]
        dots="".join("(%.3f,%.3f)"%tuple(x) for x in (a,mid,b))
        lines.append(r"{\color{"+col+r"}\linethickness{"+str(lw)+r"pt}\qbezier"+dots+"}")
    for k in range(3):
        dx=52+134*k
        if k:
            line((dx-52,8),(dx-52,166),"deep!22",.6)
        time=k/1000
        pts=[]
        for i in range(4):
            vec=[points[i][j]-points[0][j]+time*(velocities[i][j]-velocities[0][j])
                 for j in [0,2]]
            pts.append((dx+34000*vec[0],133+34000*vec[1]))
        lines.append(r"\put(%d,175){\makebox(0,0){\small $t=%s$}}"%
                     (dx+15,["0","1/1000","1/500"][k]))
        for i in range(4):
            for j in range(i):
                line(pts[i],pts[j],"deep!42",.6)
        line(pts[0],pts[1],"edge",1.55)
        offsets=[(-8,0),(8,-1),(8,3),(-5,6)]
        if k==0:
            offsets=[(-8,0),(9,-1),(10,3),(-6,-1)]
        for i,((x,z),(a,b)) in enumerate(zip(pts,offsets)):
            col="edge" if i<2 else "deep"
            lines.append(r"\put(%.3f,%.3f){\color{%s}\circle*{4.4}}"%(x,z,col))
            lines.append(r"\put(%.3f,%.3f){\makebox(0,0){\color{%s}\scriptsize\bfseries %d}}"%
                         (x+a,z+b,col,i+1))
        line((dx-27,15),(dx-27,49),"dim",.8)
        line((dx-29,15),(dx-25,15),"dim",.8)
        line((dx-29,49),(dx-25,49),"dim",.8)
        lines.append(r"\put(%d,32){\makebox(0,0)[r]{\scriptsize $10^{-3}$}}"%(dx-32))
    lines.append(r"""\end{picture}\end{center}
\noindent{\small\color{dim}\textbf{A close encounter in the five-body example.}
The view follows body 1 and projects onto the $E_1,E_3$ plane with the
same length scale in all three panels. The primary is outside the frame.
The orange edge more than triples in three dimensions. The drawing uses
the linear predictions from the stored center. At the last time the dynamical
error bound on a relative displacement is $8\cdot10^{-6}$, or about $0.27$
point here. The input rounding is negligible at the displayed scale.
Section~\ref{sec:cert} verifies the motion between the displayed instants.}
\par\medskip\endgroup""")
    return "%\n".join(lines)


def manuscript():
    parts=[HEADER]
    for k,title,path in CHAPTERS:
        text=section_text(k,path)
        if k in {"jets","cert","gradient"}:
            parts.append(r"\clearpage")
        parts.append(r"\section{"+title+r"}\label{sec:"+k+"}")
        prose=typeset.body(k,text)
        if k=="cert":
            tag=r"\subsection{Encoding the initial conditions}"
            assert tag in prose
            prose=prose.replace(tag,five_motion()+"\n"+tag)
        parts.append(prose)
    parts.append(r"""
\section*{Verification and scope}
The seven-body and five-body enclosures use the two exact input boxes in the archive. Run \fileref{zero.py} and \fileref{encounter.py} in \fileref{anc/checks/contact}. The direct output is a check of integer inequalities and enclosures. The proof of their mathematical implications is in Section~\ref{sec:cert}. The optional root searches are distinct from verification. The Legendre and force scripts test intermediate identities on specific inputs. The arguments for arbitrary body count use equations and inequalities valid at every indicated parameter.

The separate \href{https://github.com/nazeeh111/open-physics/tree/main/problems/saari/lean}{Lean library}
verifies the mechanical reductions, the finite derivative principle, the polynomial detector in Section~\ref{sec:detector} and the normalized four-group theorem in Section~\ref{sec:clusters}. The proofs of long contact and the quantitative force estimates are analytic arguments outside that library.
""")
    parts.append(typeset.END)
    return "\n".join(line.rstrip() for line in "\n\n".join(parts).splitlines()).rstrip()+"\n"


INPUTS=[
    "checks/contact/five.json","checks/contact/seven.json",
    "checks/contact/legendre.py","checks/contact/zero.py","checks/contact/encounter.py",
    "checks/jets/check.py","checks/jets/roots.json","notes/check_gradient.py",
]


def write_archive(tex,check):
    names={"contact.tex":tex}
    names.update({"anc/"+p:(ROOT/p).read_bytes() for p in INPUTS})
    out=HERE/"contact-source.zip"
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
    log=(folder/"contact.log").read_text(errors="replace")
    for msg in ("LaTeX Warning:","Overfull","Missing character","undefined references","Package amsmath Warning"):
        if msg in log:
            print("\n".join(l for l in log.splitlines() if msg in l)[:580])
            raise ValueError(msg)
    return (folder/"contact.pdf").read_bytes()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--build",type=Path,help="Directory for TeX intermediates")
    parser.add_argument("--clean",action="store_true",help="Rebuild from the exact source archive")
    args=parser.parse_args()
    tex=HERE/"contact.tex"
    pdf=HERE/"contact.pdf"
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
        with tempfile.TemporaryDirectory(prefix="contact-") as t:
            out=Path(t)
            # The archive paths and every byte have been verified above.
            with zipfile.ZipFile(bundle) as a:
                a.extractall(out)
            data=compile_pdf(out/tex.name,out)
            assert data==pdf.read_bytes()
            print("PASS byte-identical clean PDF",hashlib.sha256(data).hexdigest())


if __name__=="__main__":
    main()
