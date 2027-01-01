"""Generate the technical amsart manuscript from the linked mathematical notes.

Only the standard library and pdfLaTeX are needed. The generated TeX file is
self-contained. No network resources are used in the typesetting process.
"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess
import zipfile

PAPER=Path(__file__).resolve().parent
ROOT=PAPER.parent
GEO=ROOT/"notes"/"geometry"

# The first value in a pair is also the stable cross-reference key.
CHAPTERS=[
 ("Real motion and complex distance data",[
   ("overview","The proposition and the structure of the proof"),
   ("fixed","Fixed distances and uniform rotation"),
   ("two-modes","Two fixed label patterns and finite velocity fibers"),
 ]),
 ("A finite boundary and the larger dimensions",[
   ("adjacent-boundary","A finite adjacent collision in three dimensions"),
   ("all-adjacent","Excluding exceptional finite adjacent collisions"),
   ("infinity","A single zero at infinity in dimension three"),
   ("two-zeros","Two zeros at infinity in dimension three"),
 ]),
 ("Boundary curves on a distance surface",[
   ("surface-single","A single zero and the determinant test"),
   ("surface-mixed-adjacent","Two adjacent zeros on a surface"),
   ("surface-disjoint","The two disjoint zeros and their radial equations"),
   ("disjoint-fast","Disjoint zeros on the faster time scale"),
   ("disjoint-natural","Disjoint zeros on the natural time scale"),
   ("surface-path","Three zeros forming a path"),
   ("path-active","A path with an active middle force"),
   ("path-local","A path with an inactive middle force"),
   ("surface-triangle","Three zeros forming a triangle"),
   ("surface-incidence","Why three zero spokes are necessary"),
   ("surface-star","The leading equations with three zero spokes"),
   ("star-line","Four points on the null conic"),
 ]),
 ("Poles on a distance curve",[
   ("curve-rank","The full-rank alternatives"),
   ("full-star","A triangle of maximal edges"),
   ("matching","Two disjoint maximal edges at full rank"),
   ("curve-single","Five maximal edges"),
   ("curve-two","Four maximal edges and the two-vector frame"),
   ("curve-path","A path of maximal edges"),
   ("path-exclusion","Incompatible coefficients on a path"),
   ("rectangle","Two disjoint maximal edges at rank two"),
   ("adjacent-maximal","Two adjacent maximal edges"),
   ("tied-adjacent","The equal-endpoint calculation"),
   ("adjacent-resonance","The exceptional adjacent balance"),
 ]),
 ("One body on all three maximal edges",[
   ("star-reduction","The inner triangle and its two modes"),
   ("star-slow","Shrinking lengths with zero scaled drift"),
   ("star-fast","Shrinking lengths with nonzero scaled drift"),
   ("star-norm","A polynomial sign test for the inner masses"),
   ("equal-star","The equal inner triple"),
   ("star-scalar","A scalar limiting force"),
   ("star-collinear","A nonscalar collinear limit"),
   ("star-rank-one","A singular force and an invertible inner Gram matrix"),
   ("rank-separation","Separating shapes by the normalized mass product"),
 ]),
 ("The last pole count",[
   ("cycles","Two binaries and the angular invariant"),
   ("equal-cycles","The equal-mass frequency calculations"),
   ("cycle-tie","A mixed frequency with two mass pairs"),
   ("cycle-contact","The signed-length count for arbitrary masses"),
   ("closing","Completion of the proposed proof and its limits"),
 ]),
]
KEYS={k for name,items in CHAPTERS for k,title in items}

HEADER=r"""\documentclass[10pt,reqno]{amsart}
% Omit the path-dependent PDF trailer identifier for clean builds.
\ifdefined\pdftrailerid\pdftrailerid{}\fi
\usepackage[T1]{fontenc}
\usepackage{lmodern,amssymb,graphicx,booktabs,array,longtable,microtype,xcolor}
\usepackage[letterpaper,top=28mm,bottom=29mm,left=29mm,right=29mm,headheight=12pt]{geometry}
\definecolor{deep}{RGB}{9,82,80}
\definecolor{dim}{RGB}{54,74,79}
\usepackage[unicode,bookmarksnumbered,colorlinks,linkcolor=deep,urlcolor=deep,citecolor=deep]{hyperref}
\hypersetup{pdftitle={Constant scalar inertia for four Newtonian bodies in space},
 pdfauthor={Open Physics research notes},pdfsubject={Proposed proof, 31 December 2026}}
\urlstyle{same}
\newtheorem{theorem}{Theorem}
\newcommand{\fileref}[1]{\texttt{\small #1}}
\newcommand{\stage}[1]{\clearpage\phantomsection
 \pdfbookmark[0]{#1}{stage\thepage}
 \noindent{\color{deep}\sffamily\small\bfseries\MakeUppercase{#1}}\par
 \vspace{3pt}{\color{deep}\hrule height .55pt}\medskip}
\newsavebox{\eqbox}
\newcommand{\block}[3]{%
 \par\addvspace{6pt}\begingroup
 \sbox{\eqbox}{$\displaystyle #3$}%
 \dimen0=\linewidth\relax
 \if\relax\detokenize{#2}\relax\else\advance\dimen0 by -43pt\fi
 \noindent\hbox to \linewidth{\hfil
 \ifdim\wd\eqbox>\dimen0
 \typeout{FIT #1 width=\the\wd\eqbox, available=\the\dimen0}%
 \resizebox{\dimen0}{!}{\usebox{\eqbox}}%
 \else\usebox{\eqbox}\fi
 \hfil\if\relax\detokenize{#2}\relax\else\llap{\normalfont(#2)}\fi}\par
 \endgroup\addvspace{6pt}\noindent\ignorespaces}
\setlength{\emergencystretch}{2em}
\setlength{\parskip}{2.5pt plus 1pt}
\setlength{\parindent}{12pt}
\allowdisplaybreaks
\raggedbottom
\setcounter{tocdepth}{1}
\setcounter{secnumdepth}{2}
\title[Constant scalar inertia for four bodies]{Constant scalar inertia for four Newtonian bodies in space}
\author{Open Physics research notes}
\date{31 December 2026. Research draft for independent review.}
\subjclass[2020]{70F10, 70F15, 37N05, 14H05}
\keywords{Saari's conjecture, Newtonian dynamics, algebraic curves, angular momentum}
\begin{document}
\begin{abstract}
We propose a proof that a collision-free Newtonian motion of four positive
point masses in three-dimensional space with constant scalar inertia
about the center of mass is a relative equilibrium. We work with the
complex algebraic closure of the real distance trajectory. A finite
boundary argument bounds its dimension by three. We analyze the
projective boundary in dimensions three and two, and use local orders
and a global count of signed lengths in dimension one. The argument
includes degenerate configurations and exceptional mass ratios. Several
steps use exact, reproducible algebraic calculations. The full proof
has not been formalized in a proof assistant. For arbitrary body count
we give a dimension bound and a rigidity criterion using two fixed
patterns of labels. The general conjecture remains open here.
\end{abstract}
\maketitle
\begin{theorem}[Four bodies, proposed]\label{th:main}
Let $G>0$ and $m_i>0$ for $1\le i\le4$. Let $x_i$ be a collision-free
solution on an interval with nonempty interior of
\[
 \ddot x_i=G\sum_{j\ne i}m_j\frac{x_j-x_i}{|x_j-x_i|^3},
 \qquad x_i\in\mathbb R^3.
\]
Set $q_i=x_i-\sum_j m_j x_j/\sum_j m_j$.
If $\sum_i m_i |q_i|^2$ is constant, then
$\dot q_i=\Omega\times q_i$ for a single constant vector $\Omega$.
\end{theorem}
\noindent\textbf{Status and provenance.}
This is a proposed argument, supplied with its algebraic checks for
scrutiny. The finite-velocity method and the use of the algebraic
boundary build on Mitra and Cao's planar work \cite{mc,spine}.
We do not assume their four-body theorem. Our separate Lean library
checks mechanical reductions and other auxiliary results. For the
three-body result and the matrix formulation see \cite{moe,lag}. The
elimination of positive-dimensional distance closures is a mathematical
argument outside that library. The manuscript makes no priority claim.
\par\medskip
\noindent\textbf{How to read the proof.}
Section~\ref{sec:overview} specifies the cases and the dependencies.
Equation references are local to a section unless another section is
named. Sections can use different mass and length units. In complex
calculations a square denotes a bilinear square. A \emph{unit} in a
local series means a finite, nonzero leading value of order zero.
A few shorter arguments under extra mass assumptions are included as
checks. Each such restriction is identified where it occurs.
\clearpage
{\small\setlength{\parskip}{0pt}\tableofcontents}
"""

CLOSING=r"""The proof of the four-body statement now follows by exhaustion. The reductions for generic masses retained in the component calculations are dispensable.

**Proof of Theorem 1.** Use the real virial identity, then [the finite boundary argument](adjacent-boundary.md) to obtain $d\le3$. The [one-zero test](infinity.md) and [two-zero test](two-zeros.md) exclude $d=3$. If $d=2$, the [incidence argument](surface-incidence.md) forces a component with three zero spokes. The [null-conic argument](star-line.md) excludes it. In dimension one choose a pole. A [full-rank limit](curve-rank.md) requires either a [matching](matching.md) or a [triangle](full-star.md), both impossible. The rank-independent [five-edge proof](curve-single.md), [path proof](path-exclusion.md), [rectangle proof](rectangle.md) and [adjacent calculation](adjacent-resonance.md) remove five edges, a path of three and both patterns with two. The [inner reduction](star-reduction.md), [shrinking-triple analysis](star-fast.md), [scalar calculation](star-scalar.md), [collinear calculation](star-collinear.md) and [singular force calculation](star-rank-one.md) remove a star of three. Finally four edges must form a cycle and the [global pole count](cycle-contact.md) yields a contradiction. Thus $d=0$. The [fixed-distance proof](entire.md) gives uniform rotation. $\square$

**Limits.** The number of independent centered labels of four bodies equals the ambient dimension. A triangular inner cluster leaves a two-dimensional centered label space, on which a nonscalar force has at most two distinct eigenvalues. For five bodies neither the list of boundary graphs nor the two-mode calculations used here suffice. The general conjecture requires further work.

**Reproducibility.** The exact calculations named in the text accompany this manuscript. From the project directory run `python3 -B verify.py boundary curves projection` with SymPy and a C++17 compiler. See the verification guide for the numerical experiments, the independent mechanics proofs, and the checks of alternative calculations. The computations concern necessary coefficients of hypothetical algebraic branches. A finite sample of physical trajectories cannot establish Theorem 1."""
END=r"""
\begin{thebibliography}{9}
\bibitem{mc} A. Mitra and P. M. Cao, \emph{Saari's conjecture for four
equal masses in the plane}, arXiv:2612.01111v2, 7 December 2026.
\href{https://arxiv.org/abs/2612.01111v2}{Preprint}.
\bibitem{spine} A. Mitra and P. M. Cao, \emph{The Saari project},
\href{https://saariproject.web.illinois.edu/}{University of Illinois project page}
and \href{https://github.com/am610/SAARI/tree/fee0cb5e09ac1836946ad67e22ab1bbdc9f90dca}{pinned source tree}.
The longer manuscript proposes a positive-mass planar extension.
\bibitem{moe} R. Moeckel, \emph{A proof of Saari's conjecture for the
three-body problem}, Discrete Contin. Dyn. Syst. Ser. S \textbf{1}
(2008), \href{https://doi.org/10.3934/dcdss.2008.1.631}{DOI}.
\bibitem{lag} A. Chenciner, \emph{The Lagrange reduction of the $N$-body problem},
\href{https://arxiv.org/abs/1111.1334}{arXiv:1111.1334}.
\end{thebibliography}
\end{document}
"""


def source(key):
    if key=="closing":return CLOSING
    if key=="overview":
        v=(GEO/"README.md").read_text().split("## 1. ",1)[1]
        v="## "+v
        v=v.split("## 5. ",1)[0]
        v=re.sub(r"(?m)^## [1-4]\. ","## ",v)
        return v
    if key=="fixed":
        v=(ROOT/"notes/continuation/entire.md").read_text()
        return v.split("## From constant distances to uniform rotation",1)[1]
    path=ROOT/"notes/two-modes.md" if key=="two-modes" else GEO/(key+".md")
    v=path.read_text().split("\n",1)[1].strip()
    if key=="surface-single":
        v="**Dependencies.** This section presents the earlier generic calculation in full. For arbitrary masses we use its frame, the treatment of a single varying column at natural time, the fast grouping and the determinant obstruction for the cubic. The parts that use generic mass hypotheses, including the resultant specialization, are replaced by [the incidence proof](surface-incidence.md).\n\n"+v
    if key=="surface-star":
        v=v.split("## A full-rank limiting motion with three null columns",1)[1].split("## Removing the radial velocity",1)[0]
        v="Use only the leading equations here, for a two-dimensional distance closure with three zero spokes at the generic point of a boundary component. The general exclusion follows in [the null-conic proof](star-line.md).\n\n"+v
    if key=="surface-path":
        v=v.split("## An independent elimination for generic mass ratios",1)[0]
        v=re.sub(r"The earlier rank and elimination checks.*?ratios\.","",v)
    if key=="cycles":
        v=v.split("## Global consequence for generic masses",1)[0]
        v=re.sub(r"For algebraically independent mass ratios, a nonconstant distance curve cannot have only poles of this type\.","The final counting argument applies to all positive masses.",v)
    if key=="star-reduction":
        v=v.split("### Scalar force",1)[0]
        v=v.replace("## Exclusion of all three systems at algebraically independent mass ratios","## Excluding a defective eigenvalue and computing the first corrections")
        v="**Use in the proof.** This section includes an earlier generic argument for shrinking lengths. The following two sections replace that step for all positive masses. They also give a projection bound in the scalar case. The weak-pole exclusions and the reduction for three units here apply to arbitrary masses.\n\n"+v
    v=v.replace("Run `python3 -B check_rank_equal.py` for (11) and `python3 -B check_rank_separation.py` for the distinct case.", "The command `python3 -B check_rank_equal.py` checks (11). For distinct lengths run `python3 -B check_rank_separation.py`.")
    return v


def clean(s):
    return s.replace("–","--").replace("’","'").replace("“","``").replace("”","''").replace("ö",r'\"o')


def esc(x):
    return re.sub(r"([%#&_])",r"\\\1",clean(x))


def inline(v):
    pieces=[]
    rx=r"\$[^\$]+\$|`[^`]+`|\[[^\]]+\]\([^\)]+\)|\*\*.*?\*\*"
    pos=0
    for m in re.finditer(rx,v,re.S):
        pieces.append(esc(v[pos:m.start()]))
        pos=m.end()
        x=m[0]
        if x.startswith('$'):
            pieces.append(clean(x))
        elif x.startswith("`"):
            pieces.append(r"\fileref{"+esc(x[1:-1])+"}")
        elif x.startswith('**'):
            pieces.append(r"\textbf{"+inline(x[2:-2])+"}")
        else:
            name,url=x[1:-1].split("](",1)
            dest=Path(url.split("#")[0]).stem
            if dest=="entire":dest="fixed"
            if url.startswith("https://"):
                pieces.append(r"\href{"+url.replace("#",r"\#")+"}{"+inline(name)+"}")
            elif dest in KEYS:
                if name.endswith(".md"):
                    pieces.append(r"Section~\ref{sec:"+dest+"}")
                else:
                    pieces.append(inline(name)+r" (\S\ref{sec:"+dest+"})")
            elif url.endswith((".py",".cpp")):
                item=Path(url).name
                label=r"\fileref{"+esc(item)+"}"
                if not name.endswith((".py",".cpp")):label=inline(name)+" ("+label+")"
                pieces.append(label)
            else:
                pieces.append(inline(name))
    pieces.append(esc(v[pos:]))
    return "".join(pieces)


def display(v,key,number):
    tag=""
    r=re.search(r"\\tag\{([^}]+)\}",v)
    if r:
        tag=r[1]
        v=v[:r.start()]+v[r.end():]
    elif (r:=re.search(r"\s{3,}\(([0-9]+[a-z]?)\)\s*$",v)):
        tag=r[1]
        v=v[:r.start()]
    v=clean(v.strip()).replace("{split}","{aligned}")
    v=re.sub(r"(\\begin\{aligned\}\s*)\[",lambda m:m[1]+"{}[",v)
    v=re.sub(r"(\\\\\s+)\[",lambda m:m[1]+"{}[",v)
    return r"\block{"+key+"-"+str(number)+"}{"+tag+"}{\n"+v+"\n}"


def normal(text):
    text=re.sub(r'(?m)^\$$',lambda m:'$$',text)
    return re.sub(r'(?<!\\)\\([()\[\]])',lambda m:'$$' if m[1] in '[]' else '$',text)


def table(block):
    lines=block.splitlines()
    count=len(lines[0].strip('|').split("|"))
    widths={2:[.258,.68],3:[.57,.17,.15],4:[.19,.18,.22,.26]}[count]
    def fmt(line):
        vals=line.strip("|").split("|")
        assert len(vals)==len(widths),vals
        return " & ".join(inline(v.strip()) for v in vals)+r" \\[2pt]"
    spec="".join(r">{\raggedright\arraybackslash}p{"+str(d)+r"\linewidth}" for d in widths)
    return "\n".join([r"{\small\setlength{\tabcolsep}{3pt}\begin{longtable}{@{}"+spec+"@{}}",
                      r"\toprule",fmt(lines[0]),r"\midrule\endhead",
                      *(fmt(x) for x in lines[2:]),r"\bottomrule\end{longtable}}"])


def body(key,text=None):
    text=normal(source(key) if text is None else text).strip()
    text=re.sub(r"(?m)^([*+-] |\d+\. )",r"\n\n\1",text)
    parts=re.split(r"(\$\$.*?\$\$)",text,flags=re.S)
    items=[]
    for n,part in enumerate(parts):
        if n%2:
            items.append(display(part[2:-2],key,(n+1)//2))
            continue
        for block in re.split(r"\n\s*\n",part):
            block=block.strip()
            if not block:continue
            if block.startswith("##"):
                title=block.lstrip("# ").strip()
                heading="subsubsection" if block.startswith("###") else "subsection"
                items.append("\\"+heading+"{"+inline(title)+"}")
            elif block.startswith("|"):
                items.append(table(block))
            elif block.startswith(("* ","- ","+ ")):
                items.append(r"\noindent\hangindent=1.5em\hbox to1.5em{\hfil$\bullet$\enspace}"+inline(block[2:]))
            elif (m:=re.match(r"([0-9]+)\.\s+",block)):
                items.append(r"\noindent\hangindent=1.5em\hbox to1.5em{\hfil "+m[1]+r".\enspace}"+inline(block[m.end():]))
            else:items.append(inline(block))
    return "\n\n".join(items)


def manuscript():
    parts=[HEADER]
    for part,(chapter,items) in zip(("I","II","III","IV","V","VI"),CHAPTERS,strict=True):
        parts.append(r"\stage{"+part+". "+chapter+"}")
        for key,title in items:
            parts.append(r"\section{"+title+r"}\label{sec:"+key+"}")
            parts.append(body(key))
    parts.append(END)
    tex="\n\n".join(parts)
    return "\n".join(line.rstrip() for line in tex.splitlines()).rstrip()+"\n"


def pdf(src,out):
    out.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,SOURCE_DATE_EPOCH="1798675200",FORCE_SOURCE_DATE="1")
    args=["pdflatex","-no-shell-escape","-halt-on-error","-interaction=nonstopmode",
          "-file-line-error","-output-directory="+str(out),str(src)]
    for _ in range(3):
        runner=subprocess.run(args,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if runner.returncode:
            print(runner.stdout.decode(errors="replace")[-1300:])
            runner.check_returncode()
    log=(out/"saari-four.log").read_text(errors="replace")
    for message in ("LaTeX Warning:","Overfull","Missing character","undefined references"):
        if message in log:print("Review",message,log.count(message))
    data=(out/"saari-four.pdf").read_bytes()
    print("PDF",len(data),hashlib.sha256(data).hexdigest())
    return data


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build',type=Path,help="Directory for LaTeX intermediates")
    p.add_argument('--check',action='store_true',help="Compare with the published files")
    a=p.parse_args()
    tex=PAPER/'saari-four.tex'
    code=manuscript().encode()
    if a.check:assert code==tex.read_bytes()
    else:tex.write_bytes(code)
    print("TeX",len(code),hashlib.sha256(code).hexdigest(),flush=True)
    if a.build:
        data=pdf(tex,a.build.resolve())
        dest=PAPER/'saari-four.pdf'
        if a.check:assert dest.read_bytes()==data
        else:dest.write_bytes(data)
        bundle=PAPER/"saari-four-source.zip"
        # One standalone TeX file and the calculations used in this paper.
        inputs=[tex,ROOT/"verify.py",*sorted(GEO.rglob('*.py')),*sorted(GEO.rglob('*.cpp'))]
        entries={"saari-four.tex":tex.read_bytes()}
        for path in inputs[1:]:
            entries["anc/"+str(path.relative_to(ROOT))]=path.read_bytes()
        if not a.check:
            with zipfile.ZipFile(bundle,"w") as out:
                for name,v in entries.items():
                    z=zipfile.ZipInfo(name,date_time=(2026,12,31,0,0,0))
                    z.external_attr=0o100644<<16
                    out.writestr(z,v,compress_type=zipfile.ZIP_DEFLATED)
        with zipfile.ZipFile(bundle) as f:
            assert f.testzip() is None
            assert set(f.namelist())==set(entries)
            for name,v in entries.items():assert f.read(name)==v
        print("Verified archive members",len(entries))
