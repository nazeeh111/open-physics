#!/usr/bin/env python3
"""Regenerate and compare the manuscript's rounded numerical tables."""
import argparse
import csv
from decimal import Decimal as D
from fractions import Fraction as Q
from pathlib import Path

from amplification import audit
from verify import require

ROOT = Path(__file__).resolve().parents[1]
START = "% BEGIN VERIFIED TABLES"
END = "% END VERIFIED TABLES"


def number(z, places=5):
    text = format(D(z), f".{places}g")
    return text.rstrip("0").rstrip(".") if "." in text and "e" not in text else text


def integer(n):
    return format(int(n), ",").replace(",", r"\,")


def generate(records):
    first = []
    second = []
    for i, t in enumerate(records):
        name, d, k, a = t["case"].split("-")
        label = {"moment": "Moment", "entropy": "Entropy", "gauss": f"Gaussian {a}",
                 "cos": f"Cosine {a}", "lorentz": f"Resolvent {a}",
                 "pair": "$P$", "triple": "$Q$", "amplify": "Cubic", "notch": "Notch",
                 "cheb": f"$T_{{{d}}}^2$", "power": "$x^{32}$", "ripple": "$T_8^4$"}[name]
        if i in (4, 8, 14, 18):
            first.append(r"\addlinespace[3pt]")
        row = [label, d, k, number(t["opt_K2_hi"]),
               number(D(t["pool_K2_hi"])*D(t["norm_R_hi"]))]
        row += [number(t[x]) for x in ("appendix_A", "reflect_A", "cap_A", "wide_A",
                                       "implemented_amplitude")]
        first.append(" & ".join(row)+r" \\")
        if i not in {0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14, 15, 16, 19}:
            continue
        if i in (4, 9):
            second.append(r"\addlinespace[3pt]")
        label = {"moment": "M", "entropy": "E", "gauss": "G", "cos": "C",
                 "notch": "Notch", "amplify": "Cubic", "pair": "$P$", "cheb": "$T_{16}^2$"}[name]
        row = [label, d, k, t["direct_depth_bound"], number(t["direct_net_upper"], 6),
               number(t["wide_net_hi"], 6), number(t["cheb_serial_net_hi"], 6)]
        row += [integer(t[x]) for x in ("direct_shots", "wide_shots", "serial_shots")]
        second.append(" & ".join(row)+r" \\")
    return "\n".join([START, r"""\begin{table}[tb]
\caption{Squared normalized optimum and raw amplitudes. The pool column
uses the best verified sample. E uses Appendix E at its own depth,
F is \eqref{reflect}, and the next two columns optimize the signed basis
at different caps. The last column includes gate scaling. Values are
rounded to five significant digits.}\label{tab:amplitudes}
\centering\small\setlength{\tabcolsep}{3.1pt}
\begin{tabular}{@{}lrrrrrrrrr@{}}
\toprule
Input & $D$ & $k$ & $K_k^2$ & Pool & E & F & $\As_M$ & $\As_{2M}$ & Direct\\
\midrule""", *first, r"""\bottomrule
\end{tabular}
\end{table}

\begin{table}[tb]
\caption{Selected depth $d$, weighted proxies and sufficient run counts.
The weighted basis cost and basis run count each use their own optimizer
at $H=2M$. M, E, G and C denote moment, entropy, Gaussian and cosine.
The column Ch uses randomized serial Chebyshev orders, while the
serial run count uses the single polynomial. Weighted entries are
rounded from upper bounds.}\label{tab:resources}
\centering\small\setlength{\tabcolsep}{2.9pt}
\begin{tabular}{@{}lrrrrrrrrr@{}}
\toprule
 & & & & \multicolumn{3}{c}{Weighted} & \multicolumn{3}{c}{Runs from \eqref{shots}}\\
\cmidrule(lr){5-7}\cmidrule(l){8-10}
Input & $D$ & $k$ & $d$ & Direct & Basis & Ch & Direct & Basis & Serial\\
\midrule""", *second, r"""\bottomrule
\end{tabular}
\end{table}""", END])


def audit_summary(rows):
    require(len(rows) == len({r["case"] for r in rows}) == 22, "benchmark coverage")
    require(all(r["exact_winner"] == "1" for r in rows), "winner coverage")
    require(max(D(r["implemented_error"]) for r in rows) < D("3.4e-28"), "gate bound")
    wins = set()
    for r in rows:
        if D(r["direct_net_upper"]) < D(r["cheb_serial_net_lo"]):
            wins.add(r["case"])
        else:
            lower = (1+int(r["direct_depth_bound"]))*D(r["direct_A_lo"])**2
            require(lower > D(r["cheb_serial_net_hi"]), "ambiguous randomized serial comparison")
        a = D(r["norm_R_hi"])*D(r["pool_K2_hi"])
        if r["case"].startswith("entropy"):
            require(r["cap_endpoint_tight"] == r["wide_endpoint_tight"] == "1", "endpoint")
            require(a < D(r["wide_A"])-D("1e-8") and a < D(r["appendix_A"])-D("1e-8"),
                    "sampling comparison")
            require((1+int(r["cap"]))*D(r["direct_A_lo"])**2 > D(r["wide_net_hi"]),
                    "depth-weighted comparison")
        if r["case"].startswith("notch"):
            from notch import audit as check_notch
            results, (tv, values) = check_notch()
            lo, hi = results[1][2]
            require(D(r["wide_net_lo"]) <= D(lo.numerator)**2/D(lo.denominator)**2 and
                    D(hi.numerator)**2/D(hi.denominator)**2 <= D(r["wide_net_hi"]) and
                    D(r["direct_net_upper"]) < D("3.000000001") < D("3.01") and
                    min(values)**2 > Q(301, 100), "notch comparison")
        if r["case"].startswith("amplify"):
            a0, w, _ = audit()
            require(D(r["wide_net_lo"]) <= D(w[0].numerator)/D(w[0].denominator) and
                    D(w[1].numerator)/D(w[1].denominator) <= D(r["wide_net_hi"]) and
                    D(r["wide_A"])-D("1e-11") < D(a0.numerator)/D(a0.denominator) <= D(r["wide_A"]),
                    "unbounded comparison")
    require(wins == {"notch-4-2-0", "ripple-16-2-0"}, "unexpected serial rankings")


def designs():
    from decimal import localcontext, ROUND_CEILING
    with (ROOT/"entropy/costs.csv").open() as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 6, "missing larger filters")
    tab = [r"""\begin{table}[tb]
\caption{Large entropy filters at cutoff $1/r$. The column $\eta$ is
an upper bound on trace bias. Run counts use \eqref{shots} with the
stated upward rounding. The last two columns use the optimal signed
amplitude and the randomized serial Chebyshev expansion.}\label{tab:design}
\centering\small\setlength{\tabcolsep}{3.8pt}
\begin{tabular}{@{}rrrrrrrrr@{}}
\toprule
$r$ & $k$ & $C$ & $m$ & $l$ & $\eta$ & Direct & Signed & Serial \\
\midrule"""]
    with localcontext() as ctx:
        ctx.rounding = ROUND_CEILING
        for row in rows:
            line = [row[key] for key in ("cutoff", "threads", "offset", "order", "width")]
            val = D(row["trace_bias"])
            s, e = format(val, ".2E").split("E")
            line.append("$"+s+r"\,10^{"+str(int(e))+"}$")
            line += [integer(row[x]) for x in ("direct_runs","signed_runs","serial_cheb_runs")]
            tab.append(" & ".join(line)+r" \\")
    return "\n".join(tab+[r"""\bottomrule
\end{tabular}
\end{table}"""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    with (ROOT/"results/costs.csv").open() as f:
        records = list(csv.DictReader(f))
    audit_summary(records)
    tables = generate(records)
    if args.show:
        print(tables)
        print(designs())
    else:
        tex = (ROOT/"paper/direct.tex").read_text()
        require(tex.count(START) == tex.count(END) == 1 and tables in tex, "stale tables")
        require(tex.count(designs()) == 1, "stale entropy design table")
        print("Three manuscript tables and selected comparisons verified.")


if __name__ == "__main__":
    main()
