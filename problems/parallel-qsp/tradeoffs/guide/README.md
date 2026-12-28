# Why grouping the roots matters in parallel quantum signal processing

This seven-page guide starts with an allocation that loses nearly the entire signal, shows why every allocation can be expensive and ends with a checked measurement plan. It is an exposition of the linked studies. It makes no separate claim of priority.

## Reading the figures

- The first page shows the same 48 roots in two orders. Each curve is divided by its own maximum.
- The second page holds a different target fixed and changes the cap on each slot. The table gives the exact optimum rounded to the displayed precision.
- The third page plots the guaranteed lower exponent at seven widths. It is the optimal exponent for the class with at most three distinct root locations. Its sharpness for general polynomials remains open.
- The Gaussian figure on page 5 shows midpoints of enclosures. The labels give the rigorous bounds rounded outwards.
- The two estimates on page 6 use different statistical guarantees on the same programs. The horizontal scale is logarithmic. It starts at ten thousand.

## Build the guide

Run `pdflatex -no-shell-escape -halt-on-error guide.tex` three times from the directory containing the source. Figures are drawn in TeX. No external conversion, network access or Python interpreter is needed to typeset the guide.

## Check the data

In a source archive change to `anc/`. In a project checkout stay in this directory. With Python 3.12 and the standard library run

```sh
python3 -BSO software/charts.py
```

The command replays the arithmetic of the first three figures and compares the last two with the included data. It regenerates every vector plot in memory and checks it byte for byte. The displayed curves are sampled illustrations. The bounds on their maxima use calculus or separate continuous-domain certificates.

The data for page 1 come from the three-location solver in the [rates paper](https://github.com/nazeeh111/open-physics/tree/main/problems/parallel-qsp/tradeoffs/rates). Pages 5 and 6 use the [width study](https://github.com/nazeeh111/open-physics/blob/2139fb62197f954da4bed9826720cccbdc8298a4/problems/parallel-qsp/tradeoffs/counts/width/study.csv) and [shot budgets](https://github.com/nazeeh111/open-physics/blob/2139fb62197f954da4bed9826720cccbdc8298a4/problems/parallel-qsp/tradeoffs/planning/budgets.csv). Replaying the guide checks that these results have been reported faithfully. The [mathematical study](https://github.com/nazeeh111/open-physics/tree/2139fb62197f954da4bed9826720cccbdc8298a4/problems/parallel-qsp/tradeoffs) includes the software used on page 7 and the instructions to verify the original certificates.
