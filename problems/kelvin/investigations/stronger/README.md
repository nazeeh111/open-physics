# Paired wall estimates

[The ten-page proof](paired.pdf) and [its LaTeX source](paired.tex) give the finite-cluster inequality

$$
\sum_i P(E_i)+\frac{13}{950}\,P\!\left(\bigcup_i E_i\right)
\ \ge\ 1.0073\,(36\pi)^{1/3}\sum_i |E_i|
$$

for disjoint finite-perimeter sets in three dimensions with volumes at most one. Each internal wall is counted twice. This gives **full perimeter density greater than 4.87127** for unrestricted unit-volume partitions. It also requires at least **1,496 cells** for an isolated cluster to reach the full ratio 5.288339 including its actual exterior twice. Periodic domains with identified faces have a different boundary condition.

Two changes to the contact argument are essential.

* On a common wall the two vector errors have the form \(A+B\) and \(A-B\). Their mean square is \(|A|^2+|B|^2\). Capping the test quadratically near zero allows the transport tilt \(A\) to be charged by its square.
* Translating a binary cut changes the volumes of its two parts. Either the cut sweeps a substantial range of volume fractions or it stays balanced and the area of the cut must be large. Both cases improve the bound for the moving center.

The interval between this lower bound and the upper construction remains open. This is a research draft with finite arithmetic certificates. The analysis uses the weighted double-bubble theorem, the transport and approximation results cited in the note, and the radial certificate in the main project.

## Reproduce

From the project root with C++17 supporting signed 128-bit integers and Python 3.10 or later, keep assertions enabled.

```sh
mkdir -p .scratch/stronger
c++ -O2 -std=c++17 investigations/stronger/caps.cpp -o .scratch/stronger/caps
.scratch/stronger/caps
python3 -B investigations/stronger/endpoint.py
```

The [recorded output](verification.txt) covers the cap geometry, angular polynomials, support bounds and all 440 perimeter-excess bins. The small endpoint check uses the rational radial integral already recorded by the project. To recalculate that integral from the four profiles, run

```sh
python3 -B investigations/stronger/endpoint.py --radial
```

The full replay computed the same rational integral. The Python checker uses the standard library and imports the existing project files [envelope.py](../../proofs/envelope.py) and [lower.py](../../proofs/lower.py). Its radial data are in [shell.json](../../proofs/shell.json).

For the manuscript, run pdfLaTeX twice on [paired.tex](paired.tex), with the working directory for build products set to a disposable directory.
