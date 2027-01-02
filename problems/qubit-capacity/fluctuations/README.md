# Entanglement depth of noisy W states at zero quantum capacity

[Read the 15-page draft](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Matrix and quadrature tests](numerical.py) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

One excitation is spread coherently across $m$ qubits. Each qubit goes through an independent depolarizing channel. At **25% total Pauli error** this channel has zero quantum capacity, yet the output still requires entangled groups of size proportional to $m$. That conclusion survives a fixed amount of trace-distance error.

## The sharp threshold for a W state

The channel shrinks each Bloch vector by $a$, with $0\le a\le1$. Equivalently it applies a uniformly random nonidentity Pauli with total probability $q=3(1-a)/4$. The input is

$$
|W_m\rangle=\frac1{\sqrt m}\sum_{j=1}^m |0\cdots 1_j\cdots 0\rangle.
$$

A state has entanglement depth at most $h$ if it is a mixture of products on disjoint groups of at most $h$ qubits. Each term can use a different partition.

| Bloch multiplier | Result for the noisy W state |
|---|---|
| $a>1/\sqrt3$ | For some constants $\eta,\gamma>0$, a test using only one-qubit measurements has a mean score gap of at least $\gamma$ against every state of depth at most $\lfloor\eta m\rfloor$, at all sufficiently large sizes. |
| $0\le a\le1/\sqrt3$ | An explicit fully separable mixture has trace distance at most $a/\sqrt{m(1-a^2)}$ from the output. |

**Theorem 1** gives this transition at fixed positive measurement resolution. For fixed $a<1/\sqrt3$ the error can even be made exponentially small in $m$. The approximation bound can still allow entanglement at finite size. In the smaller range $a\le\sqrt2-1$, the proof also gives exact full separability for every $m$.

The channel has zero capacity for $a\le2/3$ because its output can be reproduced at two receivers simultaneously. In particular $1/\sqrt3<a\le2/3$ is a whole interval with zero capacity and surviving linear depth. The depth bound also holds at $a=10127/15000$, corresponding to $q=4873/20000$. The capacity there is open.

## What the measurements reveal

Measure each qubit along a common transverse direction and divide the sum of the spin signs by $\sqrt m$. Use a separate setting to measure the longitudinal polarization. The proof studies the distributions of these quantities.

Suppose mixtures of products on sublinear groups could reproduce the limiting laws. **Theorem 4** forces a Gaussian contribution to the transverse fluctuations. The tails limit its largest variance, and the spin commutator then limits its smallest variance. Removing this necessary amount of Gaussian noise from the W law would give a negative density at the origin for $a>1/\sqrt3$. [Figure 1](main.pdf) shows the sign change.

**Theorem 2** goes further with three excitations in two registers. At $a=1/\sqrt3$ the corresponding density has zeros in three different projections. Each zero forces a direction of vanishing variance, and the spin commutator makes the three directions incompatible.

Sections 6.3 and 6.4 quantify that obstruction. Linear depth survives throughout $a\ge\sqrt{(1-10^{-9})/3}$, a small but strict extension below the W threshold. At the lower endpoint, a Gaussian mixture would give a radial statistic below $1.52\times10^{-9}$ while the three-excitation law gives more than $1.66\times10^{-9}$. The optimal threshold for this input remains open.

## Why repeating the test matters

A single noisy W state always has squared fidelity at least $e^{-1}$ with some fully separable state. A product of many W states can have far smaller fidelity with every mixture on small groups. After each local test, the remaining qubits of a comparison state still have depth at most $h$. This lets the gaps accumulate even if a comparison group spans several tests.

**Theorem 3** gives squared fidelity at most $\exp[-c\lfloor n/(Ch)\rfloor]$ against every mixture of depth at most $h$, for suitable pure inputs on $n$ qubits. The order $n/h$ of the log loss is sharp for products of the inputs used here when $n/h$ is large. The optimal order over unrestricted inputs is unknown.

A single family using many sizes drives fidelity to zero for every sublinear group bound and exponentially low for each fixed bound. The same family gives exponential decay against mixtures of circuits with fixed depth and gate arity, even if outputs are discarded. These output properties are [necessary for positive capacity](../occupancy/README.md). Their presence at zero capacity shows that they are insufficient.

## Reproduce the checks

Start in this directory with Python 3.11 or later and assertions enabled. The second command requires NumPy.

~~~sh
python3 -I -B exact.py
python3.13 -B numerical.py
~~~

- The rational calculation checks the finite W characteristic function through 12 qubits, 4,052 sign moments, the diagonal approximation bound and the three complex directions. A nine-point quadratic form that would have to be nonnegative lies in $(-0.326,-0.325)$ at $2/3$ and $(-0.445,-0.444)$ at $10127/15000$.
- The numerical calculation applies each physical Pauli channel to finite density matrices, averages the proposed product states, verifies the refined diagonal correction and checks the two-register superposition independently. It compares the register counting formula up to size 10,000 with four-dimensional Gaussian quadrature.
- The radial comparison uses exact rational fifth powers. Separate numerical checks exercise the covariance bound on 500 matrices and reproduce both sides of the comparison by Gaussian quadrature.

The nine-point calculation checks a limiting contradiction. It does not determine the finite measurement settings, constants or onset size. The asymptotic statements rely on the proofs. This draft has not been externally peer reviewed.

## Related work

[Sørensen and Mølmer](https://arxiv.org/abs/quant-ph/0011035) related depth to spin squeezing. [McConnell and collaborators](https://arxiv.org/abs/1508.03056) studied a heralded collective excitation and measured the depth of an atomic ensemble. [Chen and Jiang](https://doi.org/10.1103/PhysRevA.101.012308) treated noise tolerance of Dicke states, including depolarized W states. [Sun, Shao and Jin](https://doi.org/10.1007/s11128-026-05353-4) computed exact distances to the mixed depth hierarchy for the pure W state.

## Rebuild

Use pdfLaTeX with AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. The source contains the figure and bibliography.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
~~~

The reference build used TeX Live 2026.
