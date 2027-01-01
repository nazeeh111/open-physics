# How close can coherent information come to zero?

Open Physics · Research draft · 1 January 2027

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact scalar checks](exact.py) · [Matrix checks](numerical.py) · [Main qubit problem](../README.md)

A pure input gives exactly zero coherent information at every noise level. A mixed input can get close to zero simply by approaching a pure state. The paper divides the deficit below zero by the probability outside the input’s most probable eigenvector. It determines **the exact exponential rate of the smallest ratio at every noise level where the quantum capacity is zero**.

Let $q$ be the total probability of a nonidentity Pauli error, shared equally among $X,Y,Z$. Put $t=1-4q/3$ and use natural logarithms. If $0<q\le3/4$ and $Q(\mathcal D_q)=0$, Theorem 1 gives

$$
\inf_{\eta\ \mathrm{mixed}}
\frac{-I_c(\eta,\mathcal D_q^{\otimes n})}{1-\lambda_{\max}(\eta)}
=\exp\left(-n\gamma(q)+O_q(\sqrt{n\log n})\right),
\qquad \gamma(q)=-\tfrac12\log(1-t^2).
$$

The infimum ranges over all mixed states of $n$ inputs, including entangled states. The term in $O_q$ can depend on $q$ and grows more slowly than $n$. At the cloning point $q=1/4$, the rate is $\tfrac12\log(9/5)$. An equal mixture of the two strings of all zeros and all ones achieves the exponent. The optimal factor multiplying the exponential remains open for $q<3/4$.

**The unassisted capacity at $q=4873/20000$ remains open.** Theorem 1 specifies the deficit at that point only if its capacity vanishes.

## Why a fair coin appears

Each fixed computational-basis input flips with probability $p=2q/3$. Among equally weighted basis strings the flip count concentrates near half the block length. Under the channel the total probability of these strings can be tiny. The exponent $\gamma(q)$ is the binary relative entropy of a fair coin against this flip probability.

The main difficulty is proving a lower bound for general quantum inputs. Theorem 3 controls the small eigenvalues of a joint output even when a reference system is untouched by the noise. It requires **no assumption on the capacity**. One consequence is an environment compression law. Encode half of a Bell pair in $n$ inputs and let the environment keep a fixed fraction of its occupied dimensions. Even after optimizing the encoding and the retained subspace, the smallest discarded probability has exponential rate $\gamma(q)$.

## What this says about positive witnesses

A witness is an input giving strictly positive coherent information on a finite block. Suppose the true transition $q_*$ lies strictly below $1/4$. At $q_*-\epsilon$, write $L=\log(1/\epsilon)$. Theorem 2 proves that a witness requires at least

$$
\frac{L}{\gamma(q_*)}-O_{q_*}(\sqrt{L\log L})
$$

uses. The coefficient of $L$ triples if the inputs stay a fixed distance from purity. For example, **if** the transition were exactly $4873/20000$, the two coefficients would be $3.28705341196\ldots$ and $9.86116023588\ldots$. These are asymptotic lower bounds. They do not certify any particular finite length or identify the transition.

## Proof dependencies

The spectral and compression proofs in Sections 2–5 are self-contained. Lemma 5 gives the qubit case of the zero-shift determinant inequality of [Song, Wang, Tomamichel and Fang, Theorem 4](https://arxiv.org/pdf/2609.37240v2). The extension to other strictly positive Pauli laws in Section 9 uses their Proposition 15.

Below the cloning point, the passage to coherent information uses [Iyer and collaborators, Theorem 4.12](https://arxiv.org/pdf/2612.21041v1) and [Yan and Gan, Theorem 2.1 and Proposition 6.2](https://hexagonmath.org/pdf/2612.06437v1). At and above the cloning point it uses Yan and Gan’s Theorem 7.1 at the cloning point, followed by additional noise. Their Theorem 6.4 supplies the cubic estimate for the stronger witness bound. These are preprint dependencies. The paper gives the separate argument for complete replacement at $q=3/4$.

## Reproduce the checks

From this directory, run

```sh
python3 -I -B exact.py
python3.13 -B numerical.py
```

The first script uses the standard library on Python 3.10 or newer. It reads the plotted data from the source and checks both figures and the table using rational bounds, integer square roots and explicit series tails. The convergence plot reaches 1,024 uses. The second script was tested with Python 3.13 and NumPy 2.5.2. It checks 32 depolarizing examples and four anisotropic Pauli examples on up to four qubits, including nonorthogonal input coordinates, nearly pure spectra, complex Pauli phases, the entropy correction and the convex channel mixture. These are finite checks of formulas. The uniform bounds are proved in the paper.

## Rebuild the paper

Use pdfLaTeX with the AMS classes, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. Both figures are drawn in the source. The bundled PDF was built with TeX Live 2026.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error \
    -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
```

The result is `build/main.pdf`. Check the last log for warnings and unresolved links.
