# Error spans and omitted Pauli tests for a qutrit in seven qubits

[Paper](extension.pdf) · [LaTeX](extension.tex) · [Source archive with certificates](arxiv/extension.tar.gz) · [Exact checker](checks/run.py) · [Independent expansion](crosscheck/compare.py) · [Lean coverage](../lean/README.md) · [Open problem](../README.md)

**Partial results.** Seven qubits can protect two dimensions against a single error. Whether they can protect three remains open. This paper studies two ways to place extra states beside a putative three-dimensional code.

## Distinguishing another state after an error

For a code $\mathcal C$ with projector $P$, take the span of $Ev$ over all $v\in\mathcal C$ and all Paulis of weight zero, one or two. Any extra state that can still be distinguished from the code after an arbitrary single-qubit error must be orthogonal to this span. Products of two single-error operators give precisely the required tests up to phase.

The span has dimension **at least 124** out of 128. For a pure code it fills the whole space. The same conclusion holds when the sum $a$ of the 210 squared Pauli means of $P/3$ is at most $17/2500$. The estimate uses the [single-error Gram theorem](../paper/gram.tex) to account for all possible encoders, including the question of degeneracy. The argument first gives dimension 123 from the six-plane test, then improves it by retaining the projection onto the single-error images.

For a $k$-dimensional test space $U$ orthogonal to the code, with projector $P_U$, define

$$
 q(U)=\frac{1}{k}\sum_{1\le\mathrm{wt}(E)\le2}\mathrm{tr}(P_U E P E).
$$

| Space | Result |
| --- | --- |
| Every six-plane | $q(U)>1/12$ |
| Every line | $q(U)+a>0.0068$ and $q(U)+10a>0.0678$ |
| Every line in the pure case | $q(U)>0.4396$ |

A six-dimensional orthogonal complement of the error span would give a six-plane with zero transition energy. Corollary 1.2 also bounds the eigenvalues of the sum of the error projectors.

Let $Q$ project onto the 66-dimensional span of the code and its single-error images. On every five-plane $U$ perpendicular to this span we prove

$$
 \frac15\left(\sum_{\mathrm{wt}(E)=2}\mathrm{tr}(P_U E P E)
             +\sum_{\mathrm{wt}(E)=1}\mathrm{tr}(P_U E Q E)\right)>\frac{1}{20000}.
$$

The two summands vanish on any missing five-plane. The sum of the 211 error projectors has at least 124 eigenvalues greater than $10^{-11}$. At least 123 exceed $1/(13+12a)$ by the separate six-plane argument.

## Restricting a four-dimensional code with one test omitted

[Earlier examples](../checks/one_short.py) show that deleting any one of the 210 tests allows dimension four. Take any such four-dimensional solution. For a missing single-site test, the omitted compression on **every** three-plane has operator-norm distance greater than $651/1000$ from the scalars. For a missing two-site test this distance equals one. An elementary calculation in Section 3.1 already proves the distance is at least $1/\sqrt 8$ in the first case.

An exact qutrit code would miss more than 8.03% of the four-dimensional space for a missing single-site test, or at least one third for a missing pair. Here the probability is measured on the maximally mixed input of the qutrit. An unrestricted qutrit code need not arise from a solution of a reduced problem.

## Reproduction

From this directory run

~~~sh
python3 -I -B checks/run.py
python3 -I -B checks/negative.py
python3 -I -B crosscheck/compare.py
python3 -I -B crosscheck/support_rows.py
python3 -I -B crosscheck/direct.py < checks/support.json
python3 -I -B checks/bundle.py --replay
~~~

The first five commands use Python 3.11 or newer and its standard library. The two row comparisons use the Pauli arithmetic of the [main paper](../checks/three.py). A third implementation from independent review reads only `support.json`, reconstructs the integer bound and tests the effect of two deliberate convention changes. The last command also requires pdfLaTeX. It checks every member of the source archive and rebuilds the paper before testing the extracted proof data. Add `--match` to compare the PDF bytes under the same TeX environment.

Inside the standalone archive the proof scripts and data live in `anc/`. Run `python3 -I -B anc/run.py` from its root. The archive contains all code needed for the certificate checks. The [data guide](checks/README.md) explains how to reconstruct the covering multipliers as a further check.

The finite tests compare exact integer identities. The derivations and positivity arguments are in the manuscript. The [formal proofs](../lean/README.md) include the analytic spectral estimate and consequences of the transition inequalities. The finite certificates and the complete statements of the paper have separate coverage.
