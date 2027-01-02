# How one codeword limits quantum transmission under qubit depolarization

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Symmetric blocks](symmetric.py) · [Graph states](graphs.py) · [Pure pairs](pairs.py) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

One vector in a two-dimensional code can prevent reliable transmission even if the other vector and the decoder are completely unrestricted. At **24.365% total Pauli error**, a code containing a fully symmetric vector has Bell fidelity below **0.915332**. The bound holds at every length from two onward.

Bell fidelity measures how well the code preserves one half of a maximally entangled qubit pair. The channel acts independently on the physical qubits. Its Bloch multiplier is $t=10127/15000$, corresponding to total nonidentity Pauli probability $q=4873/20000$.

## Which single vectors suffice?

The groups below cover the sites. Local qubit rotations and permutations may be chosen freely.

| One vector in the code | Upper bound on Bell fidelity |
|---|---:|
| Symmetric within each of any number of disjoint groups of two or more sites. Entanglement between the groups is arbitrary. | $(1+\sqrt{0.69})/2$ |
| A tensor product of arbitrary pure pairs and pure stabilizer states, with at most eight sites per stabilizer factor. | Below $0.847823$ |
| A product of a vector from the first row and any number of the permitted stabilizer factors. | $(1+\sqrt{0.69})/2$ |

The first row requires support in the symmetric subspaces. The [earlier symmetric-code bound](../paper/symmetric.tex) applies when the whole code lies there. The present result permits the orthogonal word to leave every symmetric subspace.

## A sharp transition bound

For orthogonal unit vectors $v,w$, let $B$ be the noisy output of $v$ and $C$ the image of $|w\rangle\langle v|$ under the same channel. In an eigenbasis of $B$ with eigenvalues $\lambda_i$, the quadratic transition ratio is

$$
R(v,w)=\sum_{i,j}\frac{|C_{ij}|^2}{\lambda_i+\lambda_j}.
$$

Theorem 3 optimizes this ratio at the specified noise when only $v$ is restricted to the second row. The maximum is **$0.4839224639202\ldots$**. It is attained by the two states $(|0^8\rangle\pm|1^8\rangle)/\sqrt2$. A ratio above $1/2$ would imply positive capacity by [Goel's criterion](https://hexagonmath.org/pdf/2612.01781v1).

The eight-site limit applies separately to each stabilizer factor. The total number of factors is unrestricted. Allowing a single stabilizer factor of arbitrary size changes the question. The same two phases on longer blocks have a ratio tending to $1/2$.

## Checking a receiver subspace

A receiver projection can carry a logical qubit that survives the known loss of any one output site. The [receiver criterion](../occupancy/README.md) asks how often **one input** reaches such a subspace. If $p$ is its hit probability in $n$ uses, then Theorem 2 gives

$$
n(1-p)\ge \frac{343}{1500}
\quad\text{for the first row},\qquad
n(1-p)\ge \frac29
\quad\text{for all three rows}.
$$

These probability bounds extend to mixtures and allow different protected dimensions in different sectors. For sequences of growing length, the lower bounds on $\liminf n(1-p)$ improve to $0.3102$ for the first row and $0.3014$ for all three. These use the [shorter counting interval](../occupancy/main.pdf#page=13). The paper also treats several lost sites and small errors in the one-site conditions. All three preparation families therefore miss the sufficient threshold $n(1-p)<0.2214489$.

**The unassisted capacity at this noise remains open.** The bounds restrict one tested input. The projection and decoder may be arbitrary, and a different input could still succeed.

## Verify the proof calculations

From this directory, use Python 3.11 or later with assertions enabled. No external packages, network access or data downloads are needed.

~~~sh
python3 -I -B symmetric.py
python3 -I -B graphs.py
python3 -I -B pairs.py
~~~

- [Symmetric blocks](symmetric.py) reconstructs both two-receiver channels with rational entries. It compares both marginals on all input matrix units, sums the physical Pauli errors independently and checks 13 matrix sectors. Removing coherence or reversing its sign preserves the marginals and fails the comparison.
- [Graph states](graphs.py) enumerates all required representatives through eight sites, including 182 at size eight. The graph enumeration is the longest calculation. Integer bounds verify both scalar weights and every joint-state certificate. Exact fractions compare possible maximizing shifts with the eight-site value. A single site at $t=4/5$ is a negative control.
- [Pure pairs](pairs.py) encloses the entire Schmidt parameter interval by 512 rational intervals for each weight. It reads the weight formulas in the adjacent graph script. Separate floating-point tests compare all transition matrix entries with a sum over the 16 physical Pauli errors at 33 angles.

The all-length conclusions follow from the tensor-product arguments in the paper. The scripts certify the finite inequalities used there. This draft has not been externally peer reviewed.

## Rebuild the paper

Use pdfLaTeX with AMS-LaTeX, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. Both figures and the bibliography are in the source.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build main.tex || exit 1
done
~~~

The output is `build/main.pdf`. The reference build used TeX Live 2026.
