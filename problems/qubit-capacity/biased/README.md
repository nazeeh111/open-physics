# Coherent information in every stabilizer basis under asymmetric Pauli noise

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Rational checks](exact.py) · [Matrix and code checks](numerical.py) · [Qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

Can a probability distribution on the vectors of an entangled Pauli eigenbasis give positive coherent information? For the two channels below, **every mixed input of this form gives strictly negative coherent information at every length**. Neither channel is antidegradable. The unrestricted quantum capacity signs remain open.

## Two fixed channels

The probabilities are in the order $I,X,Y,Z$. The bit-flip probability $q$ is the combined probability of $X$ and $Y$.

| Pauli probabilities | $q$ | Bound on $I_{\mathrm c}$ at $n$ uses |
| --- | ---: | ---: |
| $(20199,2,0,19799)/40000$ | $1/20000$ | $-(3q/40)^n S(\rho)$ |
| $(275137475,49,1,274862475)/550000000$ | $1/11000000$ | $-(q/40)^n S(\rho)$ |

Here $S(\rho)$ is the entropy of the input and $I_{\mathrm c}$ is the receiver entropy minus the environment entropy. Pure inputs always give zero. Both channels satisfy $\sqrt{\pi_I}>\sqrt{\pi_X}+\sqrt{\pi_Y}+\sqrt{\pi_Z}$, which rules out reproducing the receiver from the environment. The second law has all four probabilities positive.

**Theorem 1** covers whole ranges of probabilities, including different channels at different sites. A stabilizer basis is the common eigenbasis of a maximal independent family of commuting Pauli words. The basis can entangle the entire block. The probabilities on its vectors can be arbitrary. The theorem covers every normalized stabilizer projector and every normalized projector onto a subset of a stabilizer basis, including nonlinear codeword-stabilized codes.

For either fixed channel, the [companion strong converse](../graph/README.md) implies exponential decay of Bell fidelity at every fixed positive rate for isometries onto codeword-stabilized spaces, even with unrestricted decoding. General code subspaces can lie outside this class.

## How the proof works

1. Express coherent information using two experiments on classical Pauli labels. The first message is a basis index. In the second, a quantum state records the input probabilities in its amplitudes and a random word in its signs.
2. Replace each noisy pair of bits by an observation that reveals both bits, just the first, or neither. The observation reports its choice. The comparison permits an arbitrary quantum message correlated with the pair.
3. Pair each space of linear observations with its symplectic complement, the labels commuting with every test in that space. The two message informations then add to exactly $S(\rho)$. The extra chance of revealing nothing gives the strict deficit.

For $b=\pi_I-\pi_Z$, $b^2=Kq$ and $\pi_X-\pi_Y=\beta q$, **Theorem 8** gives the sharp small-$q$ boundary $K+\beta^2<4$ for this particular local comparison. Figure 1 shows the overlap with channels outside antidegradability. The boundary does not decide the capacity.

**Corollary 9** bounds coherent information for arbitrary inputs by the decrease of coherence in every stabilizer basis, with a further entropy penalty. Consequently a reliable isometric code of growing dimension $D$ must use at least $D^{2-o(1)}$ basis vectors in every stabilizer basis. This still permits codes that spread their vectors sufficiently widely.

**Proposition 10** identifies a limitation. Conditioning the same comparison on a retained quantum system would extend the replacement argument to arbitrary inputs. A four-dimensional register already rules out this stronger comparison outside antidegradability. The paper gives exact finite violations for both laws and realizes the conflicting tests on individual branches of a five-qubit experiment. **Proposition 11** shows that at both fixed laws, even allowing any of the three one-bit linear observations cannot restore the conditioned comparison when observing neither bit is at least as likely as observing both.

## One nonlinear code

On the five-cycle graph basis take the six words $00000$ and the cyclic shifts of $11010$, as in [Cross et al., equation (24)](https://arxiv.org/pdf/0708.1021#page=4). The normalized projector has coherent information about **$-0.00327826202$ bits** on the first channel and **$-0.00000990383$ bits** on the second. The numerical check compares the two experiments with direct evolution of a purification through the Pauli errors.

## Reproduce the checks

Run in this directory with assertions enabled. The exact checker uses only the Python standard library. The numerical checker also needs NumPy. The reference versions were Python 3.14 for the exact checks and Python 3.13 with NumPy 2.5.2 for the numerical checks.

~~~sh
python3 -I -B exact.py
python3.13 -B numerical.py
~~~

The exact checker verifies both rational ranges, the root comparisons, the two finite violations, polynomial identities and the spectrum used in the conditional example. Look for `All exact checks passed.`

The numerical checker tests 256 noncommuting curvature cases, 512 quantum-message comparisons, 24 Clifford experiments through four qubits and all 720 corresponding complementary choices of observation. It also checks the five-cycle example, 24 quantum conditioning cases, eight five-qubit branches and 18 unrestricted encoder examples. Look for `All numerical checks passed.` The finite tests supplement the proofs. This research draft has not undergone external peer review.

## Rebuild the PDF

The source includes the figure and bibliography. Use pdfLaTeX with the AMS classes, Latin Modern, microtype, geometry, booktabs, TikZ, hyperref and bookmark. For a reproducible build with TeX Live 2026, use a fresh directory.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
cmp main.pdf build/main.pdf
~~~

Matching PDF bytes also requires matching package and font versions.
