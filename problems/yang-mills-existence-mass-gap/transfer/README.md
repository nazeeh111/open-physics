# Yang–Mills spectra from Euclidean measurements

**The four-dimensional mass gap remains open.** This investigation found a sign change in a local response of the Wilson field and an obstruction to a proposed comparison of boundary conditions. Neither supplies a positive threshold in physical units. The [source assessment](sources/AUDIT.md) explains what the external constructions establish and what remains to be identified in the [Clay formulation](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6).

[Read the main calculation](output/pdf/crossed.pdf) · [Read the last attempt](output/pdf/exchange.pdf) · [All articles](ARTICLES.md) · [Reproduce the checks](REPLAY.md) · [Formal scope](formal/README.md)

## Equal distances, opposite responses

Increase the inverse coupling at one elementary square. Can the mean normalized real trace around another square decrease? The [analytic argument in §9](paper/crossed.tex) gives both signs for squares in the 12 and 34 planes. They have no common links. Their leading Gaussian covariance vanishes.

| Separation in lattice steps | Distance | Angular factor | Response |
| --- | ---: | ---: | --- |
| $(0,0,5k,0)$ | $5k$ | $-1$ | Negative |
| $(3k,0,4k,0)$ | $5k$ | $3407/625$ | Positive |

This is a weak-coupling statement for sufficiently large $k$, with $5k\le\beta^{1/1000}$ and periods at least $200\lfloor\beta^{3/14}\rfloor$. Here $\beta$ is the inverse coupling in the paper's normalization. The physical distances shrink to zero under logarithmic tuning. The [free-box calculation](checks/crossed.py) and [angular check](checks/tilt.py) test the coefficient. The error estimates for the interacting measure are paper proofs.

## What the three-time test establishes

For $C_{ij}(t)=\langle f_i,e^{-tH}f_j\rangle$, the [Lean theorem](formal/Acceptance.lean) relates the raw matrix test at fixed physical times $s,h>0$ and $0<r<1$ to the resolvent of the Hamiltonian. On all finite families from a dense set,

$$
rC(s)+C(s+2h)-(1+r)C(s+h)\succeq0
\quad\Longleftrightarrow\quad
\operatorname{spec}(H)\cap(0,-\log(r)/h)=\varnothing .
$$

This excludes continuous spectrum as well as eigenvalues in that interval. Zero energy drops out, even with several vacua. A simple vacuum and a nonstationary vector are separate inputs. **The unproved step is the left side for the interacting continuum theory.**

## Why the last attempt stops

Translate the upper time boundary by half a spatial period. The [half-period paper](output/pdf/exchange.pdf) reduces a sufficient condition to an upper bound on the thermal weight of states that change sign under this translation. A separate short-time trace bound limits dilution by static states.

We tried to compare the ordinary and shifted integrals by exchanging two lifts of each link. Even after erasing their labels, the plaquettes reveal which boundary was used. Under the weak-coupling hypotheses the mass that such exchanges can match is exponentially small relative to the ordinary integral. A flat example has equal total masses and perfectly distinguishable observations. Thus this failure tells us nothing about the actual size of the ratio.

## What would justify reopening

A useful new input would control the **unobserved interacting modes** at a fixed physical scale. Two precise targets are the [shifted integral](CHALLENGES.md#one-shifted-boundary) and the [decay rate on one retained lattice](CHALLENGES.md#the-fixed-lattice-test). The [single-lattice argument](output/pdf/words.pdf) explains how a first decay rate would survive refinement. The [two-observation theorem](output/pdf/records.pdf) estimates how much spectral information a finite record can lose under its stated assumptions. It leaves the size of the correlations between the records open.

For each compact simple group the same construction must carry the fields, vacuum and rate. Remove the mesh at fixed physical period before increasing that period. The rate may depend on the group. Another successful proof could bypass both targets.

## Evidence and attribution

[Preprints and self-contained sources](output/yang-mills-preprints.zip) · [Adversarial examples](CHALLENGES.md) · [Review reports](review/README.md) · [Credits](CREDITS.md)

The articles are research drafts developed with AI assistance. The reviews used separate model contexts. The calculations and Lean files cover the stated parts of the arguments. No human peer review, arXiv submission or Clay decision is claimed.
