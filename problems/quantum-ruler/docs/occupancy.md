# When the local moment itself fluctuates

A spin-only sum rule fixes one component of the integrated response at $1/4$ per spin half. In a one-orbital electronic system the same integral can be smaller. An empty or doubly occupied site has spin zero. This can complicate the interpretation of a spectrum rescaled to a fixed moment.

Here an unknown population cancels from a **ratio**. This permits a spatial test in a material with fluctuating charge. The result still requires coverage of the total magnetic signal. The two uncertainties have different experimental consequences.

## A site-factor theorem

Use a local site space carrying one spin doublet and any number of spin-zero sectors. Take the even spin operators on the physical sites. In the one-orbital description these are the usual spin-half generators on singly occupied sites and zero on empty and doubly occupied sites. Write $P_i$ for the doublet projector and $a=N^{-1}\sum_i \langle P_i\rangle>0$ for the mean fraction of active sites. Then $(S_i^u)^2=P_i/4$ in every unit direction $u$, even in an anisotropic state.

We test a tensor-product factorization over orbital **sites**. For electrons fix a site Fock-space convention. The argument applies to factor states for which expectations of products of even operators on different factors factorize, including parity-respecting product states. There is no claim about labeling indistinguishable particles, distilling a state on a postselected set of singly occupied sites, or entanglement of spin after charge degrees of freedom have been discarded.

Let $D_p$ be the cosine-plus-sine Fisher density averaged over $p$ orthogonal axes as in [the spin proof](directions.md). If a pure product decomposition into site factors of size at most $k$ exists, then

$$D_p/a \le B_p^{\rm occ}(k),$$

where the three ceilings are

$$
 B_1^{\rm occ}=k,\quad
 B_2^{\rm occ}=\frac{k+2}{2}-\frac{[k\text{ odd}]}{2k},\quad
 B_3^{\rm occ}=\frac{k+4}{3}-\frac{2[k\text{ odd}]}{3k}.
$$

In particular $B_3^{\rm occ}(1)=1$. The pure spin-half single-site value $2/3$ would be unsafe in this proof. The bound is uniform over phases and over any common nonnegative normalized momentum kernel. The directional mixtures and the transverse averaging argument carry over.

**Proof.** Apply convexity of the Fisher information to any proposed product ensemble. In each pure component, the variance of a sum is additive over the factors. Bound each factor's variance by its second moment. Every spin operator preserves every doublet-occupation sector. Thus the second moment is a sum over active sets $A$ of nonnegative weights times second moments on $|A|$ spin halves. Coherence between different occupations need never be set to zero in the state. In particular the proof does not replace the Fisher information of a coherent state by a smaller one after measuring occupation.

For a given set the sum of the second moments with the Fisher factor four and direction averaging is bounded by $|A| B_p^{\rm occ}(|A|)$, using the arbitrary-phase [matrix bounds](directions.md). The empty sector contributes zero. All three ceilings are nondecreasing and $|A|\le k$. Summing the active-set weights, the factors and the ensemble gives $Na B_p^{\rm occ}(k)$. The expectation of the active count is linear, even when the entire occupation pattern is correlated. Divide by $Na$.

A single site in the mathematical superposition $\sqrt{1-a}|0\rangle+\sqrt a|\uparrow\rangle$ has $D_3/a=1-a/3$, illustrating why a second-moment proof cannot simply import the pure-qubit singleton. Local fermion-parity constraints can exclude this example. The ceiling of one is valid either way. For a fixed one-qubit-per-site model the [spin-only test](directions.md) retains its stronger singleton result.

## What does a normalized experiment measure?

The complete momentum and energy integral of the symmetrized spin response in any one component is $W=a/4$ per site. This follows by Fourier orthogonality and completeness of energy eigenstates. The total must include elastic signal. The thermal Fisher numerator is $4I$, where $I$ denotes the filtered intensity at the target momentum with the appropriate quadratures and component average. Thus

$$\frac{D_p}{a}=\frac{I}{W}.$$

This identity requires the spin operator of the stated site model. It does not hold for an arbitrary X-ray scattering cross section. A scalar correction that matches the unweighted integral at a momentum need not match the thermally weighted one at the same momentum.

Suppose a reduction fixes the seen total to a quarter and supplies a lower threshold $v$ on its ratio $r$ in that convention. Require $r>v$ for a strict input or $r\ge v$ otherwise. Let $W_s$ be its pre-normalization total. The transfer to true intensity must hold at the actual ratio $r$. In common units assume

$$ I/W_s\ge \eta\,\max(0,r-d),\qquad W/W_s\le 1+t .$$

Here $d$ is an absolute loss in the original reported ratio, $\eta\in[0,1]$ a retained fraction of the numerator, and $t\ge0$ the unseen-to-seen ratio allowed in the total. Together the inequalities must cover counting error, calibration, projection, backgrounds, temperature, resolution and the energy kernel. The lower bound is $\eta\max(0,v-d)/(1+t)$. Preserve a strict inequality only if one was justified initially, $\eta>0$ and $v\ge d$. A weak lower bound only at $v$ cannot justify strictness. For example $I=6W_s$ is allowed by $I/W_s\ge 6$ alone and does not exclude fourteen sites in the trace test. Without upper control of the missing total the ratio test can lose all power. If measured total and numerator are affected differently by an uncertain gain, include their relative error.

For a cautionary example take singlet dimers at zero temperature with antiferromagnetic phases on their ends. Their true normalized peak is two. Keeping the peak intact while omitting one fifth of the total can give the rescaled value 2.5. Under the trace test that would incorrectly force four-site factors. With $t=1/4$ the certified ratio is two, compatible with the known dimers.

## Application to Sr₂CuO₃

[TenHuisen et al.](https://arxiv.org/html/2609.08134v1) report measurements of a chain cuprate by resonant inelastic X-ray scattering (RIXS). Sections IV–V, Figs. 3–4 and Supplement S6 are the inputs. The study reports normalized Fisher values **above 6 at 35 K** and **above 4 at 220 K** near half a reciprocal lattice unit along the chain. Those are strict inequalities in the authors' interpretation, not simultaneous error bounds. We have not rounded the graphs into purported measurement intervals. The [article](https://doi.org/10.1103/q6gw-zk1k) reports at least seven and five spins under its analysis.

The reduction uses orbital normalization, phonon and elastic subtraction, an extended Hubbard model to project the RIXS channels and a zone sum for the scale. The measured photon errors do not cover all of those choices. To treat the single component as an average over three requires spin-rotation equivalence of that response in the same spatial kernel. The one-axis interpretation is also given. The two-axis case describes a different matched projection. No instantaneous singlet condition on a pure decomposition is required.

| Temperature | Assumed numerator retention | Extra total / seen total | Ratio strictly above | One axis | Two axes | Trace mean |
|---|---:|---:|---:|---:|---:|---:|
| 35 K | 100% | 0% | 6 | 7 | 11 | 15 |
| 35 K | 90% | 10% | 54/11 | 5 | 8 | 11 |
| 35 K | 80% | 20% | 4 | 5 | 7 | 9 |
| 220 K | 100% | 0% | 4 | 5 | 7 | 9 |
| 220 K | 90% | 10% | 36/11 | 4 | 5 | 6 |
| 220 K | 80% | 20% | 8/3 | 3 | 4 | 5 |

The last three columns are minimum site counts in one required global factor. In the first and fourth rows the trace ceiling for fourteen and eight sites is exactly 6 and 4 respectively. Replacing the strict observations by inclusive bounds drops both site counts by one. The statements do not establish a temperature-induced loss. That would require an upper bound on the same property at one of the settings.

A confirmed single-chain response or exact transverse averaging would place at least the indicated number of sites of one factor **on one chain**. Using a [nominal Cu spacing of 3.9 Å](https://sauls.lsu.edu/publications/jas106/NATO-ASI_High-Tc-Superconductivity.pdf#page=110), fourteen and eight steps are 5.46 and 3.12 nm. The scan alone does not demonstrate this transverse averaging. Without it the alternatives include a factor crossing chains. For one isolated chain the extreme positions are separated by at least $k-1$ steps for $k$ distinct sites, even if there are holes.

Earlier work on [spin dynamics in the Hubbard chain](https://arxiv.org/abs/2203.06332) discusses the local moment and normalization. See also [fermionic Fisher witnesses](https://arxiv.org/abs/2612.40099) and [symmetry-constrained spin bounds](https://arxiv.org/abs/2612.37741). The argument here treats occupancy and incomplete total weight separately for the three all-phase bounds. We make no priority claim.

## Replay or test alternatives

```sh
python3 -S -m quantum_ruler moment --above 6 --response trace
python3 -S -m quantum_ruler moment --lower 6 --response trace
python3 -S -m quantum_ruler moment --above 4 --response trace --retain .90 --tail .10
python3 -S -m quantum_ruler verify examples/orbital.json reports/orbital.json
```

[Input conventions](../examples/orbital.json) · [Exact calculation](../quantum_ruler/moments.py) · [Coherent-sector and false-positive tests](../tests/test_moments.py)
