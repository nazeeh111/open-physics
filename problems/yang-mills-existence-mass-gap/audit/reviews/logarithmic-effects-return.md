# Independent review of local relative entropy and spectral weight

I read Stack+ packet `b6e919c621eab4d32a4438cb2729f3aede99c955b08c059cbb100de563676dbb` with `stack+ review show` and its per-file option. Both packet integrity and the comparison against current files passed at review time. Line references below use the pinned files.

* `work/ym20-cone/logarithmic-effects.tex` is the manuscript.
* `work/ym20-cone/logarithmic_effects_check.py` supplies finite controls.
* `open-physics/problems/yang-mills-existence-mass-gap/paper/nested-effects.tex` supplies the charge estimate, especially lines 237–562.
* `open-physics/problems/yang-mills-existence-mass-gap/paper/radial-stress.tex` supplies spectral conventions and local assumptions at lines 239–378.

I also checked the cited project sources `spin-two.tex` and `stress-heat.tex` against commit `fd7057ddc27dd5be5e161354fa854191edb8d004` and consulted the external references linked below.

## Intended result and verdict

The first theorem bounds local Araki relative entropy against the vacuum by a numerical multiple of the cone radius times the global mean energy. Its separate rare-effect estimate drives a comparison between the bounded-energy norm of a local field and its vacuum norm. For curl components of momentum densities implementing translations on a total family, a gapless spectrum then forces vacuum weight at low energy. Covariance and conservation place a quantitative part of that weight in the timelike spin-two channel at every fixed nonzero spatial momentum.

**No blocking error found under the stated hypotheses.** The abstract admits a materially wider reading. I found one useful clarification for the shell calculation. The Yang–Mills application remains conditional.

## Findings

**R1 · Moderate if quoted separately, low for the theorem.** The opening at lines 46–51 says locality and positive energy suffice. Lines 76–81 also require global cyclicity and spatial uniqueness. Both affect the conclusion.

* Let every local algebra be the diagonal algebra on \(\mathbb C^2\), take \(U=1\) and \(\Omega=(\sqrt{1-\epsilon},\sqrt\epsilon)\) with \(0<\epsilon<1\). This vacuum is globally cyclic. The second basis state has energy zero and local relative entropy \(-\log\epsilon>0\). Its projector has compression norm one at every positive energy cut, although the vacuum probability can be arbitrarily small. Spatial uniqueness fails. Testing the unit vectors \(((n^2-1)/(n^2+1),2n/(n^2+1))\) for \(n=2,10,100,10000\) gave entropies from 0.446 to 17.034 at zero energy.
* Conversely take a vacuum line plus one excited line of joint energy and spatial momentum \((2,(1,0,0))\) with the same constant diagonal net. Spatial uniqueness holds. The vacuum fails global cyclicity, and the excited vector has infinite local relative entropy at energy two.

The issue is resolved if the abstract names a globally cyclic vacuum spanning the spatially invariant subspace. Neither example meets the body assumptions.

**R2 · Low, exposition.** Lines 708–711 define \(\nu\) with bounded-energy point forms. Lines 807–827 calculate it from vacuum distributions. The identification follows from the assumptions but merits a sentence. Smear a curl with unit-mass compact smooth approximate identities tending to a point. On \(E<s\), the cone bounds \(|\mathbf p|\le s\), so the Fourier multipliers tend uniformly to one. The projected vectors converge in norm to \(P_s D_{ij}(0)\Omega\) by point-form covariance. Their squared norms converge to the shell mass of the same cut by local finiteness. This also handles atoms on a cutoff boundary by retaining the half-open cut throughout. Stating that common limit resolves the concern.

## Checks that could have changed the verdict

**Logarithm and amplification, lines 210–443.** Subtracting \(\log u\) inside the commutator gives two Cauchy–Schwarz terms, each bounded by \(2b\). Dividing twice by \(L\) leaves \(O((RL)^{-1})\). Locality eliminates distinct-site terms after norm differentiation. Integrating a lattice origin gives the volume factor \((6R)^3\), hence \(\|\nabla F\|_2^2\le C R^2s/L\). Global cyclicity propagates the spatial mean limit from the vacuum to all vectors. The interval has harmonic measure \(1/2\) from \(iu\), giving an amplitude bounded by \((4/\pi)^{1/4}e^{-L/8}\). Choosing \(2\epsilon<1/8\) and then increasing the threshold is consistent with the compression contradiction.

**Entropy and copies, lines 446–517.** For nonzero spatial momentum the opposite time-frequency measures in the modulated commutator have disjoint support. Cyclicity therefore excludes every such momentum atom. The product projection at zero agrees with the vacuum product projection on product vectors, since convolution with an atomless measure has no atoms. This preserves the hypotheses without a Lorentz action. The integrated tail is \(R\varphi(H)/\delta\). The copy-independent additive constant disappears on division by the number of copies. The two entropy identities apply to arbitrary normal state pairs. See [Correa da Silva et al., equation (1.5) and Theorem 3.19](https://arxiv.org/pdf/2607.05195v1) and [Longo, Theorem 1.1, A2 and its converse](https://arxiv.org/pdf/2611.21549).

I tested the nonsymmetric entropy formula with noncommuting states \(\rho=|+\rangle\langle+|\), \(|+\rangle=(1,1)/\sqrt2\) and \(\sigma=\operatorname{diag}(4/5,1/5)\). The positive part of \(\rho-t\sigma\) contributes \((1-t+\sqrt{1+9t^2/25})_+/2\) up to \(t=25/8\). With \(x=1/t\), the reverse integral on \([0,1]\) has integrand \((1+(9/25)x/(1+\sqrt{1+9x^2/25}))/2\). Simpson quadrature with 10,000 subintervals gave 0.373106971598253 and 0.543183760275902. Their sum reproduces \(\log(5/2)\) to \(10^{-13}\). Dropping the reverse term fails, and omitting its exponential weight makes it divergent.

**Field norms, lines 521–660.** The bound \(v^\gamma-1\le C\gamma\sqrt v\) is uniform up to \(\gamma=1/4\). The repeated convolution decays as \(e^{-cKN\sqrt j}\) for large output band \(j\), so \(K\) can be fixed before shrinking \(\gamma\). The threshold projection needs only locality of \(|Y|\)'s spectral projections. Testing \(Y=|0\rangle\langle1|\) with outgoing interval \(I\) on the first basis vector and incoming \(J\) on the second gives \(Q=P_J\), \(\|Y^*P_I\|=1\) and \(YP_I=0\). The manuscript uses the necessary adjoint. The factor from \(100k\) intervals is absorbed by \(e^{CN}\). The decreasing-\(\delta\) argument works even if \(n\) is below the original growth exponent.

**Charges and spectrum, lines 664–916.** In the companion compression proof, the charge contributes \(R^4\), the averaging radius contributes \(R^3\Lambda^2/B^2\) and the interval count costs \(O(R)\). This gives \(B^5\le CR^7W^6\) and then the recurrence factor \(R^{12}\propto2^{24l}\). The Schwartz time cutoff can be recovered on bounded-energy words by compact approximation. The last vanishing argument uses the translation law on a total family in the same theory. A stress tensor of one factor alone would miss a gapless spectator.

For the canonical massless scalar, `stress-heat.tex` lines 660–686 give \(d\lambda=d\sigma/(960\pi^2)\). Exact rational integration yields \(\int_0^1 z(1-z)^{5/2}\,dz=4/63\), hence \(d\nu/dE=E^9/(60480\pi^4)\) and normalized heat \(6/\pi^4\). Counting both curl orders would double it. The spin-two part alone gives \(e^{tp}C_{00}^{(2)}=p^4/(1440\pi^2 t)\). For a general mass measure, the weighted energy integral contributes \(a^6\) before dividing by \(a^{10}\). The remaining threshold is \(a^4\), and \(K>8\) makes the discarded tail \(o(a^4)\). The change \(u=p/t\) recovers the stated logarithmic power uniformly away from zero momentum.

The pinned Python controls passed all 144 logarithm cases, 121 separated-site cases, 1,152 modulated interval cases and 72 shell cases. These are finite checks. The proof review used the analytic arguments separately.

## Remaining scope

Lines 919–951 correctly leave the construction of a selected Yang–Mills phase, identification and normalization of its physical stress insertions, the full translation law and the strict infrared upper estimate open. Resolving those questions requires observations or proofs for the same reconstructed continuum theory. No phase construction, physical mass gap, sharp numerical constant or independent formal verification follows from this review.
