# Independent review of Thermal transfers from four scalar sites

Reviewed the December 20 packet 4237f3d059a9eb60999fe807cf6f6a6b084cb0f0534c1a0bee6741e9f2d9ff8c. The source SHA-256 starts with 7047ec3b8c49. Line references refer to that snapshot of scalar-transfers.tex. The packet passed current-file verification. The review used the supplied brief, source and finite-check artifacts, plus independent derivations and a separate standard-library computation.

## Intended behavior and decision

The signal is the squared filter integrated against the positive reflected sign measure, divided by the unfiltered mass at the same regulators. The experiment first removes the mesh at fixed physical period and then takes the period large. The energy and spacelike rates in that order, the massive coefficient, the massless stretched exponential, and the two exact joint-limit transitions all survive review. The ordinary vacuum threshold of the full free field is \(m\). This even local measurement instead creates a pair with threshold \(2m\) from the vacuum, while an opposite-arc transition costs only one incoming particle. The calculation gives no bound on an interacting Wilson theory.

**One low-severity quantifier clarification** affects the tilt lemma at lines 849–874. I found no issue that changes a stated rate or coefficient under the order of limits used in its proof.

### Why the time margin must be fixed first

Read the positive-list bound as follows. For each fixed \(0<\delta<2t\) there exist \(h_0(\delta)>0\) and a constant \(C_\delta\) for which the bound holds for all smaller admissible meshes and large periods. Lines 850–855 place “all small \(h\)” before the range of \(\delta\), which could otherwise suggest a common mesh cutoff. This stronger reading fails even if the right side is allowed any finite constant depending on \(\delta\).

To see this, integrate the tilted positive arc at zero spatial offset before summing the Hermite degrees. Its temporal diagonal is

\[
D_0(\delta)=P^{-3}\sum_k\frac{a_k e^{-\delta\omega_k}}{2(1-e^{-P\omega_k})}.
\]

The spatial diagonal \(D_1\) replaces \(a_k\) by \(d_k^2/a_k\). Parity kills the mixed entries. The exact periodic variance satisfies \(v\le(1+e^{-Pm_h})D_1(0)\). Since \(a_k^2\ge\sum_{\nu=1}^3 h^{-2}\sin^2(hk_\nu)\), cubic symmetry gives \(D_0(0)\ge3D_1(0)\). For all sufficiently small \(h\), \(h\omega_k<3\). Hence

\[
D_0(h/10)/v\ \ge\ 3 e^{-0.3}/(1+e^{-Pm_h})>1.
\]

The positive terms with exactly one spatial derivative and \(2j+1\) temporal derivatives contain the factor
\(\binom{2j}{j}(D_0/v)^{2j+1}/[4^j(2j+1)]\) times a fixed positive multiple of \(D_1/v\), by the Gaussian sign expansion. These terms diverge. No finite estimate can apply to this vanishing margin.

**Resolution.** State the fixed-\(\delta\) quantifier before the mesh cutoff. Lines 1051–1063 already use that order, taking \(\delta\) to zero only after the regulator limit. The independent script checks the contrasting diagonal ratios at \(\delta=h/10\) and \(14h\). No change to the limiting formula is needed.

## Reconstruction and checks against the source

* **Signs and zero mode, lines 94–128 and 201–355.** For the phase \(e^{-ik\cdot x}\), the reflected derivative and the later derivative on the first arc give \((-a,+id)\) and \((-a,-id)\). Their outer product has \(H_{01}=+iad\) before the scalar factor. On the return arc both signs reverse after \(k\mapsto-k\), so the matrix is the same and the spatial character changes sign. At real spatial offset \(G_{10}=-G_{01}\). The mixed product in the Wick formula can thus subtract. Symmetrizing in Fourier space gives the positive square with a plus sign. Reflection gives independent centered derivatives at each site and the fair four-site sign. For spatial zero and mass zero the time Green column on the mean-zero cycle is \(-h j(N-j)/(2N)\) up to a constant. Its centered second difference with stride two gives \(1/P\) away from contact. Including the spatial factor yields \(P^{-4}\) in the temporal entry only.
* **All sign degrees and transfer, lines 270–410.** The trace at either collar endpoint is bounded by the exponentially damped spatial sum with a bounded zero atom. The standard Gaussian sign product has degree-two projection \(2X_0X_1/\pi\), norm squared \(4/\pi^2\), and only even total degrees. Positivity holds before pushforward since tensor products of the individual Hermitian mode matrices are positive. With \(v\asymp h^{-4}\), the trace bound raised to degree \(j\), times \(v^{-j}\|T_j\|^2\), gives \(O(h^{16})\) for the weighted tail from degree four. The closed oscillator chain at positive mass supplies the same covariance for continuous strip separations. Its squared kernel entries are identified with the explicit measure by spatial inversion and Laplace uniqueness on an open interval. This argument avoids any uniqueness claim from finitely many lags or a zero-frequency stationary oscillator.
* **Normalization and limits, lines 413–515.** Symmetrization supplies \(A/2\) per ordered pair. Opposite signs give two equal contributions after relabeling, hence \(A\) in the filtered sum. At zero offset the integrated mixed entries vanish. The total mass is a product of strictly positive diagonals. Compact momentum convergence, the uniform heat tails and the \(O(P^{-4})\) negative arc at zero mass justify the joint denominator \(\kappa M_t\) after division by \(h^8\). A fixed compact set eventually needs no frequency reduction. The vacuum wave function, including the bosonic symmetrization factor, squares to \(A/2\). An open same-sign momentum box gives pair support arbitrarily close above \(2m\).
* **Finite sign readings, lines 517–592 and 803–840.** At the cutoff the maximal hyperbolic tangent is \((\sqrt{n+1}-1)/(\sqrt{n+1}+1)\), giving the claimed geometric tail. On the outer part \(|hu|>1/2\), \(n=o(1/h)\) defeats \(2^n\) after weighting. Uniform Schwartz section bounds and the exponential moment of the whole positive measure allow summing all spatial modes. The positive Fourier exponent selects the specified signed mode. The result controls absolute errors in the ordered limit. At fixed small mesh a nonzero polynomial cannot vanish on an open interval of positive-positive energies. That gives rate zero even for a subthreshold filter, consistently with the separate exact spectral calculation.
* **Ordered rates and jets, lines 594–729.** The heat splits as \(e^{-(P-3t)E_k}e^{-tE_k-2tE_q}\), leaving summable tails. A single perturbed interior grid pair gives the reverse exponential estimate since \(q_1/E_q\) varies on open sets. For an invariant transfer let \(R=|r|\). Feasibility at input energy \(E\) and transverse momentum \(p_\perp\) is measured by \(R^2(E^2-m^2-|p_\perp|^2)-(uE-L^2/2)^2\). Its positive root at \(p_\perp=0\) is the asserted minimum. At zero mass it equals \(L^2/[2(R+u)]\), tending to zero at large boosts. At positive mass it grows uniformly at large \(u\) for bounded \(L\). The rest surface gives the minimum \(m\). Closure suffices for that exponential rate, while a positive leading coefficient requires an actual nonzero value on the surface. Rescaling \(k=z/\sqrt P\) contributes \(P^{-3/2}\), the Gaussian integral gives \((m/2\pi)^{3/2}\), and \(A(0,q)=m q_1^2/(4E_q)\). Squaring a homogeneous Taylor term of degree \(\ell\) contributes \(P^{-\ell}\). The stated quadratic rest-surface zero therefore gives \(P^{-7/2}\).
* **Massless scale, lines 731–801.** The zero atom paired with a massless mode is lightlike and excluded. For the remaining opposite arcs the inequality \(4|k||q|>b^2\) and the heat \((P-T)|k|+T|q|\) give the cost \(b\sqrt{T(P-T)}\). Keeping a fixed fraction for summability and then removing it preserves the limiting constant. Exactly antipodal momenta annihilate \(A\). Perturbing directions before approaching the band edge preserves a nonzero matrix element, and rounding changes the invariant by \(O(P^{-1/2})\). The extra filter cost is \(o(\sqrt P)\).
* **Exact energy edge, lines 842–928.** Marking one negative mode costs at most a factor \(j\), absorbed by the convergent degree sum. The negative zero-momentum input and a fixed positive outgoing momentum supply \(P^{-6}e^{-Pm_h}\) after normalization. The positive list begins at \(2m_h\), where \(2m-2m_h=m^3h^2/12+O(h^4)\). Squaring the flat filter gives the constant \(48/m^2\). At exactly zero pair momentum the derivative square vanishes. The stated rounded \(q\sim h^{3/2}e_1\) restores a positive factor of order \(h^3\) with an \(O(h^3)\) energy change whenever \(Ph^2\) has a positive limit, finite or infinite. Taking the cheaper cost gives \(\min(m,48/(m^2\lambda))\).
* **Dispersion and aliasing, lines 930–1092.** Any genuine spatial folding forces \(\sum|k_i|\ge\pi/h\) and hence \(U\ge c_1\pi/h\), excluding it from a bounded \(\sqrt h\,U\) subsequence. On such a subsequence the Taylor expansion and \(S>U\) imply \(\sum\omega_i^{-1}=O(\sqrt h)\). Every mode has order \(h^{-1/2}\), so the degree is bounded even though the original sum ranges over every degree. The nonnegative angle penalty forces a common limiting direction. Combining any two positive fractions strictly raises the sum of cubes and lowers the reciprocal sum, so a pair optimizes. Writing \(y=x(1-x)\) gives the derivative sign \(3b^2y^2+6m^2y-m^2\), yielding the stated unequal optimum. An interior direction with nonzero first component can approach the supremum even if the extremal direction has zero first component. Independent rounding changes the angle penalty by \(O(P^{-2})\). The positive tilted upper bound with fixed margin and this interior witness give \(\min(m,Td_*/\lambda)\) for \(P\sqrt h\to\lambda\). The witness also gives positive mass for an open box at fixed small mesh. Neither this joint rate nor the energy-edge transition follows for a prescribed polynomial diagonal.

## Numerical evidence and limits of the review

From the problem directory, the requested command ran to completion and reproduced every byte of scalar_transfers_check.log. The second command ran independently in the review. Both controls are distributed in the problem directory.

    python3 -B scalar_transfers_check.py
    python3 -B scalar_transfers_audit.py

The independent program uses the Python standard library and does not import the pinned checker. Results include the following.

| Test | Observed result |
| --- | --- |
| Direct elimination of the periodic time operator after spatial Fourier transform, \(N=37,m=0\) and \(N=38,m=0.9\) | Both reconstructed every derivative matrix at the collar endpoint. At \(x/h=(2,-1,1)\) the mixed contraction reduced the direct product by 8.58% and 10.72%. |
| Three-dimensional projected degree-two weight at \(rP/(2\pi)=(\lfloor N/2\rfloor-1,2,-1)\) | Folded inputs contributed 9.02% and 33.32%. The reduced positive squares matched the directly convolved matrices. |
| \(N=38,m=0.9\) tilted temporal ratio | \(D_0(h/10)/v=21.31617\), compared with \(D_0(14h)/v=0.00004948181\). |
| Two radial midpoint integrals and shell multiplicities from cubing the one-dimensional counting series | \(M_tC_{f_g}=3.96218038078\times10^{-8}\). Ratios at \(P=24,48,96,192\) were 1.61626112, 1.27340155, 1.12887876 and 1.06258470. Increasing the cutoff at 96 changed the ratio by \(4.01\times10^{-12}\). |
| Mass-shell bisection in 105-digit decimal arithmetic | All 27 checks through \(u=10^{16}\) agreed with the minimum and strictly higher costs at nonzero transverse momentum. |
| Massless grid pairs approaching antipodal directions and the open band edge | Scaled one-pair costs decreased from 1.99628 to 1.61678 toward \(b\sqrt T=1.58114\). |
| Degree-eight recurrence at \(g=1.25\) and positive pair energy 2.079275 | The polynomial value was 0.00038860635 where the exact filter vanishes. |
| Energy edge with \(m=1.25\), \(Ph^2=4,64\) | The single-witness filter costs approached 7.68 and 0.48, on opposite sides of the thermal rate 1.25. |
| Direct minimization of the unexpanded dispersion along three directions at \(h=1/4096\) | Scaled onsets 3.02353142, 3.22812709 and 3.34611567 agreed with predictions 3.02351123, 3.22808767 and 3.34606521. The smaller fraction was about 0.19126. |
| All 17,976 unordered partitions of 36 into at least two positive integers | The least fraction cost strictly increased at every degree from 2 through 36. |

The finite checks test selected identities, witnesses, and failure modes. The bounds over arbitrary degrees and the limit exchanges rely on the analytical arguments above. The small \(10^4\) examples in the pinned checker test separated correlations only. The independent \(37^4\) and \(38^4\) examples have \(t=9h,\rho=h,s=-4h\), satisfying the full collar restrictions. I did not rebuild the optional PDF or inspect external bibliography claims. No pinned file was changed.
