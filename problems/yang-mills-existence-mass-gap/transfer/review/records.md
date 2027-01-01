# Independent reviews of the research drafts

Each reviewer was launched with a fresh context and the indicated Stack+ packet. The source snapshots are in the local review store and include the original requirements. The restarted reviews had been interrupted by a service usage limit. Each reviewer was asked to recheck the packet before continuing. This record retains the reviewers' findings and quoted passages. The packet checks establish file integrity. The mathematical checks are bounded model-assisted reviews. None is publication review, committee acceptance or Lean verification.

## Cell and polynomial comparison

Reviewer review_labels, packet 52c03cfd5f35d708551277a66ab3f029b2d5a8290d8efec1b62c71f6e811dcb5. Read REQUIREMENTS.md, paper/labels.tex through line 442, formal/Variance.lean, investigations/finite.md and checks/finite.py. No compiler or diagnostic run by this reader.

> Both finite comparisons look sound with integer buffer thickness and positive-mass cells. They reduce the cost of controlling unresolved link variables. The decisive variance estimate for the retained variables remains open.

L1, high, original paper lines 65–69, 270–274, 438–442. The uniform weak-coupling estimate is absent. Erode the updates by the proposed buffer in the finite cell test or enlarge the core by one layer in the polynomial version. Supply the periodic field attachment.

L2, medium, lines 108–112 and 205–220.

> The text allows \(l\ge0\), but terms with \(k<l\) need not vanish for fractional \(l\). Take two variable \(U(1)\) links sharing one plaquette, all other links pinned to identity, \(A=B\) the first link and \(l=1/2\). With one variable incidence across the cut, the displayed bound is \(2/3\). Condition the second link to an angular cell of width \(d=1/(10\sqrt{1+\beta})\) centered at zero. Choosing the first link to have phase \(\pm\pi/2\) gives conditional densities proportional to \(\exp[\beta(5\cos t\pm\sin t)]\). Their masses concentrate on opposite halves of the cell as \(\beta\) grows, so total variation tends to one.

L3, low, lines 57–61, 113–121 and 420–431. Use positive-Haar cells. Full-core refresh at threshold one can give a zero certificate matrix, so allow extra null modes.

L4, medium, Variance.lean lines 61–70 and 111–161. Lean proves the real projection comparison. It assumes the leakage, retained and residual estimates. Add a genuine two-plaquette test with separate incidence indices.

## Periodic blocks and time slabs

Reviewer review_slab, packet 205311d982be9bc91b321a4a8df66e1b29b6173386f59c1bfa447c3c80d4a95f. Read REQUIREMENTS.md, investigations/finite.md, investigations/slab.md, checks/finite.py and checks/slab.py.

S1, blocking. The tuned Wilson input and attachment are absent.

S2, medium, slab lines 160–177, 222–226 and 234–238.

> The odd-period proof can lose the strict gain. [...] For example, \(\lambda_3=17/10,\lambda_4=4/3\) gives \(u_3=20/3,\ u_4=46/5<10\). The envelope gives \(u_4=460/39>10\). These bounds are valid even for independent slices. I also checked the positive transfer \(T=\left(\begin{smallmatrix}300&2\\2&3\end{smallmatrix}\right)\) by enumeration. Its worst three-step correlation is \(896/1313\), and every four-step pairwise correlation is below \(1/6\). Thus even the best three-step bound can prevent a successful envelope in a positive chain.

The reader proposes a third-color sweep at a remote site on odd circles and requiring strict comparison for the envelope on an interval.

S3, medium, finite line 246.

> Independence alone does not imply this. As a check, take four independent stationary Gaussian coordinates with lag correlations \((i/5)^k\), \(i=1,\ldots,4\). Let \(X\) have coefficients \((8,-12,8,-2)\), \(B\) have all coefficients \(1/2\), and \(A=X-B\). Reveal \(A_0\) and \(X_{\pm1},X_{\pm2},X_{\pm3}\) by deterministic local draws. Since \(\operatorname{Cov}(B_0,A_0)=\operatorname{Cov}(B_0,X_{\pm k})=0\) for these three lags, the conditional predictions are exact local readings and the conditional product errors vanish. Yet translating the fine predictor \(A_0\) gives pairings exceeding the desired ones by \(0.5,0.3,0.2\).

S4, low, finite lines 275–289. Require bounds along the same allowed frequencies tending to the chosen value.

> I found no further defect in the movable-shell estimate, its charge for rare configurations, the alternating-wall argument, or the four-step and paired-clock estimates. At \(n=1024,b=8,\beta=1\) I obtained \(\gamma\approx3.19417\times10^{-5}\) and \(4\lambda\kappa\approx0.00063603<\sigma\approx0.00097348\). For the actual two-state example in [slab lines 522–530], independent exact enumeration gave worst squared correlations \(6170256/17147881\approx0.359826\) for three steps and \(128221131298248/554796248601673\approx0.231114\) for four.

## Gauge geometry

Reviewer review_geometry, packet 7a66bdcb606c416d2824a68263bc21c7f0aae30c1ecda5b3848a9ebbdfd6a3a6. Read all three files and ran checks/geometry.py. Also consulted the cited Clay, Knapp, Gaussian strip and critical Ising sources. Full access to the Meinrenken PDF failed.

G1, major, geometry line 424.

> The stated dichotomy misses configurations where different translated squares lose their large holonomy at different times. For \(\ell=3\) and \(3\mid n\), start with the coherent field. At time \(j=1,2,3\), set the first two spatial links to identity precisely on planes \(x_3\equiv j\bmod3\), leaving the other planes coherent. No square stays large throughout, yet only one third change at any common time. Strict inequalities persist on an open set of positive Wilson probability.

G2, minor, lines 180–187. Reverse edges must use the transpose of the normalized polar factor. Inversion instead multiplies the expected transpose by the square of the normalizer.

> I found no further consequential divergence in the compression, orbit normalization, or critical impostor arguments.

## Infrared analysis and replica information

Reviewer review_info, packet f8136b83c544e1df8b2296564855236077da683b8aa1dc2633c6a8fa042b0998. Read REQUIREMENTS.md, checks/information.py, investigations/information.md and investigations/infrared.md. Did not consult external sources or run Lean.

I1, blocking for continuum extrapolation, information lines 45–60, 230, 582–596 and 718.

> With \(N=P/a\), fixed physical period \(P\), and \(\beta\asymp\log N\), a uniform extension of (4) would give
> \[
> -\frac{\log(a\Delta_{N,\beta})}{\sqrt\beta}
> \ge \frac{\log N+\frac13\log\beta-O(1)}{\sqrt\beta}\longrightarrow\infty.
> \]
> The fixed-\(N\) full-gap exponent in VI instead has a finite iterated limit for nontrivial center.

I2, high, infrared lines 273–309. The October specialization requires the matching product laws, normalization, equivariance, schedule, clipped-action and interaction bounds. Merely having small stencils would allow shared tags.

I3, medium, lines 315–336. Require constants bounded in both regulator limits and matching shifts at all used lags. I4, low, information lines 325 and 518–528. Restrict the first proof to at least three temporal slices and the second to even tori.

> The pinned Python suite and the embedded exact cube calculation passed. I independently recovered 2,752 protected crossings among 4,096 masks. I tested the one-axis energy lower bound on 1,536 twist triples across \(N=4,5,8\), including a separate non-toral commuting \(SO(3)\) example. At \(N=4\) its excess energy was \(1.6719673\) against the one-axis lower bound \(0.8858175\). The rank arguments in III use the joint color frames essentially. They establish splice exclusion, with no corresponding conclusion for six individual traces.

Optional refinement proposed by the reader. Between visits to the same temporal slab a nonempty spatial run is necessary. Weighting the two possible displacements gives the sufficient criterion \(D[R(z+z^{-1})+2(R-1)]<1\) for rate \(z^{-n}\). This suggestion was outside the original packet's theorem.

## Thermal rank and lattice bootstrap

Reviewer review_bootstrap, packet dbbb505288dc4be3cacb3fc157cd64ea8c6f15e2d1f65c556147b77bf090341a. Read REQUIREMENTS.md, investigations/bootstrap.md, checks/bootstrap.py, sources/PINS and cited November Lean statements for geometry, Wilson lattice, trajectory, fields, finite volume, existence, hierarchy, reconstruction, Wightman theory, phases, short distances and field measurements at c1bb5a5566b2bad9d593980d470439f815895317.

> I found no blocking error in §§7–10. Under the cited reconstruction and phase hypotheses, the argument gives a necessary upper bound on how much Gibbs weight can see a fixed positive energy cost when its rank is multiplied by \(B\). A positive limiting deficit in (30) would imply at least one nontrivial gapped phase. The missing lower bound for the Wilson matrices remains decisive.

B1, low, line 780. A one-dimensional vacuum eigenspace does not mean the vacuum spans the entire phase. B2, low, checks lines 271–371. Add a complex-valued cross-term check for (31).

> Take \(K=\operatorname{diag}(1,3/4)\), \(A_1=|2\rangle\langle1|\), \(A_2=iA_1\), \(k=0,\ r=1/2,\ s_0=d=2,\ h_0=1,\ w=3,\ \ell=24\). With \(Z=1+(3/4)^{24}\), both sides of (31) equal \(4(9/16)^2/Z^2\). Replacing \(B_{\beta\alpha}\) by \(B_{\alpha\beta}\) makes the right side zero. The manuscript has the correct order.

> The pinned arithmetic script passed. I independently checked 225 exact complex-matrix cases and 225 rank comparisons, including repeated eigenvalues and 45 endpoint equalities. I also checked the shifted markers in (28), the concatenated four-mark train, and the limit order in (33).

## Stress and the high-degree limit

Reviewer review_distant, packet d78952f710a930a9f280a9611230902d7586aa9e894491fa792d8ea6c1a12130. Read REQUIREMENTS.md, investigations/distant.md, checks/distant.py and sources/PINS. Inspected the November matched hierarchy and the cited ordered-fields and strong-locality sources at d6643aa30430a2c174241be50e86c893156188f3. No upstream Lean replay.

D1, medium, distant line 1013.

> Equation (28) and the positive infrared limit in (36) do not imply a uniform positive upper and lower bound for \(\omega\) on the entire positive axis. The upper bound can fail even with the compact charge laws.

The reader's example replaces the free Maxwell stress by \((1-\lambda\Box)T\), leaving the charges unchanged but giving \(\widetilde\omega(E)=A(1+\frac23\lambda E^2+\frac{16}{99}\lambda^2 E^4)\). This grows without bound in the ultraviolet.

D2, high, lines 24–27 and 192–200. Verify the same-theory identification on every left extension of the ordered real-time vectors. D3, blocking, lines 229–238, 747, 955–963 and 1053–1055. Prove a compact bound or the eventual strict deficit in the interacting theory.

> The angular induction, exclusion of low-energy states, local contraction, analytic amplification and symmetric-domain argument in lines 61–188 are consistent under the explicit §1 assumptions. [...] The fixed-degree threshold, oscillator cutoff \(8nt+36t\), dimension 18, finite-cutoff compactness and the two endpoint limits in lines 692–881 check out. The result for increasing degree concerns the momentum-density derivative family.

> The snapshot’s [distant diagnostic] ran successfully [...] It reproduced all ten threshold enclosures and the Bessel bracket. Both decimal runs gave a maximum computed residual of \(4.113\times10^{-77}\). These checks do not measure an interacting Wilson correlation.

## Full conditional-variance paper

Reviewer review_paper, packet 5fee27f0765d91ef2e4b0e8f49cf6fd9feaee30c2de3b7909a0d7daad5403b58. Read all eight files, relevant formal sources for both constructions, combined check and Clay. No Lean execution. The reader could not extract the November PDF in one in-memory operation because automatic review rejected a payload above 64,000 bytes. The separate local PDF text and comparison sources are available for the scope check.

> I found no sign error in the two-interval identity, the treatment of downward transitions, or the passage from averaged inequalities to every supported sector. The requested Yang–Mills construction and mass gap remain open.

P1, decisive. No uniform weak-coupling variance estimate. A word-dependent heat estimate cannot replace the short-period trace condition. The alternative needs bounded approximants with identical placements on one run.

P2, medium. Name the combined check correctly, and exhibit the matching witness used for each physical bridge. The bootstrap note was outside this packet.

P3, low. Freeze the common lower bound for the sampler, allow room for four positive interval lengths and restrict the TV upper bound to the unit interval. An unrestricted upper bound of \(e\) makes the multiplier vanish for a two-level model with nonzero energy variance.

> A direct four-wall enumeration with transfer eigenvalues \(1,0.6\), \(a=d'_0=1,\ t_0=2,\ P=10\) produced score covariance \(0.001837662495010027\), agreeing with the auxiliary energy variance to roundoff.

P4, challenge. Include two complex vectors whose diagonal tests pass but whose matrix has a negative eigenvalue, a family-dependent ratio, continuous positive threshold, multiple vacua and a vacuum-only model.

## Short physical periods

Reviewer pressure_review, packet 87f8a37d2a2135f0980230710337d52a28b72f4b0d213a2e5f7984cb41339af6. Checked the core estimate through (1) in the pinned revision with 33 October files, 39 November files, 27 paired native sources and three earlier manuscript digests. The separate later extensive refinement requires its own review. No upstream Lean replay.

> Equation (1) passes the paper review conditional on the specified Lean inputs.

T1, low. The diagonal lemma needs product-measurable functions and jointly measurable kernels. A countable–cocountable probability on the first uncountable ordinal admits separately measurable ordinal cuts with the wrong diagonal integral. The Wilson application uses Borel data. The reader checked the repair, signed-factor comparison, exchange, walk geometry, branch of the recursion and absorption of the longer trace.

## Stress on the November construction

Reviewer ward_review, packet ad6b6a43261f733eaa70af6a937636473f856f35d86048fbf6f39b457a21e53a. Checked the five packet members, 39 cited and 12 supplemental November Lean files, six prior source texts, and ran the 45-range check. The cited CERN document had a browser challenge. The reader supplied an independent local analytic argument with compact cutoffs and opposite frequency cones for the edge step. No Lean rebuild.

> The conditional results in §§1, 5–8 survive this review. I found no blocking mathematical error in the same-phase identification, the conformal stress limit, or the strict modified sign.

W1, low. The planted words have dense linear span. W2, low. Formula (41) uses a connected value and would be false for an arbitrary raw additive constant. W3, low. The gapless, bounded assumptions must continue in §7.1. W4, decisive. Neither the angular comparison (44) nor the required cumulative divergence (45) is derived.

The reader proposed an additional test using the improvement \(c\partial_\mu\partial_\nu\phi\) of a massless free scalar. The mixed pair gains \(10c^2/(\pi^2t^6)\). The charges and trace do not change. The long-distance ratio becomes \(95/6561>1261/334611\). This example does not have the required Wilson ultraviolet anomaly.

## Coupled walls

Two separate follow-up readers verified packet f7c3e6c671a7333f13a547969f4bb2b08e070b7bd71112acad41b09a642f8f94 against current files. Each continued a completed independent assignment. Both identified the tuned weak-coupling hypothesis and the full physical identification as unresolved.

Reviewer review_slab read §§1–2 and 6. A two-state transport calculation with rows (9,1) and (1,1) at four walls and \(c=0.33\) gave thermal tail 0.00008535, optimal middle mismatch 0.00070404 and signed-source bound 0.00075829. A 225-letter count expansion of a two-link \(\mathbb Z_2\) ring reproduced transfer eigenvalues to within \(1.4\cdot10^{-15}\) and bridge predictions to within \(10^{-15}\).

C1, medium. A collar of face neighbors can miss a plaquette involving cells at a diagonal displacement. On a four-dimensional binary Wilson model at \(e^{2\beta}=2\) pin the exterior to identity at the origin, then flip the direction-2 link at \(e_1-e_2\). Enumeration changes the first positive probability from \(275264/280384\) to \(137632/147872\).

C2, low. The total-degree truncation preserves simultaneous gauge symmetry, even though individual features can change. C3, low. Require a nonempty update and integer \(k\), and make the passage to the exact cost by weak limits explicit.

Reviewer review_bootstrap read §§3–5 and the conditional attachment, including the bootstrap evidence at the pinned matching revision.

> I found no blocking mathematical error in §§3–5.

C4, low. The polynomial vanishes on upward low-to-low transitions. Downward transitions can survive with favorable sign. C5, low. Repeat the smallness condition near the thermal tail estimate.

> I also tested 128 interpolants with exact integer arithmetic, including 64 fractional exponents, coincident bases, zero bases, and bases separated by \(2^{-20}\). All 768 node evaluations and coefficient bounds passed.

The reader checked 224 range cases, the analytic extension and ray estimates including the ellipse normalization and slit constant, and 100 exact complex-matrix cases with repeated or missing levels. There were 119 upward cancellations, 292 favorable downward terms and 28 negative filtered readings covered by the error bound.

## Magnetic obstruction

Two independent readers rechecked packet 890b836381348d64b5b15274a69c172fd8b255604b1f5e27e8be1dc8f1da59a9 against the then-current files. Both reviewed the original patch hypothesis as well as the twisted model. The designations below refer to the packet's line numbers.

Reviewer review_geometry checked all of paper/flux.tex, the relevant definitions and §§4–5 and scope of paper/labels.tex, investigations/finite.md §§1–2.1 and pertinent checks, and the earlier magnetic-purity.tex at f8976df8.

> I found no fatal mathematical flaw. The contradiction to the full conditional patch test in labels.tex §4 follows for the stated central quotients at sufficiently large fixed \(\beta\).

The reviewer tested 64 exact clock and shift configurations in the SU(4) cover, including nontrivial seam-crossing defects, lift changes, reflections and two filling orders. Of these 48 had nonzero dual current. Two repairs recovered the same odd sign. Ignoring a single-link defect on reflection gave an incorrect sign on a plane. The reader also checked 21,837 even tile patterns and over 4.7 million support incidences, including odd strides.

The second reader, review_paper, checked the local probability bound, the two-scale argument, the alternating projections, transport of the patch quantifiers and the absence of any positive lower bound assumption on the twisted partition ratio. In particular, the new argument pays the full surface loss only once.

F1, medium, flux lines 580–588. Integrating a conditional estimate still permits localization by exterior indicators when the test class is arbitrary. State a genuinely different averaged test.

F2, medium, labels lines 68–69, 501–511 and 1396–1400, finite line 448. Correct the old universal target to reflect the obstruction.

F3, low, flux lines 54–55 and 124–129. To remove the cap in the abstract's gap bound, test a nonconstant single plaquette. At most 16 blocks touch it, which bounds the uncapped gap by 16.

F4, quantitative improvement. The second reader tightened the shell threshold, applied the contradiction at \(360/1024^2\), and perturbed exterior links in a small ball by an explicit density-ratio comparison. This gives an open set of failures as well as a bound on the best common constant. The first reader suggested the shorter direct four-cell reflection proof, which works on every even torus.

Neither reader inferred a small physical energy from the finite twisted law. The separation lower bound in physical units shrinks when the mesh is removed first. Both worked on proofs and direct finite checks, with no Lean replay.

## Components and translations

Review comments from review_labels on packet 6aae024bc6ffc56dd1f8a6acc6e4ec3c8bd4416f945f678ef89e3e532b3f5fa8. The available comments contain improvements. A completed independent verdict on the revised manuscript is not claimed.

R1. The mixed sine and interval overlap has the same one-step factor as the sine overlap. The resulting convex combination of the two Fourier corrections of the first paper lowers the weighted test to \(1/4096\) at side 512. Its unweighted sufficient bound is \(1/32\).

R2. Consecutive active center times in the projection argument differ by at most one stride. This doubles the physical rate. The second thermal assumption can keep the divisor \(Z(P)\).

R3. In the restricted twisted model the plane sign exists for every allowed configuration. For any one update an avoiding plane and its collar determine the sign. Thus this sign lies in the kernel. Both values occur at the two projectively flat clock and shift configurations.

## Moving a single boundary

Reader read_advance, fresh context with fork_turns set to none. Original return follows.

**Packet `2e2a388dec9ea8a2f38b6e14a00711978988f19aa7844f79b92e18cbf1e986bb`** verified current, with no stale files. I found no material error in either conditional criterion. The requested Yang–Mills construction and mass gap remain open.

- **Critical for the research goal.** `paper/advance.tex` lines 135–153, 315–330, 475–523, 598–611 explicitly leave the Wilson estimates and physical reconstruction unresolved. `formal/Acceptance.lean` lines 216–239 assumes compatible physical generators, dense words, phase regularity, and approximating experiments with log-convex differences. `formal/Advance.lean` lines 78–86 proves the coefficient calculation for entropy. It does not formalize the two probabilistic passes. Closing the research goal requires deriving these inputs on one calibrated trajectory per group, with a simple vacuum and nonconstant heat orbit.
- **Low, transfer convention.** `paper/advance.tex` lines 259–262 and `checks/advance.py` lines 38–45 use opposite apparent orientations for \(B\). Define the paper’s \(B\) with final wall as row and initial wall as column, so it is the transpose of the diagnostic’s real matrix. For \(K=((20,1,1),(1,17,2),(1,2,19))\), 26 steps, reflection at 7 and row-major sign pattern `+++−+−−−−`, I obtained the antipodal norm \(0.2753430124\). Reversing \(B\) gives \(0.2567400781\). A stated convention aligning the trace with the conditional norm resolves this.
- **Low, posterior absolute continuity.** `paper/advance.tex` lines 334–344 applies the relative entropy test to “any variable” on the complementary path. For a continuous wall and \(S=U\), the posterior is singular. State that the inequality is immediate when the input information is infinite and otherwise follows by almost-sure absolute continuity. Both actual applications already satisfy this condition.

The fixed far endpoint gives the correct one-sided comparison. Averaging the exceptional-boundary excess before iterating yields the stated \(4M^2/(1-2c^2)\) error factor for complex marks, and the physical step is \(2d\). I independently enumerated a 26-step three-state circle with diagonal 20, off-diagonal 1, \(d=3\), \(t_0=1\), and \(S=\mathbf1[X_{-1}\ne X_0]\). At \(j=1\), dropping the extra conditional information term fails by \(0.0002517553\) nats. The paper retains it, bounded by \(b_4=0.0157996374\). This example also tests a period indivisible by \(d\).

I read `REQUIREMENTS.md`, `paper/advance.tex`, `formal/Advance.lean`, `formal/Acceptance.lean`, `checks/advance.py`, `tmp/Acceptance-4.log`, `tmp/Advance-3.log`, and `tmp/advance-diagnostic.log`. I inspected the supplied Lean logs without replaying a build. No files changed.

## Predicting a slice from two boundaries

Reader read_prediction, fresh context with fork_turns set to none. Original return follows.

**No fatal error found in the conditional arguments.** Packet `5ca7108c5f5fdfca206f06ab32b4d1120037aa4eb41d217c5082168e48967983` verified current. I read `REQUIREMENTS.md`, `paper/prediction.tex`, relevant parts of `paper/sectors.tex` and `paper/labels.tex`, and `checks/prediction.py`. I made no edits or builds.

- **Blocking for Yang–Mills existence and the gap.** The local estimate in `prediction.tex` lines 188–208 and the alternative information estimate at lines 770–783 remain hypotheses. The proof also requires the same physical reconstruction and appropriate probe controls. Resolution requires deriving these inputs on a tuned trajectory for each group, including admissible rare exteriors for the local route. The paper acknowledges this.
- **Low severity, Section 6, lines 814–816 and 893–894.** Specify padding at the outer end by \(B'=B K_\Delta,\ w'=w+\Delta\). Cyclicity then gives \(C_{B'}(s)=C_B(s)\) exactly. Inner padding instead tests \(s+2\Delta\). This explicit identity would resolve the ambiguity.
- **Low severity, lines 779–783 and 974–986.** Explicitly carry over phase continuity, full support and density from Section 4 into the physical conclusion. A full-support average alone can miss an exceptional phase of measure zero. Continuity of the relevant spectral expectations resolves this.

I verified both factors of two in the entropy-to-shift bound, the derivative’s complementary minus sign, the separation \(P/6-O(1)\), and the thermal loss \(e^{Pm/2}\sqrt{p_{\rm mov}}\). They yield \(m<\mu_0/6\) before endpoint passage. An independent three-state calculation with nonuniform ground vector \((1,1,2)/\sqrt6\) and energies \(0,.112,.158\) reproduced the Section 6 conditional score identities to within \(2\times10^{-17}\). At \(P=32\), quartering the mesh twice reduced the logarithmic comparison error from \(0.001524\) to \(0.0003795\) to \(0.00009476\). This tests the formulas only.

## Physical band, first reader

Packet `cf2d923d1c6743c89f75ee863aed2095bd843a51c63e3e269e50e91d2a6a96e8` verified current with no stale files. I read `REQUIREMENTS.md`, `paper/band.tex`, `checks/band.py` and `evidence/tests/band.log`. No edits or builds.

**Verdict.** The fixed-spacing strong-coupling argument survives my checks, subject to one repairable ambiguity in the limiting physical space. The continuum Yang–Mills problem remains open.

- **Medium — completeness of the limiting band**, `paper/band.tex` lines 545–558 and 569–607. The proof uses products of separately gauge-invariant slice functions. The stated cylinder space could also include simultaneous gauge invariants such as \(\chi_\alpha(U_e(0)U_e(t)^{-1})\), whose factors are charged. To cover that larger space, approximate continuous cylinders by products of arbitrary continuous slice functions and average over the finitely many relevant vertex groups. The physical projection commutes with dressing, is contractive in \(\mathcal B\), and drops out against the physical left column in real pairings. Showing the spatial tail bound for these averaged products would resolve the issue. Continuous functions suffice for density and avoid the unproved passage from weak convergence to all bounded measurable functions.
- **Decisive for the user’s goal, acknowledged in the paper** — lines 964–1039. Temporal refinement leaves the spatial lattice fixed. The required weak-coupling ratio grows as \(g^{-4}\), outside the proven interval. A resolution requires a nontrivial spatial continuum limit with the physical sign bound on a dense span and a finite positive spectral threshold in that same representation.

I found no failure in the dressed-vacuum cancellation, entangled tensor estimates, relative bound, contour orientations, coefficient locality, or volume estimates. For an independent check at the SU(2) endpoint, the contraction factor is \(15/32\), the relative bound is \(7/256\), and a first-band circle of radius \(3/8\) gives a Neumann bound of \(7/16\). I recovered the hopping coefficient \(-1/168\), threshold coefficient \(-71/840\), and curvature \(1/63\). The claimed sign multiplier becomes strictly negative at half the derived gap, confirming that a hidden lower-energy mode would violate this test if the physical span detected it.

## Physical band, second reader

Verified packet `cf2d923d1c6743c89f75ee863aed2095bd843a51c63e3e269e50e91d2a6a96e8` with `--current`, no stale files. Read `REQUIREMENTS.md`, `paper/band.tex`, `checks/band.py` and `evidence/tests/band.log`. No edits.

**Low severity — orientation convention.** `paper/band.tex` lines 94–99 allow individual face orientations, while lines 506–516 assume translation-invariant matrix entries. For the SU(3) defining representation, the two minimal types are \(3,\bar3\) with \(\kappa=4\). The second-order hopping coefficient is \(-1/15552\) for \(3\otimes3\) and \(-1/9792\) for \(3\otimes\bar3\), by the respective decompositions \(6\oplus\bar3\) and \(1\oplus8\). Flipping one face while keeping its label fixed changes the coefficient. Specify translation-compatible face orientations or exchange each reversed face’s labels with their duals before Fourier transformation. The issue is resolved if translating a labeled neighboring pair preserves its matrix entry in that frame. The spectrum is unaffected.

**Independent checks passed.** Enumerating closed four-step walks gives 24 simple directed cycles through the origin on each of \(N=5,6,7\), all elementary squares. At \(N=4\) six extra winding walks appear. For minimal representations \(A,B\), invariance of each trace form gives the shared Casimir variance \(4\kappa^2/\dim G\), strictly positive for every global form. The SU(2) calculation yields hopping \(-1/168\), diagonal \(-11/840\), threshold shift \(-71/840\) and curvature \(1/63\), all at order \(J^2\). No consequential discrepancy surfaced in the physical band or its perturbation theory. The fixed spatial spacing limitation remains explicit.

## Conditional channel, review_channel

Reviewed packet `0ed5a36536646d6ccea5e4a014bf7162162d46f2f825ac18f71f14ea23477ea0`. `stack+ review verify --current` reported verified integrity and no stale files. I read `REQUIREMENTS.md`, `investigations/gauge-channel.md`, `checks/gauge_channel.py` and `evidence/tests/gauge_channel.log`.

**Medium — qualify the reduced-precision extension.** At lines 655–664, “Every preceding estimate holds” cannot literally include (1) or (20) with their original probabilities. For fixed \(s\) and \(M=o(\beta)\), all \(M\) draws can hit one chosen category with probability at least \([2(4D+1)]^{-M}\), uniformly in the link. This forces a failed fit since every other category has probability bounded below. The original fixed-\(s\) bound decays exponentially in \(\beta\). Replace its exponent \(\beta/s^{14}\) by \(\Phi=c_s^2\min(\beta/s^4,\tau)\) in both estimates. The interior weighted row bound becomes \(C\beta s^4c_s^{-5}\), polynomial under the stated assumptions, so (35) still supports absorption. The original precision in Theorems 7–8 is unaffected.

**Low — clarify two statements.** Line 139 should identify \(g\) as the actual temporal transporter when conditioning on Wilson links. Only the common frame \(k\) is freshly Haar. Lines 145–147 support this interpretation. Theorem 2 also needs \(\dim G>0\) under the broad compact-connected hypothesis at line 5. The trivial group has no centered linear witness.

**Independent checks.** I derived the buffered curl coercivity, conditional replica swap invariance, shell powers \(s^{39}\log^5(2\beta)\) and \(s^{41}\log^4(2\beta)\), and terminal-label deletion bound. Inline checks passed 600 signed many-body examples with the target revealed last. Across 36 lattice shapes the direct Fourier sum in (30) agreed within \(4.5\times10^{-16}\). For a local kernel with \(P\) Wilson factors, pointwise Taylor downweighting gives uniform conditional variation at most \(P2^{-(K_0+1)}\), even for rare marks.

I found no further material defect in the stated finite-regulator arguments or abelian adversary. I inspected the supplied log without rerunning its script. External inputs and formal proofs were outside scope. Equation (36) still leaves transmission between different collars unresolved, so the simple-group gap remains open.

## Crossover, review_cross

**Packet** `fe8f1cf09f9b8a219d680ca49eb5bbd2a0eaffe046111d6d8a6a45d61cd5c4d4` verified current, with no stale entries.

**Files read** — `REQUIREMENTS.md`, `investigations/crossover.md`, `checks/crossover.py`, `evidence/tests/crossover.log`.

**Severity and decision** — No blocking contradiction found in the crossover constants or ranges conditional on the stated source estimates. Keep §§13–19 provisional. The finite checks leave the strongest conditional comparison untested.

**Lower bound, §§10–12.** I checked the powers in (35), fixed starting orientation in (36), the Gaussian diagonal integral \((1-\mu)^{-d}\), and the opposite-event bound obtained by taking the \(2/m_t\) power in (41). The bad-box cost dominates the lost bin weights at fixed template size. The resulting spatial count gives \(d\pi^2/45\) for shrinking \(t\) with \(t/a_N\to\infty\). Equation (21) transfers this coefficient under the stated fixed-time pressure control.

**Upper bound, §§14–19.** The repair count in (48) has exponent \(1+3(5/4)-27/4=-2\). The summation in §15 charges the signed-cover volume error once. In §16 the packed parent requires a lower conditional integral before the interval exchange and an upper one afterward. The directions in (57) agree. I found no loss of the volume factor on taking roots. The terminal mesh inequalities, cancellation of the bulk curl determinant, and rounding down in §19 give the stated coefficient.

**Moderate verification gap, §§16–17.** The sharper uniform Hessian bounds (55), the schedule margin \(J_i+1=o(a_{i-1}/a_i)\), and divisibility \(4a_k\mid P\) deserve explicit source-level verification for both histories. The ratio range in §3 alone establishes neither margin nor divisibility. Check these against the actual history definitions and supply the coercivity derivation with uniform constants. The recorded reconnection test checks arithmetic, leaving (54) for the interacting conditional measure unresolved by computation.

**Independent checks.** Numerical radial integration reproduced \(\pi^2/45\) and \(\pi^2/24\) per color within \(2\times10^{-13}\). Row and column redistribution passed 61,236 period pairs with minimum segment \(0.30s\). I inspected the supplied checker and log without rerunning them. No external sources, Lean verification or project edits. These ultraviolet results do not establish a physical mass gap.

## Stress tensor, review_stress

Packet `9e74df15b7c3c6bed401d43a0b593919eb18638c197a1f39a9910f749084b46a` passed `stack+ review verify --current` with no stale files. I read `REQUIREMENTS.md`, `investigations/stress-flow.md`, `checks/stress_flow.py` and `evidence/tests/stress_flow.log`.

**No consequential failure found conditional on the stated inputs.** I independently checked the reflection exponents in (7), the strict power savings in (19), and both shell comparisons in (20). The script and log support arithmetic and source identity only.

- **§§2–3.** Rotations mixing space and time occur in Euclidean correlation tests before reflection. The real-time products use a spacelike margin \(|t|<r\), and the continuation with relative Euclidean time \(u\) leaves outer padding \(h-u/2\). This supports the identification on finite energy cuts. The smoothed commutant argument avoids requiring arbitrary bounded commutants to preserve the smooth-energy domain.
- **§§4–5.** The quantitative criteria follow given (21). The actual center lag is \(T+2h\). The near-collision analytic transfer uses auxiliary padding and compares paddings only on bounded energy windows. Dyadic exceptional intervals have summable lengths to every positive power, supporting the Hausdorff-dimension claim. The measure-class conclusion (31) gives inclusion for the shear and equivalence among almost all pairs. It does not identify their spectral threshold numerically with the physical mass.
- **§8.** A periodic saving yields an almost-every-phase conclusion. It gives neither a uniform gap nor a guarantee for a specified character of measure zero.

**Unresolved and decisive for the full goal.** The packet supplies no dynamical large-time saving in (24) or (25). Establishing either for the intended phase would give \(m>0\), with finiteness from the nonzero centered shear. Taking the matrix-test parameter \(r=e^{-hm}\) then gives the nonnegative spectral multiplier \((1-e^{-hE})(r-e^{-hE})\) on the entire physical spectrum. I could not independently verify the external attachment, matching, local probability, and charge inputs, especially (6) and (21), from the permitted packet. No Lean build was performed.

## Multiscale probes, check_probes

**Major, repairable.** `paper/probes.tex` lines 388, 649–676, 735–738 and 811–816. Section 3 permits complex weights. The proof assumes real unmarked weights and orders the short sum \(g_C\). Positivity of the complete sum does not imply reality after truncation. With slack in the incident budget, add a tiny imaginary short forced term for a realizable isolated flag inventory. Compensate for every complete flag inventory and name subset by a full-torus forced term cancelling the new contribution times all compatible old forced completions. Regular terms multiply both contributions. There are finitely many inventories, so the perturbation can fit arbitrarily small slack. Complete coefficients do not change, but the isolated short sum acquires an imaginary part. Use \(|g_C|\) in the lower bound, exceptional event, stopping rule and denominator cutoff. Retain \(g_C\) in the actual quotient. The repair comparison proves the modulus bound.

**Moderate.** Lines 337–340, 664–675, 749–796. A density identity interpreted almost everywhere does not justify evaluating the noise likelihood at an arbitrarily selected filling. Specify the canonical noise-mixture density and pointwise expansion identity, or state the bounds almost surely and choose regular completions by Fubini from the positive-volume balls already used in Section 6. Explicitly condition the final independent noise on the input and previous draws as well as the predictions.

**Scope.** Lines 515–517, 877–894. Carry the compact nonabelian simple Lie-algebra restriction into the replacement theorem. Covariance of the observation construction carries transformed input marks to transformed outputs. Covariance of a prescribed family of representatives requires that same transformation rule for the representatives.

With those clarifications, I found no further obstruction in Sections 3–7. The gauge lift and rim extension, separated short supports, common-draw likelihood comparison, reverse Markov stopping argument, tail exponents and shrinking-radius clipping estimates are consistent. This establishes no physical four-slice estimate.

Verified current packet `a290c74fe07718239dc1d0227553978a5312b0de20a919ee339fd9da6b5f6beb`. Read `REQUIREMENTS.md`, `paper/probes.tex`, `checks/probes.py`, `evidence/tests/probes.log`. Independent mathematical review only. The logged finite examples do not test the complex truncation issue. No builds, external source verification or edits.

## Finite windows, check_window

Packet `a290c74fe07718239dc1d0227553978a5312b0de20a919ee339fd9da6b5f6beb` verified current with no stale entries. Read `REQUIREMENTS.md`, the requested sections of `paper/probes.tex`, `checks/probes.py`, `evidence/tests/probes.log`, and relevant passages of `paper/advance.tex` and `investigations/bootstrap.md`.

**Medium, repairable — §§2 and 9, fixed-lag convergence.** The replacement estimate does not establish an ordinary inner cutoff limit for the new mark at fixed period. An error \( (-1)^N e^{-b_j^2/3}\) satisfies the comparison bound and can destroy that limit. State the corollary and application using
\[
\lim_{P\to\infty}\limsup_{N\to\infty}
|C_{l,P,N}-C_l^\infty|=0
\]
for every fixed \(l\). This follows directly by comparison with the original readings. Apply the divided-power inequality using inner upper limits, then take the period limit. The argument for vanishing \(E_j^\infty\) works unchanged. This resolves the issue without extra reconstruction assumptions.

**Low, scope — §1 theorem and §§5, 8–10.** Carry the compact nonabelian simple Lie algebra restriction into the theorem and explicitly require the expansion for actual translated and reflected conjugate cylinders of the same word. The later sections use these conventions. Covariance of the history alone would not identify independently chosen representatives.

**No counterexample to the finite criterion.** The translated left cut is \(t_j-P/2+(n-j)d_P=-b\), so the newest error indeed has weight one. Moving the opposite cut inward gives \(D_n\le u_n\). Growing thermal transitions have positive squared matrix-element weights, potentially negative first differences, and nonnegative second differences. Convexity bounds the negative tail by \(M^2/(L-n-1)\). The root argument survives this term and subexponential probe growth.

With the stated reconstruction, continuity and full support transfer spectral exclusion to each phase, including any single supported physical representation. Density then gives the full matrix sign. A finite positive threshold requires a nonconstant orbit. No vacuum uniqueness, full construction, or four-slice estimate follows from the finite tests. The manuscript correctly leaves the dynamical estimate open. I inspected the test code and recorded results without rerunning them or auditing the underlying construction.

## Ordered conditional correlations

Fresh reader review_angles, using the Stack+ packet below. The following is the returned review.

**Packet** `fbbfbc94a553b7b5684ad557601c22ed8dd86aa5afb470a3d6995d508aacad2b` verified current with no stale members. I read `REQUIREMENTS.md`, `paper/angles.tex` and `checks/angles.py`.

**Verdict.** No consequential mathematical divergence found in §§1–3 or 5. The prescribed prefix bounds determine the sharp finite maximal correlation. The two spatial orders have the stated distinct limits. The Gaussian example shows why vanishing individual coefficients can coexist with gapless local correlations.

- **§§1–2, lines 120–375.** The projection identity gives both squared inequalities with error \(2\epsilon\). The Gaussian swaps run through increasing \(j\), decreasing \(i\). Solving their signed coefficient equations for \(a,d\) reverses horizontal propagation, giving decreasing \(j\) and decreasing \(i\) in the boost product. This yields the claimed \(L\xi,K\xi\). Positivity and diagonal entries at least one justify adding squared error budgets at the original coordinates.
- **§3, lines 455–524.** Reversing both lists and interchanging them after transposition preserves \(y-x\), validating the column bound. The fixed-point rotation sends \((a_k,d_{k-1})\) to \((a_{k+1},d_k)\). The interior truncation takes \(N\to\infty\) before increasing iteration depth. Monotonicity covers saturation.
- **§5, lines 723–872.** Direct mode inversion gives both bridge formulas and the full-circle multiplier. Uniform diagonal control bounds the variance lost to additional conditioning. The conditional sign tests force \(\Delta_p\to1-p\). The local Fourier limit retains positive spectral weight arbitrarily near zero.

**Low severity clarification, lines 852–866.** Specify periodizing \(g\) or using centered representatives containing its support for large \(P\). Sampling only \([0,P)^3\) makes a nonzero \(g\) supported in \((-2,-1)^3\) vanish identically despite a positive limiting integral. Either convention above resolves this ambiguity.

I reviewed the mathematics and inspected the check source without running it. Section 4, external references and formal verification were outside scope. No edits made.

## Finite records, patch comparison and the third strip

Fresh reader review_collars, using the Stack+ packet below. The following is the returned review.

Packet `5e05e7daf893ca43c69a58d8d1af0ea0c45c06b016b6ba038433de998db44c9a` passed `stack+ review verify --current`. I read `REQUIREMENTS.md`, all of `paper/collars.tex`, `paper/angles.tex` §4 and its §2 stability statement, and relevant passages of `paper/probes.tex` §§2–5 and 7–9. I treated the history and probability results as inputs. I made no edits.

**Verdict.** I found no consequential failure of the conditional implications. The two distinct reflection cuts bound \(C_n-C_{n+1}\) without requiring positivity of the blocked law. In the patch argument, translations preserve the legal component on safe fields, so the kernel contribution cancels up to the stated exceptional-set error. Fixed-period support and relative density comparison protect the rare boundary tests.

**Minor proof detail, `angles.tex` §4, lines 644–654.** The cited stability lemma in `collars.tex` §2 is stated for \(p<1/2\), while this application needs \(p<1\). Its numerical proof gives at most 49 near \(p=1\) using the original crude bounds. The claimed 48 holds. For independent copies, \(\operatorname{Var} f=\mathbb E[(f-f')^2]/2\), so for \(|f|\le1\) its total variation constant is 4. Keeping 6 for covariance gives \(2(12+4+4)+1=41\). Recording this estimate resolves the mismatch.

**Blocking for the research goal.** `collars.tex` §§1, 5–6 and `angles.tex` §4 still require their infrared inequalities from the interacting laws. `probes.tex` §8 assumes fixed-lag matching, dense words and continuity across supported phases. An independent massless tensor factor leaves the strip laws and vacuum-factor word readings unchanged while defeating totality. The stated density assumption excludes this example. Resolution requires establishing the infrared estimate and reconstruction inputs together on the same trajectory.

The limits are in the required order. At fixed period only finitely many tables enter. Their errors vanish along the chosen finest-index sequence before the growing-period estimate takes roots. Finite-cutoff second differences retain transfer ratios above one. Log convexity then passes the moving bound to fixed lags, where matching applies. I did not verify external constructions, run scripts or replay Lean.


## Boundary responses and finite integration

Fresh reader review_cuts, using a Stack+ packet and a separate context. The following is the returned review.

Packet `a1061efb46511d803c4fe9327c133242df056402be6f2f1a13c939a7b6bf86b5` verified current. I read `REQUIREMENTS.md`, `paper/cuts.tex` and selected passages of `paper/probes.tex`, `paper/angles.tex`, `paper/collars.tex` and `investigations/pressure.md`.

**No material divergence found in the conditional reduction.** Its goal is to convert a uniform exceptional-tail estimate on selected three-strip laws into spectral exclusion in every supported phase. The infrared estimate and common physical reconstruction remain open.

**Low severity, proof clarification.** `cuts.tex` 813–829 uses gauge invariance of the joint predicted matrices before the last noise. `probes.tex` 334–348 explicitly gives covariance of the chain and locality of predictions. The intermediate invariance follows even if only the output law is known invariant. For the difference \(\xi\) of the predicted law and its gauge transform, equality of output densities implies
\[
0=\iint e^{(\beta/q)\langle v,Q\rangle_{\mathbb R}}\,d\xi(v)d\xi(Q)
=\sum_{k\ge0}\frac{(\beta/q)^k}{k!}
\left\|\int Q^{\otimes k}d\xi(Q)\right\|^2 .
\]
Concatenate real matrix coordinates over all measured links. Positive \(\beta\) forces equality of polynomial moments, hence equality of laws on the compact support. An explicit covariance hypothesis on the predictions or this calculation resolves the issue. The rooted forest Haar change itself is valid.

**Checks.** At 178–294 the outside strips each lie \(d_P\) beyond the middle planes, and both progressions give displacement \(-P/2+(n-i)d_P\). Their errors total at most \((64n+16)M^2\delta\). At 362–502 positive mixing controls denominators uniformly even at rare prefixes. At 514–717 the half-log ratio gives exactly \(\tanh A\), and the layer allocation minimizes the stated excess. At 743–872 the chain rule gives \(4I(X:Y\mid D)\), then product domination gives \(8\log Z_\sigma\). The \(V^3 2^{-l}\) cost is consistent. At 937–1119 both schedules yield \(\log M=o(n)\), \(n=o(R)\), and the exponent divides by \(2d\) as required.

I treated cited results as inputs. I did not independently establish the additive-action truncation, pressure estimate or reconstruction. No edits.

## Thermal interpolation and increasing lists

The two fresh readers used the same Stack+ snapshot. The following are their returns.

### review_complex

Packet `7dd5ad0c19739e4f5102d0bd037d03b90eb8804a27b77c543a6a283402eb4b09` verified current. I read `REQUIREMENTS.md`, `paper/complex.tex`, `checks/complex.py` and `tmp/complex-check.log`.

**Verdict — conditional pass.** No consequential defect found in the stated interpolation theorem, binomial obstruction or spectral extraction.

**Low severity — make the spacing convention explicit in §2.** The crude lemma needs the theorem’s \(0<\delta\le1\) convention. Read independently with unrestricted \(\delta\), it fails. Take a one-dimensional \(H=0\), \(A_P=\exp(\exp\sqrt{\log(2+\log P)})\). Every real word satisfies the grid hypothesis, yet \(m=1,\delta=P\) makes the crude bound constant while \(\log F\) diverges. A standing convention before the lemmas resolves this. All actual uses respect it.

**Discriminating checks**

- With padding \(v/2\) on both sides, the Schatten exponents contribute \(mv/P+\sum_i(\Re z_i-v)/P=1\), cancelling exactly one \(Z_P\). Heat remaining on every gap gives locally uniform holomorphic truncations.
- The second real interpolation legitimately cuts away the only varying complex gap. Its children have at most \(2m\) factors and interior widths in \([\delta/2,2R]\). Both polynomial choices of degree dominate the logarithmic error costs.
- On horizontal edges \(2PS'/\kappa=32mS^2e^{4V}/\kappa\). For \(X\ge D\), the induction increment is at least \(2Da/(1+\sqrt2)\), sufficient for the harmonic majorant.
- Two real cross entries cost at most \(4^{-P}\). The imaginary shifts give log trace \(L_P-3+O(P^{-1})\), despite a unit spectral gap.
- At fixed \(P\), padding \(v<\delta/4\) leaves enough heat for the stated \(e^{-\delta E/4}\operatorname{Tr}e^{-\delta H_N/4}\) tail. Choosing each band’s grid before taking the cutoff limit avoids requiring a uniform cutoff estimate at arbitrarily high energy.

I treated §5 and the fixed-period heat-trace estimate as inputs. The packet’s finite checks support selected identities. I did not rerun them or verify upstream proofs. The physical representation and dynamical matrix sign remain open.

### review_stopping

Packet `7dd5ad0c19739e4f5102d0bd037d03b90eb8804a27b77c543a6a283402eb4b09` verified current. I read `REQUIREMENTS.md`, `paper/complex.tex` lines 1–159 and 459–851, and `paper/probes.tex` lines 309–879 and 1046–1282.

**Verdict.** The growing-list estimate follows conditionally after a small repair to the chessboard proof. I found no further consequential divergence.

**Moderate — insufficient cell margins.** `complex.tex` lines 705–707 and `probes.tex` lines 477–493 infer \((h_i+2)/L_{i-1}\to0\) from \(h_i/L_{i-1}\to0\). The stated numerical hypotheses allow \(L_i=3,\ h_i=0\), so a cell three steps wide cannot provide the required four-step margin. This tests the inference, without providing a counterexample to the theorem. The cited schedule in `probes.tex` lines 1091–1105 gives \(L_{i-1}\to\infty\), resolving the issue for that application. To retain the abstract hypotheses, tile at \(a_{i-d}\) for sufficiently large fixed \(d\). The width in level-\(i\) steps lies between \(3^d\) and \((C\log b_i)^d\). The excluded fraction can then be made less than half, the width remains negligible against \(q_i\), and the volume cost stays \(H_i^{o(1)}\). Selected levels are sufficiently far apart for the seams to remain aligned.

**Dependence checks.** The first grid tiling isolates distinct centers. Each later chessboard root cancels the number of preceding reflected copies. Simultaneous repairs remove all targeted flags while preserving unaffected short sums. Conditioning pays the likelihood cost for the union of changed prediction neighborhoods. The common subset expansion permits peeling random sublists through the Markov tower. The geometric mean bound on three causes remains valid under complete dependence, and one global failure at the largest assigned scale pays the stated aggregate cost.

I treated the upstream uniform marked expansion and history as conditional inputs. I did not replay the upstream construction or inspect numerical checks. This review establishes no physical mass gap. No files changed.

## Thermal volume exponent

The initial review_cooling reading was interrupted before a return was recorded. It is incomplete. A fresh reader, cooling_new, received the same verified packet. The following is the return.

**Decision — accept the conditional volume exponent criterion.** I found no consequential mathematical divergence. The Yang–Mills construction and dynamical estimate remain open.

Packet `985a1d6cb886d49660919d015ec62628458870cb097c93dd8cab55de6b99389c` verified current with no stale members. I read the manifest, `REQUIREMENTS.md`, `paper/cooling.tex`, `paper/complex.tex`, `checks/cooling.py`, and `tmp/cool-check.log`.

- **Sections 2–3.** The polynomial minorant stays nonpositive on negative transfers after exponentiation. Full support and continuity transfer one phase’s signal to the average. Smearing and successive truncation cost \(\exp(O((1+L)^5))=P^{o(1)}\) for fixed word length. The common invariant domain is essential.
- **Sections 4–5.** With \(W\ge P^{-o(1)}\), the false-positive ratio \(q_0/(p q_1)\) is \(O((e^{-Pa'/2}+P^{-J})^2p^{-1}W^{-4})=o(1)\). Retaining the initial Gibbs entropy gives precisely \(D_P(t)\). The binary error retains \(p q_1\), so each site contributes at least a constant times \(ptW^3\). Independent arithmetic reproduced the 60 rare-response inequalities and the coherent information/Holevo pair \(0.000154769<0.000540681\).
- **Locality and sharpness.** The differentiated cutoff kernel keeps the energy increment in the enlarged algebra. The stride fits order \(P^3/(\log P)^6\) commuting sites. The massive free example gives the stated Gaussian prefactor and exponent \(3-cm\). Its Weyl operator has positive limiting one-particle weight near \(m\).

**Low severity, evidence reproducibility.** `checks/cooling.py`, function `wilson()`, loads `checks/prediction.py` via `runpy`. The manifest omits it. The recorded Wilson figures cannot be independently replayed from this packet alone. Including that dependency and reproducing the four costs would resolve this.

**Low severity, document identification.** `paper/cooling.tex` sets `pdftitle` to the companion paper’s title. A rendered PDF whose metadata matches the volume exponent title would resolve this.

I treated Wilson analytic continuation, finite-period commutation, matching, and phase identification as conditional inputs. The review does not establish those inputs or the power saving in Section 6. No edits made.

## Locality after one observation

The reviewer review_pinning used a fresh context with the verified snapshot and the stated limit of ten calls or eighty minutes. The following is the return.

Packet `0e1f173ad858908137143c450c642f2937a2af1bbbca63d8c6d693b8788732b5` verified current with no stale entries. I read `REQUIREMENTS.md`, `paper/pinning.tex`, `checks/pinning.py`, `tmp/pin-check.log`, `tmp/Repair.lean`, `tmp/november/lean/YM/RG/Patch.lean` and selected definitions and proofs in `tmp/november/lean/YM/RG/Block.lean`. I inspected the supplied check results without rerunning them.

**One-observation verdict.** I found no consequential mathematical error in the stated finite-volume Wilson result. At sufficiently large inverse coupling and periods, the omitted coordinates have exponentially small mean conditional dependence, even maximizing over subsets pinned at the same original sample. Arbitrary exterior completions and a common test-site tilt cost an additional factor proportional to \(2+\beta\).

The following attempted objections survived scrutiny.

- The rooted trees leave exactly one crossing per straight coarse path. The replacement’s \(2r,3r,4r,5r,6r\) margins keep the old energy charged for unchanged exterior links outside the inner set. Local cube rotations preserve tangent norms without requiring rotation-invariant chart boxes (lines 136–153, 364–412, 624–676).
- Conditioning on all test coordinates cancels the common weight, including a tilt supported on a rare event. The resulting extra costs stay within logarithmic end strips. The common exception set controls every sampled pin subset before expectation (549–579, 866–891).
- Site exchanges preserve the union of irregularities. The ordered exterior cannot affect free integrals directly. Even shell factors and joining the entire test set preserve component reversal despite zeros of the common weight (583–622, 755–845).

**Medium, application dependency.** Lines 247–305 assume the supplied kernel’s branch conditions. `Patch.lean` 175–179 requires both global branch uniqueness statements and nonempty eligible axial tags. `Block.lean` 118–131 uses that hypothesis for normalization. Near-identity regularity alone cannot certify those conditions. An instantiated proof for the chosen cutoffs would settle applicability to that particular kernel. Straight observations remain covered.

**Critical for the physical target, explicitly acknowledged.** Lines 1004–1058 leave the observed field uncontrolled. The Gaussian check gives posterior correlation ratio 0.2087122 while the original reaches 0.99997. Resolution requires physical-limit dynamics controlling the retained correlations and giving the required common matrix sign on a dense physical span. The finite-sum Lean lemmas certify only part of the replacement argument.

## Central cochains, occupation bounds and common repairs

The reviewer test_carriers received the verified snapshot in a fresh context with limits of eleven calls and one hundred minutes. The following is the return.

Packet `1f95910b1efc7003b3aad52ba3cb6d099525acbefe848b809af174c8a9a9798d` verified current with no stale files.

**Verdict.** No consequential failure found in the central-cochain argument under its stated hypotheses. One minor clarification would make the proof easier to audit.

**Low severity — witness coverage.** In `paper/lifts.tex` lines 361–370 and 405–407, a contributing fine three-cell can lie deep inside a subdivided coarse three-cell, away from its two-dimensional boundary and narrow predictor patches. The listed witnesses do not explicitly cover those interiors. The permitted margin can fix this. Specify that every coarse cube incident to a coarse three-cell is marked whenever any fine face of its subdividing three-cells exceeds the fine threshold. This costs \(O(L_j^4)\) possible witnesses per cube, absorbed by the existing estimate. The discriminating case is a bad fine face in the middle of a coarse three-cell with straight-path prediction.

**Checks that survived challenge.** Compactness and finite central kernel suffice for the local lifting argument. The proof assumes connected \(G\) and does not establish a disconnected extension. I independently tested an SO(3) field with quaternion lifts \(i,j\) on two wrapping seams of a \(12^4\) torus. Every projected face was flat, the central coboundary vanished, and the nonzero mod-two flux survived subdivision summation to \(4^4\). The repair needs closedness globally and exactness only on the relevant cell boundaries, so this example causes no obstruction.

At mergers, the small-component rule uses the net current, while large components preserve original labels individually. Cancellation therefore cannot create a surviving label without a large terminal ancestor. The counting argument keeps witnesses disjoint within a level and uses marginal bounds across levels. Conditional reference histories retain their original unconditional marginals. Fixing both references before assigning readings makes the same marked geometry valid for each exchange. Local lift changes on large faces are absorbed inside that geometry.

**Scope.** I inspected `REQUIREMENTS.md`, `paper/lifts.tex`, `checks/lifts.py`, its recorded log, and relevant passages in `pressure.md` lines 30–81, `pinning.tex` lines 90–165 and 231–364, and `probes.tex` lines 423–629 and 1046–1171. The recorded examples do not verify stochastic domination. Exponential conditional separation leaves the initial positive physical rate, continuum matching, vacuum simplicity and nontrivial positive spectrum open.

## Signed interaction, conditional law and refinement of the rate

The reviewer test_interchange received the same verified snapshot in another fresh context with limits of twelve calls and one hundred minutes. The following is the return.

**Packet** `1f95910b1efc7003b3aad52ba3cb6d099525acbefe848b809af174c8a9a9798d` passed `verify --current` with no stale files. I read `REQUIREMENTS.md`, `paper/lifts.tex`, selected passages of `paper/pinning.tex` and `investigations/pressure.md`, `checks/lifts.py`, and `tmp/lifts-check.log`.

**Verdict.** Assuming §4 and the stated analytic inputs, I found no consequential failure in §§5–10. The intended result is averaged conditional separation followed by propagation of an independently supplied rate.

- **Reference and exchange** (`lifts.tex` 669–708, 732–770, 1049–1082, 1232–1247). Each reference has the original marginal after averaging. Its failure costs at most ε per draw. Conditioning on the *union* of irregularities preserves the allowed site exchanges. The common reading assignment has an order-independent product of posterior normalizers. The disconnected flip therefore preserves the target and cancels the indicator difference. A uniform bound for every fixed reading would require additional evidence.
- **Signed comparison** (897–1040). Positivity survives partial repairs. Exact inventories force incidence with their supplying components. The connected contributions missing an endpoint cancel, with both copies exchanged if needed. The two extra components in the walk account for indirect repair reads. The weighted deletion estimate controls both ratios, which is crucial under cancellation.
- **Two expansions** (1084–1103, 1150–1230, 1254–1274). The first retains the expanded density. The second conditions after free integration. The Neumann criterion in `pinning.tex` 692–731 holds since the weighted row error is bounded while curvature grows. Hölder combines marginal bounds. As an independent check, a binary two-copy example with one free spin reproduced all eight orderings exactly and gave flip-invariant disconnected weights.
- **Rate propagation** (1299–1465). Smooth final draws justify finite conditioning through the ordered limits. Reflection positivity upgrades the liminf to ratio bounds. The square of consecutive shifts has nonnegative summands, preserving the physical rate.

**Blocking for the physical problem** (1467–1544). No initial common rate, common renormalized matching on a total span, simple vacuum, or nonzero positive-energy sector is established. Resolution requires those observations in the same representation. The logged gapless ratios approaching one illustrate why finite tests cannot supply the first rate. The conditional theorem accurately leaves this open.

## Fixed-lattice test and renormalized words

The first dispatch, check_words, failed during workspace routing and is incomplete. words_reader received a fresh reading context and the same verified snapshot with an eleven-call and ninety-five-minute limit. The following is the return.

Packet `46ed2e7a43f2c92bf666411348cd735f93541a60f3d33b92b8fbcb9ccb72efcc` verified current with no stale files. I read `REQUIREMENTS.md`, `paper/words.tex` and `checks/words.py` in full, plus relevant sections of `paper/lifts.tex` and `paper/probes.tex`. I did not run the checks or inspect Lean.

**Claim.** Given the quantitative histories, simultaneous marked expansions and common physical reconstruction, exponential decay of reflected polynomial differences at one fixed lattice excludes physical energies in \((0,m)\) in every supported phase. A stationary contracting update with controlled backward dependence suffices for that decay.

**Medium — ambiguous coupling, `words.tex` 116–119, 437–443, 790–801.** “Keep that coupling” could prescribe \(\beta_N\) for every observation noise. `lifts.tex` 153–158 and `probes.tex` 342–346 use \(\beta_{i+1}\) at transition \(i+1\to i\). At fixed \(i\), \(\beta_N\) diverges, invalidating the stated uniform noise bounds. Resolve by specifying that the original Wilson sample is retained and each transition uses the history’s own bounded level coefficient.

**Low — citation needs a comparison, `words.tex` 293–305.** `probes.tex` 368 and 684–688 use a general action cost \(b^{1+o(1)}\) per link, while `lifts.tex` 572–573 allows \(b^{3/2}\). The weaker bound suffices. With \(R=\lceil b^6\rceil\), the deletion cost \(O(b^{3/2}q^4R^4)=O(b^{5/2}R^4)\) still lies below \(R^{11/2}\). State this substitution and that `words.tex` 200–203 directly supplies the chessboard density estimate.

I found no blocking defect in the conditional implication. Independent witness draws preserve the stopped martingale. The projection recursion carries prior error with coefficient one, and each repeated error incurs at most a linear level count times the moment bound. Fixed finite-set ratios use common subsequences before exhaustion. Conditioning the backward path estimate on the output permits iteration, and disjoint fresh inputs give the product of predictions. The \(2n\)-step displacement yields the stated \(2a_rm_r\) threshold.

The Wilson update or decay estimate, common physical construction, vacuum simplicity and positive-energy content remain open. The finite Ising checks cannot supply them.

## Gauge components and volume errors

The initial dispatches critique_components and critique_phase were interrupted before a return was recorded and are incomplete. Two fresh contexts received the same verified packet. The following is the return from components_geometry, with a limit of eleven calls and eighty minutes.

Packet `501f6e1047bb4d9a25492d4cfed7df88c0f966ba06f714aab443f45c94868da8` verified current with no stale files. I read `REQUIREMENTS.md`, `paper/components.tex`, `paper/lifts.tex` lines 85–320, 349–416, 558–1545, and `paper/words.tex` lines 91–886, 1050–1095. No edits.

**Claim.** For a compact matrix group with nonabelian simple Lie algebra, sparse modifications of auxiliary data suffice for conditional separation and transfer of an assumed fixed-lattice rate through the ordered limits. I found no blocking flaw in the geometric extension.

**Low severity — error powers.** `components.tex` 563–569 checks the terminal error \(\epsilon\) multiplied by a growing factor. `words.tex` 697–711, 742–745 and 779–796 actually need its square and fourth roots. The stronger check succeeds. At fixed \(P\), even \(N^2e^{2b_N\sqrt{H_N}}\epsilon^{1/4}\) tends to zero because its logarithm is bounded above by \(O_P(\log N+b_N\sqrt{H_N})-c b_N^4\sqrt{H_N}/4\). Displaying this bound resolves the omission.

**Low severity — stopping rule.** `words.tex` 573–580 samples a witness at each level before \(N\). `components.tex` 258–274 supplies witnesses only through \(m\). Explicitly continue without testing after \(m\) and stop at \(N\) if necessary. Every selected level for the tail bound is at most \(3N/4\le m\), and the cutoff bound still covers the terminal value.

**Challenges that survived.** With conjugation acting by inversion on the \(\mathbb Z_3\) kernel of \(\mathrm{SU}(3)\to\mathrm{PSU}(3)\), changing cell frames applies one common automorphism to the central sum. Shared projected links remain fixed during separate fillings (`components.tex` 165–225, 458–515). Merging hulls cannot reach the forbidden size without connecting their original witnesses. Restoring a small clean component preserves every shared edge and face (328–355, 394–409). Independent conditional references preserve the averaged failure cost under exchanges (529–549, `lifts.tex` 675–714).

**Scope.** The intermediate-level localization in `words.tex` 298–317 remains an imported input. Its cited proof is outside this packet. Neither the geometry nor the ordered limits supply the missing positive infrared rate.

## Phase vectors and the spectral measure of the stress trace

The following is the return from components_continuum, with a limit of thirteen calls and eighty-five minutes.

Packet `501f6e1047bb4d9a25492d4cfed7df88c0f966ba06f714aab443f45c94868da8` verified current with no stale files. I read `REQUIREMENTS.md`, `paper/components.tex` with emphasis on lines 587–996, all eleven pinned Lean sources, the matching sections of `words.tex` and `lifts.tex`, the Python checks and their log. I did not replay the imported Lean construction.

**No blocking mathematical divergence found in the two conditional continuum results.** The intended conclusion is a total family in each original phase Hilbert space and a uniform high-energy limit for one centered observable. A positive infrared rate remains open.

- **Low severity, scope precision.** `components.tex` 778–790 can be read as attributing convergence of marked conditional densities to `FixedPointReturns`. `FiniteVolume.lean` 33–42 and `Existence.lean` 23–26 supply ordinary insertion moments. `words.tex` 802–865 obtains conditional ratios through additional estimates and compatible subsequences. Clarify that the two limits here concern the unconditional expectations of the bare reflected products, including inserted tokens. The discriminating observation is whether the quantity contains conditioning on retained links. Such quantities require the separate argument in `words.tex`.
- **Evidence limitation, no observed sign error.** `Wightman.lean` 229–231 imports `charFun` without its definition. To close the source-level normalization check, show its defining exponential on a point mass at positive energy, giving \(e^{itE}\) without \(2\pi\). Under that convention, `components.tex` 661–771 correctly shifts tests by \(e^{-u\omega}\), reverses conjugated heights, and uses joint Schwartz convergence and cyclicity in the same space. An independent unequal-height complex-amplitude check agreed to \(5\times10^{-16}\) and rejected the opposite reflected sign.

`FieldMeasurements.lean` 19–22 gives all sufficiently small radii and all phase pairs for the fixed selected label. Compactness bounds the recentering correction. The tensor rule and Wick signs give a scalar. I independently checked 36 even tilt coefficients, the \(1536\pi\) radial integral and both stated constants. Uniformity is over characters of one refinement at fixed group. `Geometry.lean` 25–45 imposes Lie-algebra simplicity without connectedness. The threshold examples correctly show why this ultraviolet result cannot supply the missing infrared estimate.
