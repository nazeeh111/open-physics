# Independent review of Clover correlations on a calibrated Wilson family

20 December 2026 · One bounded Elephant–Goldfish reading

Packet `3bdc7e1135b3203519f90c4d1c25d72d7b634a36bd5761705ff530ee0903d43e`
Target `work/ym20/stress-towers/clover-section.tex`, SHA-256 `7223f9c21220a79942c12db3c8731cbfcba952b50bced224238bf890d82fa441`

## Intended result and verdict

The intended comparison keeps the Wilson law, its coupling, the registered fields and the extraction that defines the physical table fixed. A second polynomial section may enter a finite estimate on this run. It must recover the grade-four jet and meet the derivative bounds at the already chosen orders. One scalar independent of placement must then compare the clover with the calibrated stress in separated products. A different argument must realize the clover by an exact balanced bit and justify a test with increasingly many closely spaced lags.

**Accept the comparison at its stated hypotheses and order of limits.** I found no blocking or major mathematical divergence. I checked both directions of Lemma 2.1, the purchase of the new section, the size of the columns before symmetrizing, the full mesh argument, the conditional law, and the two spectral conclusions. The external construction, the companion's spectral inputs and the Ward theorem enter at their own hypotheses. The finite event argument also works on its own on an embedded neighborhood of a finite Wilson torus.

**The physical gap remains open.** An additional estimate at some fixed positive energy must give vanishing in Corollary 6.1. Neither the exponent eight nor the comparison error excludes any interval of positive energies. An observation sufficient to change this conclusion would be the finite nested lower limit in `clover-section.tex` L1018–1023 for some \(g,\delta>0\), or a proof of the weaker zero normalized limit there for some \(g>0\). This is an explicitly acknowledged research objective, outside the proved results.

### Findings for the owner

* **C1 · Low · Standalone archive.** L1195–1199 and PDF p. 17 locate `binary-stress.tex` in the package. `arxiv/clover-section.tar.gz` contains just `clover-section.tex`. The private audit at `audit_clover.py` L34–36 requires exactly this one member. The companion supplies the transfer lemma, polynomial theorem and hypotheses needed to interpret the claim. The adjacent `arxiv/binary-stress.tar.gz` does contain the matching file, and the review packet contains it. This only affects a reader receiving the standalone archive. A durable citation to the matching companion, or a joint distribution that actually includes it, resolves C1. The finite checker named at L1177–1183 is also separate.
* **C2 · Advisory · Stronger finite estimate available.** L724–762 justify the stated order. The first conjunct of `Run.again` also supplies a direct bound with a single cutoff threshold working for all admitted periods. The precise observation is the order of quantifiers in `Extraction/Center.lean` L21–23 and 38–40, attached to this family by `FullVolume/Cross.lean` L65–75. This permits a shorter argument for the absolute error, detailed below. No change is required for correctness. It gives no uniqueness or rate for the infinite-volume limit.

## Check of the finite comparison

### Same history and raw degree four

`Independent/ConstructionRun` L14–31 and `Nonperturbative/Continuum` L28–48 use the same choice and its specification. The latter gives `PositionsUV` on `Sequence.full` together with a final witness, almanac and core for the refinement. `FullVolume/Cross` L30–53 fixes the sections, references and factories before that refinement. `Run.again` gives `tabs`, `scrim`, `fridge` and `control` on that same family. Its second conjunct is unnecessary here. `R2I/Campaign/Accepted` L60–73 supplies both the support exponent 100 and `stoves` for the stage estimate. Source time is the last axis, relabeled 0 in the paper.

`Low.span_four` and the component and bond formulas apply to **raw** invariant labels. The radial choice \(A_b(x)=\sum_a x_a F_{ab}/2\) gives every antisymmetric curl since the zeroth curl subtracts the two first derivatives. Restricting all colors to multiples of a single unit vector gives all 21 scalar monomials of degree two in six variables. Together with the unit these are independent. The pure frame thus has one coordinate of bidegree \((0,0)\) and 21 of bidegree \((4,2)\). The spatial sign character of axis 1 allows only the \(02,12\) and \(03,13\) pairings. Interchanging 2 and 3 selects their sum.

`Euclid/Null` L74–90 and 138–147 show that real and signed projection descend. `Euclid/Stress` L31–42 and 57–70 and `Spec/Closed` L34–47 put the same real tensor on the quotient. A nonzero \(J\) therefore has the real projected lift \(\alpha\lambda\) with fixed nonzero \(\alpha\). No raw action of arbitrary orthogonal rotations on the quotient is needed. The nontriviality input used here comes from the physical hypotheses in `binary-stress.tex` L600–747. In particular a positive trace coefficient alone would not identify the momentum-density edge.

### Lemma 2.1, independently bounded both ways

For \(N\ge r\), `Source/Construction` L44–68 and `Source/Insertion` L77–114 give \(x_N=\lambda\), \(x_r=\mathcal T\lambda\) and the inverse calibration. The reciprocal bound follows immediately by iterating `Based.back`. The unrestricted `front` would allow a factor \(L_j^4\) per step.

The equality of entries in `MergeProof/Badlands` L38–50 is essential. `Scrim.costs.aim` supplies it for this factory. `Extra/SOURCE_HISTORIES/Song` L94–113 and `Replay` L32–55 then give the same intermediate maps, motion law, charge and step bound. Each \(x_j\) is on the momentum line, so the core is unchanged and `Bid.vowel` is the identity on it. The map \(B\) in `Bid/Loan` L65–69 need not preserve the line.

Here is a separate two-sided check. Put \(c=C_{j+1}\), \(K=W.K(J_{j+1})\), \(K_+=W.K(J_{j+1}+1)\), and \(e=L_j^{-3/8}(1+c)\). From the inequalities for \(B,B^{-1}\) and the charge bound,

\[
 (K^{-1}-e)\|x_{j+1}\|_1\le\|x_j\|_1
 \le(K+e)\|x_{j+1}\|_1 .
\]

`roomCost` and `Bank` in `Bid/Loan` L29–46 imply
\(1\le K\le K_+\le\sqrt c/8\) and
\(L_j^{1/8}\ge10^5K_+^6(1+c)^2\). Consequently

\[
 K e\le 10^{-15}K K_+^{-18}(1+c)^{-5}\le10^{-15}.
\]

Both the norm ratio and its inverse are at most \(K/(1-10^{-15})\). This is stronger than needed. The product is subpower because `RG/History` L97–118 gives \(\log(1+C_i)\le\log L_{i-1}/J_i^2\), \(C_i\ge1\) and \(J_i\to\infty\). The constant per step is harmless since \(N/\log(1/h)\to0\). These bounds are uniform in \(p\). A unit coefficient as small as \(L_j^{-1}\) would itself become \(L_j^3\) under `vowel`, explaining why the intermediate motion law matters.

### Lemmas 3.1–3.2 and Corollary 3.3

The 33 vertices of the incident squares contain both endpoints for each used positive edge. Reversal uses the adjoint matrix. Conjugation at the anchor, signed two-form covariance, real coefficients on real labels and the constant image supply the non-jet clauses of `Source/Local.Sound`. The link ODE starts at order \(u^2\). Each signed loop contributes \(\epsilon\delta F_{ab}\) at that order. Subtracting the adjoint doubles this skew term, and the four signed terms cancel the divisor 8 exactly. `Gauge/Colors` L64–75 identifies the trace divided by \(d_G\) with the real color pairing. Products therefore give \(u^4\) times the required bond through order four. Analyticity near zero supplies the derivatives. The comparison in `MergeProof/Canopy` L24–43 uses `Sound` and `Braze`. It does not impose the separate `pop` condition for producing the original section.

For an explicit price, use the Frobenius norm divided by \(\sqrt{d_G}\). A healthy undifferentiated clover has norm at most \(\theta\). Each direction inserts a generator of operator norm at most \(\sqrt{d_G}\theta 2^{p'}\) in one of four unitary slots. The inserted generators are constant under subsequent left derivatives. At order \(l\ge1\) the clover bound is \((4\sqrt{d_G}\theta 2^{p'})^l\). Splitting a list of \(l\) derivatives between the two factors costs at most \(2^l\). A factor receiving no derivative still gives \(\theta\), so the product keeps \(\theta^2\) even when \(l=0,1\). A valid price is \(M_0(8\sqrt{d_G}2^{p'})^k\) with \(M_0\ge1\) bounding the fixed basis expansion costs. Coincident wrapped edges do not increase the slot count.

`Family.Makes.priced` by itself tests only the actual threshold. The stronger premise really is available. `Run.b.clock`, `Reserve.Budget` L64–72, `Issue.refer` L38–45 and `Bid/Loan.RefLi.loaded` L141–145 give `Bid/Source.Credit` L63–66 for every budget of these orders, every torus and anchor. `RG/Masks` L125–166 permits threshold one and a repeated left direction. A fixed nonconstant polynomial cannot depend just on the outgoing tree at the anchor by gauge invariance. On a sufficiently large fixed torus an off-anchor link derivative is nontrivial. Connectedness and analyticity let one choose a healthy interval where its orbit is nonconstant. Norm equivalence on the fixed finite exponential span controls a nonzero frequency through every derivative order. With direction scaled by \(2^{p'}\) the price is at least \(c_0(\alpha_0 2^{p'})^k\). Thus

\[
 B_N/C_N^2\le M_0 c_0^{-2}
       \big(8\sqrt{d_G}/(\alpha_0^2 2^{p'})\big)^k\to0 .
\]

The order and power both dominate \(J_N\). `OPE/Therm/Request` L12–27 implies \(C_N=O(\log b_N)\), hence \(C_N^2\le b_N\) eventually. With support exponent 100 and fixed stencil union, `sphere` gives the last price at most a fixed multiple of \((1+C_N)^3=L_{N-1}^{o(1)}\). The positive `sliver` and \(L_{N-1}^{1/8}\) absorb this on the existing schedule.

### Proposition 4.1 and Theorem 1.1

`Canopy.Hearth` alone retains a coarse inverse bound. The sharper estimate follows by retaining the **same witnesses** in L38–44. `MergeProof/Parterre` L20–26 gives \(Z.x=e_j\), and `Figment` L34–37 gives the last-block bound on \(e_j-\mathcal T^{-1}v\) and the root bound for every admissible \(m,k\) and motion simultaneously. Choose \(w_j=\mathcal T^{-1}v\) there. The cost \(E_N\) in `Canopy` L37 and 48–54 is independent of \(p\). Its `Slow` property includes the full order, so fixing one late period row for each exponent gives subpower growth for all late \(N\). `Overlay/Prior` L23–58 allows one fixed \(k\ge r,m\) before sending \(N\) to infinity.

The average in `Rebase` L40–81 conjugates the column map on both sides. Two antilinear actions give a complex-linear map. The fixed group and frame cost a bounded factor. `Marimba` L55–69 moves each action to the cylinder, and the root triangle inequality controls the finite sum. The line scalar satisfies \(\sigma=1+O(L_{N-1}^{-1/8+o(1)})\), eventually nonzero. This rate involves the last block. The residual rate involves the entire mesh. The calibration identity is

\[
 A Y-X=\frac{\alpha}{\sigma\tau}
       \big(I_V(\lambda)-\sigma I_T(\lambda)\big),\qquad
 A=\frac{\alpha h^{-4}\theta_N^{-2}}{\sigma\tau}.
\]

For distinct fixed grid points choose \(m\) large enough that they are distinct cell centers for all sufficiently large periods. A side of \(2q+1\) fine steps with base \(-q\) has center offset \(q\) in either orientation since \(2q-q=q\). This checks the placement in `Cells/Tiling` L57–72 and `Cells/Packing` L32–49. The chessboard bound and telescoping give the desired product error.

The paper's passage to the full mesh is valid. At fixed \(p,m\) each registered root is a continuous function of one expectation at finitely many distinct centers modulo that period, with fixed transformed labels by `Source/Construction` L70–108. `PositionsUV` and `Cluster` with the empty difference list allow position ties in individual coordinates. Thus the limit on the full mesh equals the limit on the witness subsequence. The enlarged bound may start at a cutoff depending on \(p\).

For C2 one can instead take `R.again(hG).1.control` directly. For each \(m\ge\mathrm{ref}(d)\), `Wcmain` bounds the registered root by \(A a_m^{-d-\epsilon}\) eventually in \(N\) for **all** \(p\), anchors and reference labels in a fixed norm ball. Include the finitely many motions in this ball. The absolute product comparison then holds with one mesh threshold for every period large enough to separate the chosen points. This also bounds the endpoints for Proposition 6.2. The positive limiting denominator and the identified volume limit in the paper still use the chosen refinement.

For ties at the volume step, `binary-stress.tex` L561–598 uses `FullVolume/Literal.genuine` L62 and `FullVolume/Discrete.FixedBounds` L48–52 with one physical increment. They give equicontinuity on a smaller separated box uniformly across periods. Approximation by generic positions identifies the chosen table. Earlier positive centers handle negative lags in the continuum. At zero lag the nonzero limiting mass and the two-sided bound on \(A\) give \(C_Y(0)=h^{8+o(1)}\). A limit for \(A\) itself is unnecessary.

## Finite law and spectral test

**Lemma 5.1 and Theorem 1.2.** The 16 squares use eight spokes and 32 private outer links. Two further time–axis-1 squares add four links. The six incident traces exhaust the conditional Wilson weight. In directions \(A_0,B_0,[A_0,B_0]\), the leading determinant is \(\epsilon^4\det\mathrm{Gram}(A_0,B_0)\|[A_0,B_0]\|^2/32>0\). Analyticity on the connected group, Fubini and submersion charts give the required absolute continuity. The rational-threshold argument in L877–889 handles the random threshold. The tilt is constant after conditioning on \(D,Y\). Hence \(E[S\mid\text{others},D,Y]=Y/2\). A reflected orientation uses inversion of a Haar link. With disjoint neighborhoods and no shared action term the two conditional integrals factor. This proves \(1-2p_A=C_Y/4\), including the time-reflection sign. Spatial parity centers \(Y\). The bit need not itself be odd.

An independent negative control uses unit quaternions \(A=(5+12i)/13\), \(B=(3+4j)/5\) on the three specified faces \(A,B,B\). The vector \(r\) of \(R\) is a unit vector orthogonal to the coefficient of \(Y\), and \(r\cdot d=36/13\) for the vector of \(D\). Conditioning on \(Y=0\) alone leaves a uniform two-sphere and the Haar median sign \(2\mathbf1_{R\le0}-1\). Its derivative in the Wilson tilt at zero is \(-r\cdot d/2=-18/13\), with the failure persisting by continuity nearby. The paper avoids this failure by conditioning on both scalars. On the resulting circle the arcsine CDF gives precisely \(w\le\sin(\pi Y/4)\).

**Corollary 6.1.** Both transfer gaps are positive at the endpoints. The lag factor is \((\lambda_i/\lambda_j)^{s/h}\), with signed energy \(h^{-1}\log(\lambda_j/\lambda_i)\). The two endpoints control the exponential moment of its absolute value. Every fixed interior grid lag has an inner limit on a common late period range. Uniqueness and tightness then work first at fixed period and again along the period refinement. `binary-stress.tex` L404–463 controls the whole real energy axis. For example the negative tail exponent at \(|E|>1/(2h)\), \(nh\le\rho/8\), is at most \((-7/16+\log(2)/8)\rho/h<-\rho/(4h)\). This permits the squared polynomial test in the limit without applying a fixed-placement error to growing coefficients.

The positive averaged integral vanishes exactly when each supported character has no mass in \((0,g)\), by continuity and full support. Equivalence to \(M_\chi\ge g\) needs absence of a zero atom in each character being tested. With the stated vacuum and Ward hypotheses \(m_\chi\le M_\chi=M_{00}\le2m_\chi<\infty\), giving \(m_\chi\ge g/2\) upon vanishing. A positive average does not identify the selected phase. With the full physical hypotheses only in that phase, the vanishing implication there still works as stated. If any eligible edge is below \(g\), then \(Q/B(0)\) tends to a positive number and \(Q=h^{8+o(1)}\), which rules out the proposed power gain. A zero limit alone supplies no such rate.

**Proposition 6.2.** Integrating the distinguished link strictly inside the common strip gives \(D_S=D_Y/2\) for almost every boundary pair by Fubini. The residual \(Z=A Y-X\) gets a root gain on **both** endpoints of each reflected product. Thus the squared weighted amplitude norm is at most \(C_Z(4\rho)+C_Z(-4\rho)=O(h^{1/4-o(1)})\). Joint transfer and spatial diagonalization, Cauchy–Schwarz before collecting equal spectral labels, and the reverse triangle inequality give the claimed \(1/8\) variation and multiplier estimates, including the factors \(4A^2\) and \(2|A|\).

## Checks and source record

I used `stack+ review show` and its file view for `CLOVER_REVIEW.md`, the TeX target and the supplied checker. `stack+ review verify` with `--current` returned verified integrity and no stale inputs. I read the matching project copies for the source passages. The compiled 17-page PDF confirmed theorem numbers and the distribution wording. The archived TeX matched byte for byte.

| Command from the physics workspace | Observed result |
|---|---|
| `python3 -ISB work/ym20/stress-towers/audit_clover.py` | 62 citations, 46 Lean files, 61 destinations, one pinned Ward TeX/PDF pair. Digests match `clover-source-audit.txt`. |
| `python3 -ISB work/ym20/stress-towers/clover_section_check.py` | 18 faces, 44 links, determinant \(16/625\), 168 each of affine, gauge and residual tests, 14 parity tests, 14,641 conditional products, 44 calibrations and 48 weighted transfer tests passed. |
| `python3 -ISB work/ym20/clover_section_audit.py` | Independent SO(3) determinant \(64/12675\). On 25 SU(2) circles of 2,048 angular samples each the largest sign error was 0.000488272, below \(2/2048\). All 192 two-sided model stage checks and 68 direct trace comparisons passed. |

The direct trace model uses a positive semidefinite circulant transfer with spectrum \(4,2,0,2\), a real skew insertion, both lag signs and four spatial characters. It distinguishes reversing the energy ratio. The model steps test the numerical inequalities and a unit leakage failure. Neither model represents a simulated Wilson trajectory. The independent checker has SHA-256 `50429d3626b87e9a7445658b1b819a1e4337261567f6fe8924325a4966a485db`.

I read the companion `binary-stress.tex`, especially L305–463 and 506–778, and `ward-gap.tex` L86–188 at `fd7057ddc27dd5be5e161354fa854191edb8d004` for the required inputs. The Lean source root is `work/source-reading/YM/submissions/openai-20261028/submission/YM` at `319ecd5274241200b27bb5b143a59133fd670ea6`. The following lists give paths without `.lean`. I checked the cited passages and relevant definitions, and matched all 46 direct and 33 supplementary files to the pinned `SOURCES.sha256`.

**Direct sources**
`Bid/{Loan,Source}`, `Cells/{Chess,Packing,Tiling}`, `Euclid/Stress`, `Extra/SOURCE_HISTORIES/{Issue,Rebase,Replay,Reserve,Song}`, `FullVolume/{Cross,Profiles,Strings}`, `Gauge/Colors`, `Independent/ConstructionRun`, `Labels/{Basis,Jet,Reference}`, `Lattice/{Scale,Site}`, `MergeProof/{Badlands,Biscuit,Canopy,Figment,Marimba,Matter,Parterre}`, `Next/FOUNDATIONS/Primary`, `Nonperturbative/Continuum`, `OPE/Therm/Request`, `Overlay/Prior`, `PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Stage/Iris`, `Push/RELAY_DIFFERENCE/{Estimate,Rates}`, `R2I/Campaign/Accepted`, `RG/{History,Masks}`, `Source/{Construction,Insertion,Local}`, `Spec/Closed` and `UVNext/FREE_STRESS_CERTIFICATE/{Components,Couplings,Cube,Low}`.

**Supplementary source checks**
`Bid/Drops`, `Euclid/Null`, `EveryPhase/{Extension,Pack,Projection}`, `Extraction/{Center,Inherited,Integrate,LatticeFamily,Limits,Orders,Patch}`, `FullVolume/{Cohort,Discrete,Literal,Rent,Skein,Sluggish}`, `Gauge/{Casimir,Lie,MatrixGroup}`, `Independent/Core`, `Integration/ManuscriptTraceTests`, `Lattice/Faces`, `Maxwell/Exterior`, `Next/BOUNDARY/Core`, `OS/Slabs`, `Phase/Mixture`, `RG/PathActions`, `Space/Index`, `TraceExtension/{LogScaling,WilsonTrace}` and `Wilson/Law`.

This was a bounded source and mathematical review. I did not rebuild the upstream Lean development, reprove the Ward theorem, identify a unique volume limit across refinements, or verify the remaining infrared estimate. I left the packet and manuscript unchanged.
