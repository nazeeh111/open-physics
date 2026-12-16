# Review of exact finite observation laws

The Stack+ packet **c03e84a0f5bc564e1e7f68ad4339def73c806e2616f1a0e6e1151dc30b3d9933** in the block dynamics project verified without stale items. The source SHA-256 is **f3679f033d4b56ed4295260fbbb8426786ce01a71980d873eeb887b6e4edb2fa**.

**Decision.** The exact low-order joint laws, the model construction and transfer and the finite row calculation pass. A strengthening to the first unmatched site count is available below. This addresses the informativeness of finite lattice data. It does not give Yang–Mills fields or invalidate a criterion based on additional angular Ward identities.

## The process and the observations

The \(k\) old nodes allow a strictly positive small mass at \(x_*=1/2\) while keeping all old masses positive. For any bit pattern sampled in a holding interval the probability is the integral of \(x^a(1-x)^b\). The degree is the number of distinct observed sites in that interval. Conditional on the refresh coins and the entire label process, the fresh amplitudes at the beginnings of the holding intervals remain independent, because subsequent label updates ignore the amplitude. Every finite pattern meeting each interval in fewer than \(k\) distinct sites has the same conditional law as in the reset-only model. The conclusion is about joint probabilities, which is stronger than matching a few powers after applying \(J\). Repeated uses of a bit in several observations give no new bit variable.

The rank-one part of \(Q\) is positive and detailed balance follows immediately from the two rate factors. Emission is the inclusion and conditional averaging across the observed bit coordinate, so it retains positivity of the transition. Its null space cannot introduce new transfer values near one. The bond density \(K(x,y)/\mu(y)\) is symmetric and strictly positive on the stated spin alphabet. For any finite segment the normalization of the bridge is a positive entry of a finite power of the transition, up to fixed endpoint factors. This works with infinitely many spin values. The independent coordinate lines give the local specifications, including the conditional independence across separating boundaries. A reflection through a site gives the squared norm of a conditional mean. A bond reflection on a crossing line gives that mean paired through the positive transition. Reflected pairs of parallel lines are independent, and lines on the reflection plane give ordinary inner products. Products and density therefore give the full reflection positivity.

Each difference in the observable changes sign under its own axis reflection. The permutation of the direction fields is part of the coordinate symmetry. The bound \(24M\) on the total number of bit reads in the packet suffices. In fact on one fixed line in direction \(i\), each full six-component array at a site reads at most one bit. The potential \(i\)-line sites are \(x\pm e_j\), \(j\ne i\), and their projections onto the three coordinates transverse to \(i\) are all distinct. Thus **\(k>M\) is enough** for the matching on all \(M\) sites. Signs are independent of the bits with identical joint laws in both models.

The map to conditional means on the full time-zero spin slice uses the separation of the past and future by this slice. It gives an isometry after quotient and completion. Invariance of the observation subspace under the bounded self-adjoint slice transfer implies reduction. Strong convergence of the powers to the constant projection on the full space follows first on finite tensor products and then by density. In the first model the centered norm is at most \(1/2\). In the second, the sign-label eigenvectors on the chosen time line are orthogonal with squared norms \(\pi_j\), and their eigenvalues \(1-2^{-j-1}\) are in the observed spectral measure whenever the stated overlap is nonzero. This requires no claim that the eigenvectors themselves are observation functions.

## Rows

The displaced rows use different lines, so the full value is a square. A single column with its two row entries is even under time reflection. The product of \(n-1\) consecutive columns reflected across the origin with \(n+1\) forward columns, starting at time two, has expectation \(Z_n\). The two diagonal pairings give \(Z_{n-1},Z_{n+1}\). All the spin supports are strictly in the proper half-spaces. Consequently \(Z_n^2\le Z_{n-1}Z_{n+1}\) and the positive roots are nondecreasing. With displacement \(d\ge4\), one paired sign difference costs \(2\cdot2^{-d}-2^{-(d-2)}-2^{-(d+2)}=-(9/16)2^{-(d-2)}\). The time ordering of every expanded product is retained. All surviving assignments have the common sign \((-1)^n\), since each time line must occur an even number of times. A spatial-line term appears at a unique time \(4j\pm1\) and gives zero mean. The lower one-line contribution gives \((1/2)^4(1/2)(3/8)=3/256\), including the reset cost. For the first model the two-point reflection calculation at time separation \(l+4\) has exactly the displayed sign and positive limiting bit factor, giving centered norm \(1/2\).

For the packet's higher-order overlap, a refresh separating any of the \(k\) assigned bits leaves only lower-degree moment factors. These terms depend on the future refresh pattern alone and have zero pairing with the old centered sign-label function. The no-refresh term has probability \(\eta^{4(k-1)}\) from time two forward. Reversibility over the initial two steps supplies the factor \(\lambda_j^2\). This yields the overlap written in the packet. The weighted variance form for a finite truncation bounds the centered transition by \(1-2^{-N-1}\) and the last sign-label function attains it.

## Stronger exact separation at \(M+1\)

Take \(k=M+1\), now of either parity, and at times \(t_a=2+4a\) use
\[
          O=\prod_{a=0}^{k-1}\mathbf1_{\{|J_{01}(t_a e_0)|=8\}} .
\]
This is a polynomial in the observations by finite-valuedness. At each observed site the sum defining \(J_{01}\) has four summands of magnitude at most two. Its absolute value is eight precisely when all four bits are one and the four signed differences are all \(+2\) or all \(-2\). The simultaneous sign event has a common probability \(G_k>0\), independent of the bits. All required sign endpoints at the different times are distinct on each line. The transition entries are strictly positive. The spatial bits use \(2k\) distinct lines, each with mean \(\mu=\int x\,d\nu_0\). Let \(p_i\) be the all-ones probability at the \(k\) times on a single temporal line in model \(i\), with \(i=0,1\) indexing the first and second models. Independence gives
\[
       \mathbb E_i O=G_k\mu^{2k}p_i^2,\qquad
       p_1-p_0=\tfrac12\eta^{4(k-1)}\Delta_k>0.
\]
Thus the joint laws differ already on \(M+1\) sites. The overlap for the centered extremal indicator in the second model is
\[
   G_k\mu^{2k}p_1\,\frac{\pi_j}{2}\lambda_j^2
                   \eta^{4(k-1)}\Delta_k>0.
\]
The packet's argument for visible positive energies and its stretched-exponential lower bound now apply unchanged. In the sign calculation one can even take
\[
 G_k=2(3/16)^{2k+2}\big((9/64)(34/64)\big)^{k-1},
\]
since each prescribed spatial sign difference costs \(3/16\), and each of the two temporal lines has alternating specified endpoints linked by the two-step transition with entries \(3/8,5/8\).

The independent script **finite_laws_check.py**, SHA-256 **6f0db01950a0654c0e3a7ebdccb05fa79edb5b11539b2dd1eab1040b300865d4**, checked all lower bit-pattern integrals for \(k=2,\ldots,7\), 12 exact sign-label overlaps by direct pair-chain evolution, all 1,296 one-site assignments of four bits and four signed differences, and the exact extremal event separation at both parities. The finite label distribution in this test is rational, used only for the algebra of the matching and overlap.

## Check of the first-unmatched-order revision

I verified packet **5dbe5436917bb75218dd46723bcea2e51f5448d7e90466cb1ed92b49d9bee062** and current source **c5808bb7fcaffe395e0e8e36e622bc59566884d2a43175e308173c9e3183007c**. The revised matching proof uses the correct per-line count. The shared sign factor, \(2k\) independent spatial bit factors, two temporal line probabilities and no-refresh conditional mean in Section 5 all agree with the derivation and exact controls above. The use of arbitrary \(\lambda_j\in[3/4,1)\) and normalized positive \(\pi_j\) does not change the overlap. The factor \(\lambda_j^4\ge(3/4)^4\) is retained in the constant multiplying the spectral lower bound. I found no issue in this revision.
