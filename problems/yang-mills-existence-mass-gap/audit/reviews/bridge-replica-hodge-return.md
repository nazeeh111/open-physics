# Transverse replica rotations and terminal kinetic terms

Stack+ packet 6e3f12310c84094f85aa5eddd2737b56638892aebc4dd3a9917a5aa554d0c549 verified with five ancestors in work/wilson-resume. The pinned bridge-replica.md has SHA-256 fc8770945d22079265f9049cf36fe98a9ff9eae83340c77479c112e4719e8f72. The deterministic transverse, multiplier and terminal estimates pass at the proposed powers. The “improved rate” in that note is the one needed for the opening length \(Cn\beta^2\). The spatial-only conclusion uses the stated strip comparison assumptions.

## Projection estimate

Use centered lattice frequencies. For \(\max|k_i|\le2/n\), the absolute directional-sum multiplier is
\[
  |m_i^n|=\left|\frac{\sin(n k_i/2)}{\sin(k_i/2)}\right|\ge c n
\]
with the value \(n\) at zero. The temporal rectangle controls the difference of the two transporters. Expanding \(s\) exponentials in one common scalar parameter bounds the defect from the additive sum by \(C(\sum |X|)^2\), since every matrix factor on the segment is unitary and all first and second derivatives have the corresponding norm bounds. Sum the squared errors over origins using the fourth-power triangle inequality. The cost is at most \(C s^4\|X\|_4^4\), including reversed links. Thus the low-frequency squared norm of \(X_j-X_0\) costs at most \(C D/\beta+C n^6D\beta^{-5/4}\), by the length-\(n\) test and (1) of the plan. The initial slice already has squared norm \(CD/\beta\). Since \(P\) is a contraction this establishes the low-frequency part of (2).

At \(\max|k_i|>2/n\), \(\sqrt\lambda\ge (2/\pi)\max |k_i|>1/n\), so \(P\) is the transverse projection. Write \(d_i=1-\exp(\mathrm i k_i)\). The sum of squares of \(d_i X_l-d_l X_i\) over unordered pairs equals \(\lambda |X|^2-|d^*X|^2\). Multiplying the curl components by the corresponding two geometric sums yields the additive squares, up to the orientation sign. Both geometric sums on the selected shell have modulus at least \(cu\), while \(\lambda\ge c/u^2\). The same bound is immediate at \(u=1\) on the high band. Thus \(u^{-2}\) times the additive-square energy controls that shell. The spatial total-square estimate and Taylor remainder give the claimed bound \(CD\beta^{-1}[u^{-1/2}+(u/q)^{1/2}]+C u^2D n^4\beta^{-5/4}\). These sum geometrically to \(O(D/\beta)\) for \(n\le\beta^{1/100}\).

## Multipliers and the compact cutoff

The matrix \(P\) is selfadjoint with eigenvalue one on transverse modes and \(1-\chi\) on the longitudinal mode. It commutes with the replica generator. Therefore \(R_{\pm1}-\sigma_\pm\) vanishes on the transverse part and on a neighborhood of frequency zero. The displayed gradient factorization follows by applying \(dd^*/\lambda\) on the remaining range. The continuous-torus derivative bounds through order two used in the plan are correct, and the Fourier coefficients at the sampled lattice frequencies fold into residue classes.

A sharper elementary version uses dyadic smooth frequency annuli of radii \(\rho\ge c/n\). On one annulus, multipliers \(R_t,A_0R_t\) have derivatives of order \(j\) bounded by \(C_j\rho^{-j}\) and \(M_\pm\) by \(C_j\rho^{-1-j}\). Their Fourier coefficients are bounded by \(C_N A\rho^3(1+\rho|x|)^{-N}\) with \(A=1\) or \(\rho^{-1}\), by integration by parts. Their absolute sums after folding are at most \(CA\). The low piece costs a constant for the rotations and zero for \(M_\pm\) on the smaller support. Summing gives \(C\log(2n)\) and \(Cn\), respectively, on every \(\ell^p\), in place of the larger polynomial bounds.

The field with cutoff on both sides is skew at every point and preserves the squared logarithm norm. The derivative of the input cutoff on the output diagonal makes no divergence contribution because the corresponding diagonal replica block of \(J\) is zero. At output cutoffs Cauchy and the bound on the count above a fixed threshold yield \(C\|X\|_2^2\). For the comparison with the linear flow, a discarded coordinate has either error of order one or target of order one. Thus the pointwise bound for \((I-Z)V\) in the plan applies to both \(V=Y,A_0Y\), and Gronwall gives (3) with the advertised multiplier powers.

## Terminal step

For the two signs the error term at the last step is \((R_{\pm1}-R_{\pm(n-1)/n})X_{n-1}\), of norm at most \(C\|P X_{n-1}\|_2/n\). The other part is the permuted original difference \(\sigma_\pm(X_n-X_{n-1})\). The latter has norm at most \(C\sqrt{D/\beta}\) by expansion of the two original exponentials and the explicitly required elementary temporal total-square test, since \(n^2\beta^{-5/8}\lesssim\beta^{-1/2}\). Cauchy therefore costs \(CD/(\beta n)\) on this single step. On earlier steps, the sign average cancels the linear term of the rotation and gives \(CD/(\beta n^2)\) per step. Exact curl preservation holds throughout because the terminal correction is a gradient.

The stated Taylor comparison at the end is conservative. For a correcting vertex field \(\phi=M X_{n-1}\) with \(d\phi=(R-\sigma)X_{n-1}\), the linear error in \(\exp(\phi_a)\exp(X)\exp(-\phi_b)\) can be bounded by
\[
 C\big(|X|^2+|d\phi|^2+|\phi_a||X|+|\phi_b||X+d\phi|\big).
\]
Use the exponential product estimate twice, expressing \(\exp(\phi_a+X)\) as approximately \(\exp(X+d\phi)\exp(\phi_b)\). This removes one large multiplier at the terminal slice. The original cruder powers already close by \(n^{21/2}\beta^{-1/8}+n^{18}\beta^{-1/4}\le C\).

The distinct stronger route in work/trace-resume/replica-causal.md uses the full pointwise replica rotation after a gauge chosen from earlier layers, transports the temporal links in the same changing frame, and permutes the terminal frame. It avoids the multiplier \(M_\pm\) in the terminal map entirely, at the expense of stronger initial and rectangular moment tests and larger polynomial horizons. Its exponent \(D\beta^{-1/4}\) requires those changed hypotheses.

The independent control work/trace-resume/bridge_replica_hodge_check.py SHA-256 e2158ae8ac366fcc0d626b4e2c76cf6f3786a94294f9ffb9c76e3976c7023d7f checks 960 endpoint identities and 8,069 admissible directional multipliers. Omitting the terminal gradient correction fails 768 cases. Extending the low-frequency lower bound to arbitrary frequencies fails 30,402 times. These floating-point controls exercise algebraic distinctions only.
