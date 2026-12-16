# Winding and block size on the rotor

The Stack+ packet 9a071167a49b453419110ac3054a44e83b47a7e74f3c9d8e9332317cdcd7ebd3 verified with two ancestors in work/dynamics-resume. I read translated-blocks.md SHA-256 a116bdf3ce7a9b4f63f45e1e6fc2142360f307cf48a5d64d34bf2aeb6a500084. Its lower bound passes. The argument also gives the matching order for varying comparison constants by the refinement below.

## Equal winding

On a cycle of odd side \(H\) use the centered representatives for increments and lift a path of \(T\) sites, continuing to \(\mathbb Z\) by its displacement \(mH\) per period. The mean phase
\[
 F=\exp\left(\frac{2\pi\mathrm i}{HT}\sum_{j=0}^{T-1}\phi_j\right)
\]
has character \(\exp(2\pi\mathrm i/H)\), irrespective of the initial lift. The starting index for the sum is fixed. For an interior of \(l\) consecutive sites redraw those sites conditionally and compare the old and new paths. Both draws have the same marginal. There are exactly \(q=l+1\) affected increments. If the oriented sums of these increments in both draws have absolute values below \(H/2\), they coincide in \(\mathbb Z\) since both exterior endpoints agree modulo \(H\). The winding numbers are therefore identical. Align the lifts on the exterior arc. Their difference is \(T\)-periodic by equality of windings, so this alignment also agrees with the difference of the sums taken at the fixed starting index, modulo \(HT\). This step matters for a resampled interval containing the origin.

Inside, the lift differences are the differences of the two successive partial sums. On this good event the expected squared difference of \(F\) is bounded by
\[
 \frac{C l}{H^2T^2}\sum_{j=1}^l \mathbb E S_j^2
\]
by Cauchy and the common marginal, where \(S_j\) is a signed sum of \(j\) consecutive original increments. No independence across draws is used. On the complementary event use boundedness. Dividing by two gives the conditional variance formula. For open chains an end interval with only one exterior endpoint may be lifted starting at that endpoint, with reversed orientation if necessary.

## Matching arbitrary \(0<\delta\le1\)

Take \(a=\delta/2\) and let \(p(j)=a^{|j|}/Z\). Then \(p(j-1)+p(j+1)\ge\delta p(j)\), including at the two extreme representatives. The estimates below also apply at any fixed \(a\in(0,1/2]\), including the plan's \(a=\exp(-1)\).

Let \(r=o(H^2/\delta)\), \(s=\min(H,H^2/(\delta(r+1)))\) and \(T=\lceil H^2\mathrm e^{\gamma s}/\delta\rceil\). Then \(s\to\infty\). Since \(p(0)\ge c,\ p(1)\ge c\delta\), the Fourier identity for \(1-|\hat p(k)|^2\) gives a lower bound \(c\delta\,\operatorname{dist}(k,H\mathbb Z)^2/H^2\) by keeping just these two increments. Thus \(p^{*(T-q)}(z)=(1+o(1))/H\) uniformly for \(0\le q\le r+1\), by summing the upper bound \(2\sum_{k\ge1}\exp(-c\delta(T-q)k^2/H^2)\) for the relative Fourier error. The law of any such \(q\) oriented increments is bounded above by twice the product law after the cycle constraint.

For independent increments symmetry and \(p(j)\le\delta\,2^{-|j|}\) at nonzero \(j\) give \(\mathbb E\exp(tj)\le\exp(C\delta t^2)\) for \(|t|\le1/4\), by the quadratic exponential remainder. The second moment of a signed sum of \(q\) increments, including under the cycle constraint, is at most \(C\delta q\). For \(\delta q\ge H\), optimize with \(t=cH/(\delta q)\) to get probability at most \(C\exp(-c'H^2/(\delta q))\) of \(|S_q|\ge H/2\). For \(\delta q\le H\), use the nonnegative function \(\cosh(t S_q)-1\) and small fixed \(t>0\). Its expectation under the cycle constraint is bounded by
\[
       2(\exp(C\delta q t^2)-1)
            \le C'\delta q t^2\exp(C\delta q t^2).
\]
Division by \(\cosh(t H/2)-1\) gives \(C\delta q\exp(-c H)\). The factor \(\delta q\) permits arbitrarily small \(\delta\). A constant-factor comparison of signed exponential moments without subtracting one would lose this gain.

In both ranges, with \(q=l+1\), the exceptional probability divided by \(l\) is at most \(C\delta H^{-2}\exp(-c''s)\). For \(\delta q\ge H\) use \(q/l\le2\) and absorb \(H^2/(\delta q)\) by reducing the exponent. For \(\delta q\le H\) absorb \(H^2\) into the exponential in \(H\). Thus summing over any family of intervals of length at most \(r\) with bounded overlap costs at most
\[
  C\left(\frac{\delta r^2}{H^2T}
                  +\frac{\delta T}{H^2}\exp(-c''s)\right)=o(1)
\]
for fixed \(0<\gamma<c''\). This proves the sharper lower bound for every comparison sequence and includes the fixed-\(\delta\) obstruction in the plan. It concerns comparison with block conditional variances in this abstract path model.

## Finite checks

The control work/trace-resume/translation_winding_check.py SHA-256 bae60f7e3dfe8600939fc5c1f5ed2736aacb428c06f43809caca7dd1f1e394d2 verifies 7,568 equal-winding phase congruences, including 3,784 intervals containing the starting site. Ignoring winding equality fails 4,384 times. The test uses four-site cycles over the three- and five-element groups, fixing the first old site to zero by translation.
