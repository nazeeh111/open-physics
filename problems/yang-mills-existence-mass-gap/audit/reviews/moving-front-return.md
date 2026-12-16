# Temporal frame comparison and conditional spatial translations

I verified Stack+ packets 95ae5f6409ddbce280dd8946d8590043a16cdd91642d0b0f7cae20b5299e3bb8 and f16e0d076ea02eff93934e90f3879b950b01de4813c6c19874db8edea69de518 in work/trace-resume against moving-hodge.md SHA-256 7879950b48bf1c5760771d74ac0575f997a20dd90ca17b78a09e13c9fe10b1e6 and moving-clamped.md SHA-256 e2483ba7f5e6781b92eb212de082ab8db8e3ac26cdcad95726f430d1299e9c3b. The temporal correction, nonlinear estimate, moving-window argument and pointwise one-front strengthening pass under the supplied good-window estimates. Other reviewers assess the probability bounds. My endpoint estimate uses uniform conditional control given the exterior, a stronger premise than a small unconditional failure probability.

## Invertibility and signs

Fix the choice of one or two disjoint windows before changing variables. Translate the arc literally, using the same permutation at every interior time and time bond contained in the arc. First recover the starting array $A$ at each front by the inverse permutation. Then recover time links successively. In the old $h_t$ frames the transformed oriented time link is $h_t^{-1}\exp(W_t)h_t b_t$, with extra factor $g^{-1}$ on the left for $t=0$. The multiplier is determined by $A$ and previous time links. Reversal simply conjugates this argument by link inversion. Finally undo the spatial left translations at the interior slices using the recovered frames. The observable map is triangular in this order and preserves product Haar even with Borel cutoffs at exceptional entries. In particular there is no derivative of $W_t$ or $U_t$ in a Jacobian. In the aligned frame with $g$ at time zero and the original $h_t$ at every later time, the new time links are exactly $\exp(W_t)$. The kinetic increment on edge $xy$ has first variation
\[
 U_{t+1}-U_t + W_t(x)-\operatorname{Ad}_{A_{xy}} W_t(y)
        = U_{t+1}-U_t-dW_t.
\]
With $W_t=-d^*\sum_{s>t}U_s$ the difference $W_t-W_{t-1}=d^*U_t$ gives $J_t-J_{t-1}=D^*D U_t+E_1U_t$ in the clamped version. The earlier version has $E_1=0$. Hence summing against the old kinetic increments leaves the far endpoint term $\langle Y_k,J_{k-1}\rangle$ and the $E_1$ errors after adding the old spatial increments. The transformed spatial action of the whole initial slice is unchanged by translation, so no $D\Delta$ energy from this slice itself belongs in the action comparison.

## Quantitative bounds at the larger scale

Use $k^2\delta$ sufficiently small, $\sqrt m=b/k^{3/2}$ and $b^2=n/\beta$ in the clamped plan. From the bounds on $U_s$ one has
\[
 \|D V_t\|_2+\|W_t\|_2\le Cb/\sqrt{1+t},\qquad
 \|V_t\|_\infty+\|W_t\|_\infty\le Ck\delta.
\]
The sum $P_cV_t$ telescopes to two first temporal differences, giving $C b(1+t)^{-3/2}$. Replacing $P_c$ by $P$ costs at most $C\sqrt m\, k\delta$ in norm. In the identity for $\|PV_t\|_2^2$, the mixed term is controlled in magnitude by
\[
 Cb(1+t)^{-1/2}
 \big(\delta b(1+t)^{-1/2}+\sqrt m\,k\delta\big)
 \le C b^2(1+t)^{-3}.
\]
This proves the bound for $d W_t$ and hence for $J_t$. The terminal $U_{k-1}$ uses the first-difference estimate and $U_k=0$, giving $Cb/k^{3/2}$. The sum $\sum_t\|Y_t\|\|E_1U_t\|$ is at most $C b\sqrt m\,\delta k^{3/2}=C b^2\delta$. The main term in the $d^*J_t$ sum costs $C\sqrt{k} b\cdot b/k^{3/2}$. The $Dd$ defect contributes at most $C b^2\delta\log(2k)+C\sqrt m\,k\delta\sqrt k b$. The other clamping term costs at most $C k b\sqrt m\,\delta$. Thus the terms discarded there are indeed $O(b^2/k)$.

For the nonlinear step discard all plaquettes whose local inputs require a truncation as well as every original plaquette outside the regular range. This costs $O(km)$ since each flagged face or link affects a bounded number of local maps per layer. At these discarded terms both the model and the exact action entries are bounded. Applying the map with a truncated input to the spatial resolvent does not require discarding the entire support of that resolvent. The exact and quadratic maps use the same resulting displacement at each retained face.

At a regular face, express the original deviation from identity in the common frames by its linear approximation plus $e$, and let $h$ be the remainder in the difference of the two deviations. Taylor expansion of the product with inversions gives an $O(|Y|^2+|F|^2)$ error before taking differences. For the increment use the derivative along $U,W$ with derivative error bounded by $C(|Y|+|F|+|U|+|W|)$ locally. This yields with $j=t+1$
\[
 \|e_t\|_2\le C j\delta b,\quad
 \|h_t\|_2\le C k\delta b/\sqrt j,\quad
 \|h_t\|_1\le C b^2 .
\]
The last estimate follows from Cauchy and the pair of factors $C b/\sqrt j$ and $C\sqrt j\, b$. Use the supremum norm $C\delta$ of the original exact face against $h$, and the $\ell^2$ norm $Cb/j^{3/2}$ of the linear increment against $e+h$. The total error is bounded by
\[
 C\left(k\delta b^2+\delta b^2\sqrt k + k^2\delta^2 b^2\log(2k)+km\right)\le Cb^2/k .
\]
After multiplication by $\beta$ this is the specified $Cn/k$. In the earlier Hodge plan $\sqrt m=b/k^{5/2}$ and $\ell=(\log k)^{3/2}$. There the analogous calculation uses the global norms $\|U\|_2+\|W\|_2\le C\sqrt k b$, $\|Y\|_2\le C k b$, $\|U\|_\infty+\|W\|_\infty\le C k^{3/2}\ell\delta$, $\|Y\|_\infty\le k\delta$. The resulting $\ell^2$ errors are bounded by $C k^2\ell\delta b$, with $\sum|h|\le C k^{3/2}b^2$. The same $Cb^2/k$ bound follows since $k^3\ell\delta$ is bounded.

## Variance comparisons

For two successive good fronts the two maps agree on the common exterior of their differing bounded interval, including the fixed earlier front. Subtract the conditional mean of the test given the exterior of the image interval. Each restricted pushforward is dominated by the original Wilson measure times $\exp(Cn/k)$. There are only polynomially many choices for the fixed front and the two active fronts at any comparison. A pair of independent copies of the conditional interval law admits prefix swaps through a spatial hyperplane. Product Haar is preserved and the changed interactions lie within $O(1)$ layers of the cut and wrap. The density cost is therefore $\exp(C\beta L H^2)$ for intervals of length $O(L)$. Single-link conditional comparisons to Haar cost at most $\exp(C\beta)$. To control a failed interval $I$, subtract the conditional mean given its exterior and use the conditional failure bound against the squared mean. This gives the stated $2\E\operatorname{Var}(F\mid I^c)+2p\E|F|^2$ without requiring uniformly bounded test values. The time-length split must ensure the failure term still absorbs after the spatial Fourier cost and summation over the intervals. In the clamped version $mr\log\beta/k$ is of order $\beta n\log\beta$, sufficient for $T<\exp(\beta n)$. If $T$ exceeds that threshold the crude time-first swap is paid by a fixed power of $T$.

## Pointwise endpoint comparison

For any fixed $x,y$ the bridge of length $a\ge L$ has the same conditional law on an interior test interval as a Wilson slab with those exterior variables. More precisely one may condition on everything outside an $L$-window except its bounding slices, retain the two bounding slices as fixed data, and use the uniform good-event estimate there. Equivalently use a periodic auxiliary system of period at least $10L$ and the same bare coupling, since the law inside given the exterior depends on those boundary variables only. At $a=L$ the selected candidates must leave the stipulated margins at the two ends. Absolute continuity with a uniform ratio bound from the boundary plaquettes makes the estimate hold for arbitrary endpoint values, not only almost everywhere. This requires the same spatial lattice, spacing and $\beta$ throughout.

A single backward-oriented good front permits literal translation of the whole suffix including $y$ and leaves $x$ unchanged. At fixed front the transformation on the integrated variables remains measure preserving. Endpoint half weights are unchanged by literal translation. The good subset has at least half the original bridge mass. Summation over at most $r$ choices bounds $B^a(x,y)$ above by $2r\exp(C n/k)B^a(x,\tau y)$. Symmetry of the kernel and simultaneous translation invariance give the reverse bound at every pair. Passing to the normalized ground-state transition preserves the comparison because the Perron vector is invariant. On a character $\chi$ the norm estimate follows directly from
\[
 |\chi(\tau)-1|^2\|f\|^2
 \le (1+\ee^{B_0/2})^2\big(\|f\|^2-\|P^a f\|^2\big)
\]
when the logarithmic kernel ratio is bounded by $B_0$. Subtract the row conditional mean and apply the triangle inequality in the row law before integrating. This also works in the presence of a translation-invariant endpoint message. An axis with nonzero character gives a factor at least $c/H^2$ on the left. The result is a finite transfer statement. A nonzero deficit of this size does not produce the required $\eps E$ lower bound in the physical band.

The standard-library numerical test moving_front_audit.py (SHA-256 e0bd044f869c8d712535c3b87c8a9ad2e61f941633a45e1b9ee34a4a742df4fd) checks 480 triangular temporal frame recoveries using noncommuting unit quaternions in both time orientations. All 40 scale families exhibit the quadratic remainder under the correct sign and reject the reverse temporal sign. These calculations test the frame and Taylor conventions, without certifying the asymptotic event probability.
