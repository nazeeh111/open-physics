# Rare-event information and a signed thermal filter

I verified Stack+ packet 929651256f2acddabe2163e5d446ea301c24d562a1bd830a561ef8456ac510e3 in work/trace-resume and audited Sections 9 and 10 of crossing-pressure-v4.tex, SHA-256 e61253c610e411c55ef509be61cdc8d4114eaa1c018b2603450a8128eaf2931d. The claims pass. The conditional gain can be sharpened within the same proof as described below.

## Unconditional estimate

The measure with density $K_h(x,y)\sqrt{q(x)q(y)}$ has mass at most one by the contraction and $\|\sqrt q\|_2=1$. The relative entropy of the actual pair law with respect to this measure equals $J(T-h)-\log W(T)$, so it is nonnegative. Jensen bounds $J(T-h)-J(h)$ above by $\log W(2T-2h)-\log W(T)$ since the $K_h$ cancels and the other kernel is squared. Substitution into the ordinary pair information gives $2\log W(T)-\log W(2T-2h)$ with the indicated sign. This retains the improvement for unequal gaps.

## Filter estimate

The variable $e=TE/V$ has mean at least $c$ and tail above $y$ bounded by $\exp(V(C-y/2))$ since $W(T)\ge1$. Taking $Y>2C+2+c$ gives $\mathbb E[e\mathbf1_{e>Y}]\le(Y+2/V)\exp(V(C-Y/2))$. Therefore $\Pr(e\ge c/2)\ge c/(4Y)$ eventually. On the latter event $1-e^{-uE}\ge1-e^{-c/2}$, so the spectral trace of $FK_h$ is at least the stated fraction times $(1-e^{-c/2})^n W(T)$. The Hilbert–Schmidt bound uses the remaining heat exponent $TE/4$ after extracting half the Gibbs weight in the square root. Its scalar maximum is at $e=4n/V$, giving $(8n/(\mathrm e V))^n$. The filter is positive as an operator but its kernel need not be nonnegative.

In the complementary kernel estimate the restricted $K_h$ is bounded above by $\exp(L+rV)\sqrt{q q}$. After one more $K_h$ and integration this gives the stated squared Hilbert–Schmidt bound. Consequently the logarithm of the ratio of the complementary contribution bound to $W(T)$ divided by $V$ is at most
\[
            -\epsilon\log(1/\epsilon)+r/2+O(\epsilon)+o(1).
\]
For any fixed $\eta\in(0,2)$ one can take $r=(2-\eta/2)\epsilon\log(1/\epsilon)$. The negative term of order $\epsilon\log(1/\epsilon)$ then still dominates all fixed multiples of $\epsilon$ by decreasing $\epsilon$ first. This gives final gain coefficient $2-\eta$ in the theorem. The coefficient on the probability cost is unaffected.

The alternating sum over $i$ is a trace pairing with one fixed event. Each term is exactly the pair probability at the shifted period times its heat normalization because the two kernels have lengths $h$ and $T-h+iu$. Taking absolute values costs at most $2^n$ times the largest probability times $W(T)$. Cauchy–Schwarz with the second Rényi divergence in the correct direction gives $\Pr_{T'}(A)^2\le\Pr_T(A) W(T)/W(T')$ using the common arc of width $T/4$. Convexity at $T$ bounds the log ratio by $(T'-T)\langle E\rangle_T$ and $T\langle E\rangle_T\le2(\log W(T/2)-\log W(T))$. Finally the entropy of the conditioned law relative to the unconditioned law is exactly $-\log\Pr_T(A)$. Each marginal entropy cost is at most that by data processing, so the net loss is at most twice the event cost. The conditional conclusion and the qualifications of Section 10 are warranted. There is no unconditional excess of this order established by the filter.

## Independent checks

Run python3 -IB work/infrared-resume/crossing_filter_check.py, SHA-256 5388014129f83943ed100147adcb93d056672c46123a47fc31ae6ebc27c9f26f. It evaluates 18 product systems of 64, 96 or 128 two-state spins by Hamming distance at 75 decimal digits. All filter expansions agree with their spectral sums, with negative entries present in all 18 kernels. The event contribution exceeds half the full spectral trace in 16 of the 18 finite cases. This illustrates why the large-volume and sufficiently small fixed-parameter qualifications matter. The script checks all finite inequalities used there separately.
