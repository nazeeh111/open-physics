# Predictable gauge and nonlinear comparison

I verified Stack+ packet 8bf8efaa66d40505157a7fd16c69e0217e73e8c747230f8dd369538dbebcba5b in work/trace-resume against moving-causal.md SHA-256 6e7354c2dd74aeee279f8aa90d40a43838378ba0a83a4ce769f1cab7da60e75b. Sections 3 and 5 pass assuming the good-event, spectral and elliptic bounds of the surrounding sections. I checked in particular the use of the old frames, all times in the causal sum, and the contributions from the sparse clamping terms.

## Approximation and time increments

Use $\omega^2=P_c+C_0\delta$ in form inequalities. The two-resolvent difference at dyadic scale $s$ has scalar bound $Cs^2(1+s^2\omega^2)^{-2}$ since $k^2\delta$ is sufficiently small. At $s=1$ the single resolvent gives the same estimate by bounded spectrum. A first difference on the output costs one factor of $\omega$ in norm, and one on the input uses the adjoint. With the difference decomposition of $Y_t-Y_{t-q}$ this gives the stated estimates for $v=A_s(Y_t-Y_{t-q})$. In particular
\[
 \|E_1 v\|_2\le C\sqrt m\,s^2\sqrt k\,\delta
            \le C\delta\,\sqrt{q/s}\,b.
\]
The polar cross term in $\|Pv\|_2^2$ is at most
$C\|\nabla v\|_2(\delta\|\nabla v\|_2+\sqrt m \|v\|_\infty)$.
Relative to $(q/s)b^2$ this is bounded by $C(\delta s^2+\delta s^{7/2}k^{-5/2}/\sqrt q)$ for $q\ge1$. Thus $dd^* v$ has the required bound as well.

At each scale $s$, the difference of the two consecutive past averages is $(Y_t-Y_{t-s})/s$. If $t<s$ use $q=t$ and the zero extension. At $t=0$ the difference vanishes. Thus the contribution to $\|\varphi_{t+1}-\varphi_t\|_2$ is at most $Cb$ per scale. The corresponding approximation error for $d\varphi_t-dd^*B_u Y_t$ is bounded by averaging $dd^*A_s(Y_t-Y_{t-i})$ for $1\le i\le s$, again with $q=\min(i,t)$. The bound is $Cb$ per scale. The sum for $\|\varphi_t\|_2$ uses $\sum_s\sqrt{sk}\le Ck$ over dyadic $s$.

For $v=B_uY_t$ the $EDv$ term in the face resolvent identity costs at most $C(\delta k^2 b+\sqrt m k^{5/2}\delta)$ after the two outside derivatives. The $Ddd^*v$ term costs $Ck(\delta k b+\sqrt m k^{5/2}\delta)$ since only the single outside derivative is available. The $E_2 Dv$ and $D E_1v$ terms use the same sparse bound $\sqrt m k^{5/2}\delta$ with one and two outside derivatives respectively. All costs are $O(b)$ at $k^2\delta=O(1)$ and $\sqrt m=b/k^3$. The discrepancy in $DY_t=F_t-F+O_2(k\delta b+\sqrt m)$ costs $O(b)$ as well after the one derivative resolvent, while the two face fields cost $O(\ell b)$ by their low-frequency estimates.

## The change of variables

The distance estimate for $\exp X\exp Y$ versus $\exp(X+Y)$ is global. Use the two exponential paths run for time one. Their left logarithmic velocities differ by a rotation of one input minus the input. Integrating its derivative in the adjoint action gives $C|X||Y|$ by the bracket bound and bi-invariance. It is therefore legitimate that $\varphi_t$ only has an $\ell^2$ bound. In the spatial frame error the product of this bound and $\|Y_t\|_\infty$ costs $C k^{3/2}\delta b$ and the omitted displacements cost $C\sqrt m$ by bounded diameter. The temporal background in the changed frames is $G_tG_{t+1}^{-1}$, whose log in shortest norm costs at most $\|\varphi_{t+1}-\varphi_t\|_2$.

At $t>0$ the raw time replacement is
\[
       b'_t=h_t^{-1}G_t^{-1}\exp(W_t)G_t h_t b_t .
\]
At time zero use $b'_0=g^{-1}\exp(W_0)b_0$. In the frame $g$ at zero and $G_t h_t$ later, the resulting link is exactly $\exp(W_t)G_tG_{t+1}^{-1}$. Leaving out the trailing factor would give the wrong kinetic background. Recover $A$ first from the inverse spatial translation. At each subsequent layer, $h_t$ and $G_t$ are determined by the already recovered data, since $G_t$ uses only $Y_{t-i}$ with $i\ge1$. The spatial and time link replacements at that layer are then fixed left multiplications. This proves the triangular inversion and product-Haar preservation. Observing the current $Y_t$ inside $G_t$ would not give this argument.

## Action errors

With spatial and temporal background logarithms $a_t,v_t$ of aggregate norms at most $C\ell b$, the kinetic linear increment is $J_t$ and the new mixed term is $-\sum_t\langle v_t,d^*J_t\rangle$. Its terminal part costs $Ck\ell b\cdot\ell b/k^3$ by the derivative of $U_{k-1}$. The other parts cost at most
\[
 C(\delta\ell b+\sqrt m)\ell b\sum_{t=1}^k t/(1+t)^2
       +C k^2\ell b\sqrt m\,\delta .
\]
The first factor here uses the uniform boundedness of a shortest log at the exceptional places. The spatial endpoint term costs $C\ell^2 b^2/k^2$. The same estimates control the $W_t$ pairing because its $\ell^2$ bound is no larger and its supremum is bounded. The term with $E_1 U_t$ is paid using $\sqrt m\delta$ and summing $C\ell b/(1+t)$. The remaining two derivative resolvent and commutator sums use
$\sum_t [\ell^2 b(\delta\ell b/(1+t)+\sqrt m\delta)
+t\ell^2 b(\delta\ell b/(1+t)^2+\sqrt m\delta)]$,
which is $O(\delta\ell^4 b^2)$. Replacing $F+D\Delta$ by $SF$ costs $O(\delta\ell^2b^2)$.

On the retained faces use a shortest log or a uniformly bounded smooth first-order surrogate for each link deviation. The quadratic remainder and the differentiated increment are bounded on this whole compact range by Taylor along the bounded coordinate segments. In particular
\[
 \|e_t\|_1\le C\ell^2 b^2,\quad
 \|h_t\|_1\le C\ell^2 b^2/(1+t),\quad
 \|h_t\|_\infty\le C\delta\ell .
\]
The exact unmodified plaquette has deviation bounded by $C\delta$ in these changed frames by conjugation. Its product with $h_t$, the square of $h_t$, and the mixed term with the linear increment therefore sum to $O(\delta\ell^4 b^2)$. The product of $e_t$ and the linear increment uses the supremum bound $C\delta\ell/(1+t)$, also with this total. The discarded faces cost $O(k^4m)=O(b^2/k^2)$ by bounded exact and linear entries. This proves the stated comparison in the plan's regime $k^2\delta$ comparable with a sufficiently small positive constant.

The independent control causal_gauge_check.py, SHA-256 41336fa0c4dbfe2946db740f0a27b2cdabb15a2dcec3276a628cf1634c934ffb, checks 165 past-only identities, the same number of noncommuting temporal recoveries, 90 large-rotation inequalities and eight power budgets. The incorrect omission of the temporal background changes 145 sampled links. The numerical quaternion inverse divides by its squared norm to prevent accumulated floating-point dilation when recursively reversing the frames.
