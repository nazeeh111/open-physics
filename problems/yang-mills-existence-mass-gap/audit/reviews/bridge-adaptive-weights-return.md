# Local dyadic estimates with adaptive terminal weights

I verified Stack+ packet 144c8da2a6ea124fb5788927404042490bb5911ded7b3ea8a1f4a3ffe8329d78 in work/wilson-resume at bridge-adaptive.md SHA-256 00f6116a8ddbf7c0076f77fa04a8114d7cfb86316d23ddc343fff8d4297cfb36. The deterministic estimates (B)–(D) pass with the simply connected compact cover and the cited second-moment Gaussian rounding theorem. For this review the probabilistic bound (A) is an input when used. The deterministic inequality (B) has no such hypothesis.

## Weights

With fixed $C_1$ large enough for the ancestor paths, take $H$ a sufficiently large fixed multiple of $q$ so each needed box has an unambiguous lift from its center. If a point is within $s$ of an exceptional point for $L_s$, the enlarged $C_1+1$ averaging box has mass greater than $s^3\eta_s^2$. Summation over centers bounds the cardinality of this neighborhood by $C\|Y_s\|_2^2/\eta_s^2$. This supports $w_s$ and, up to the bounded number of incident edges, the square difference cost of $\theta_s$. When a bad set is empty take its cutoff identically zero.

The squared differential of the map from angles to terminal weights is
\[
 \sum_{s<q}\left(\prod_{j<s}\cos^2\theta_j\right)(d\theta_s)^2.
\]
This follows recursively by writing the unit vector as $(\sin\theta_1,\cos\theta_1\,v)$ with $v$ a unit vector. The mixed term vanishes by orthogonality to $dv$. Integrating along a segment bounds the squared chord by the sum of squared angle differences. With each angle Lipschitz constant at most $\pi/(2s)$ this proves (C), including the terminal cost $O(D/q^2)$.

Write $z_s=\|Y_s\|_2/s$. If $A=\sum z_s^{2/3}>0$, taking $\eta_s=\eta z_s^{2/3}/A$ for positive $z_s$ gives $\sum z_s^2/\eta_s^2=A^3/\eta^2$. Zero terms have identically zero field and no bad sites, so can use cutoff zero. This also handles $A=0$ and $q=1$. Under (A), $\sum z_s^{2/3}\le C(Da)^{1/3}$ since the two geometric series at opposite ends converge, and $a^{1/9}\log(2q)$ stays bounded. Thus the direct optimization also proves the desired $CDa$ squared cost. The specified explicit thresholds give the same order.

## Local ancestor estimates and periodicity

For the terminal scale $t$ fix a lift of the entire edge. Through scale $s$, every ancestor position differs from its starting point by at most $s-1$ in sup norm. The connecting paths in the refinement and comparisons of paths to a common seed add only $O(s)$ to this radius. Every square needed at that scale can be oriented positively after changing its starting vertex by multiples of $s$. Its lifted start $y$ is congruent to $\alpha$ modulo $s$. If $M_s(x,\alpha)$ is the square root of the sum of $Y_s(y)^2$ over all these possible starts in the radius-$C_1s$ cube satisfying the congruence, then
\[
                t^{-3}\sum_{\alpha\bmod t}M_s(x,\alpha)^2=L_s(x)^2.
\]
Indeed every lifted $y$ occurs in exactly $(t/s)^3$ offsets. If one restricts further to actually visited starts the same identity becomes an upper bound. Translating the lift by $h\in H\mathbb Z^3$ changes the offset to $\alpha+h$ modulo $t$. This rule remains essential when $t$ fails to divide $H$. The local cube itself is taken on the integer lift with the field evaluated periodically.

The recursion at each scale gives coefficient $1/2$ on the average parent discrepancy, with a bounded number of square errors multiplied by the uniform seed moments. For fixed $\alpha$ each of these errors is at most $CM_s(x,\alpha)$. Iteration gives terminal discrepancy $C/t$ and scale costs $CM_s/s$. The disjointness across terminal offsets at the two endpoints follows from the common lift and the bound $2t+1<H$ on the span of possible seeds. Therefore the $L^2$ discrepancy of the summed Gaussian is the root mean square of those at fixed offsets. The triangle inequality gives (D).

## Covariance and rounding

If $w_t(x)\ne0$, no smaller scale is bad at $x$. For two paths to the same seed the short connectors at successive scales cost at most $C\sum_{s<t} M_s(x,\alpha)$ in operator norm by the bounded square fillings. This is uniform over paths at the chosen offset. Its offset mean is at most $C\eta$ by Cauchy and the previous counting identity. Hence at least half the offsets have all these differences at most $1/2$ for sufficiently small $\eta$. On each such offset the eight-seed argument gives column covariance at least $I/32$. The remaining covariances are nonnegative. Consequently the covariance of $W'_t(x)$ is at least $I/64$ at any site where it has positive weight. All upper covariance bounds follow from the unit total mass of the transports by Jensen.

The terminals use independent seeds and their weights have squared sum one. The same covariance bounds hold for the combined matrix. For neighboring $x,y$ split each terminal difference into $w_t(x)$ times its original discrepancy and $w_t(x)-w_t(y)$ times the transported matrix at $y$. The sum over $t$ is orthogonal in the squared norm before this split. Thus (C), (D), and $\sum z_s\le A^{3/2}$ bound the total squared cost by $C(D/q^2+A^3)$. As in the preceding bridge-dyadic review, the column covariance transformation $M\mapsto M^{-1/2}$ is Lipschitz on this fixed strictly positive range. Applying it at the two endpoints in the same frame preserves the total order of the bound. The stated rounding estimate contributes at most an additional $CH$, absorbed by $CD/q^2$ since $H\ge Cq$. Projection to the compact quotient is Lipschitz.

Run python3 -IB work/dynamics-resume/bridge_adaptive_check.py, SHA-256 2720969800feb54798410b4dae67255572eb14008009b72c3504844229782603. The tests cover 645 angular contractions, 1,935 stopping checks, 20 exact normalized lifted means and 1,336 congruence comparisons. Retaining the old offsets after changing the lift fails 1,328 times.
