# Independent check of the spatial doubling mechanism

I checked the proposed argument conditionally on work/infrared-resume/axial-lifts.tex, Theorem 1.1. This review concerns the mechanism before the full manuscript. In particular it does not certify the field-power or thermal-convergence hypotheses. The spatial reflection estimate passes, including for the operators reflected in earlier spatial directions.

## Kernel and reflections

Let $D_a$ be a bounded operator on the spatial link factors strictly inside the positive half for one axis. Tensor it with the identity off those factors. Let $J$ be spatial reflection pullback on link fields followed by complex conjugation. In the normalized thermal state at time period $P$ one has
\[
       |\omega_a(D_a)|^2\le\omega_a(D_a JD_aJ).
\]
First use a finite sum of bounded rank-one kernels. Cut the trace at ordinary time zero. The two seam variables on the positive half are integrated separately against the kernel. All untouched links at the seam are identified, hence integrated once. For the spatial reflection, the tangential links on the two planes at all times are held fixed, and the plaquette weights in the planes are split evenly. Every remaining plaquette is in one closed half. At the ordinary seam the two boundary spatial half-weights are evaluated on their respective endpoints. Thus the thermal numerator with $D_a$ on the positive half and $JD_aJ$ on the negative half is the squared norm of the half integral as a function of the shared data. The unmarked numerator is the same squared norm with identity on the positive half. The singly marked numerator is their inner product, proving the inequality by Cauchy–Schwarz. No transpose occurs, since the ordinary temporal orientation is unchanged by spatial reflection. Finite-rank compressions on increasing bounded-function basis lists converge strongly with a common norm bound, so traces and their doubled products converge against the positive trace-class state.

At fixed period one may pass to a further subsequence on all finite energy clusters of the reflection and translation operators. The limit is isometric and onto on each cluster by their commutation with the time transfer and inclusion of the adjoints. The resulting column convergence holds on arbitrary limiting vectors by density. The antiunitary transforms the time-smearing test by reflection in ordinary real time and conjugation, and the original point insertion by the spatial reflection and conjugation. Time-smearing support is retained. For a self-adjoint $L$, $D=i[H,L]/s$ changes sign relative to the same formula on the transformed $L$, so $J_0=-i[L,D]$ transforms with the same overall sign. With the indicated convention the minus sign is required for $\langle\Omega,J_0\Omega\rangle=2\langle L\Omega,H L\Omega\rangle/s$. This applies on the common domain and then to the bounded extensions when stipulated. For doubling along a second axis one takes new single-axis lifts of each factor in the already reflected word. These can act in overlapping regions within the positive half. At each fixed volume there are only finitely many factors. The estimate requires no common lift on the intersection of the different slabs. All marking supports must have a strict margin to the boundary planes, as in the axial lift theorem.

## Density and energy

To pack with a fraction tending arbitrarily close to one choose integer cell length $L$ even, then fix a large integer $K$. At each large $P$ take $j$ such that $P/(2^j L)\in[K,2K)$ and $k=\lfloor P/(2^j L)\rfloor$. There are finitely many initial $k$ so all seed estimates can be enforced at once in the limit. Double at each forward endpoint until reaching $2^j k L$ on every axis. Every old length is at most $P/2$ before doubling, and the final covered volume fraction is greater than $(1-1/K)^3$. The same positive factor in the original seed gives its logarithm divided by $k^3$ per resulting cell.

For the tilt $B=\exp(\lambda\sum_i X_i/2)$ assume uniform bounds on $X_i$ and $[H,X_i]$ at the given physical scale and that all operators at distinct cells commute, including the indicated derivative with the other factors. The energy increment with respect to the initial weighted diagonal is given by half the expectation of $[B,[H,B]]$ in the original Gibbs state divided by its expectation of $B^2$. Use
\[
 B^{-1}[B,[H,B]]B^{-1}=[H,B]B^{-1}-B^{-1}[H,B].
\]
The right side is the sum of single-cell differences in which the linear terms in $\lambda$ cancel. Its norm is $O(n\lambda^2)$ for $|\lambda|\le1$ on $n$ cells. Conjugating back by $B$ cancels the denominator in the state bound. The energy of the initial diagonal reweighted by the diagonal of $B^2$ is at most $2(\log W(P/2)+2|\lambda|\sum\|X_i\|)/P$, by Jensen on its exponential moment at $P/2$. In these statements $[H,X_i]$ must be bounded on the energy domain, not only a formal commutator.

## Controls

Run python3 -I -B work/wilson-resume/axial_doubling_check.py, SHA-256 cd62dec8631a99c6bef93e787be4056a3dc837484ff539058e856b19cbff568e. The positive two-half matrix model tests 751 seam comparisons, 628 rejecting omission of conjugation. The script also checks 1,560 integer packings and 6,480 scalar double-commutator identities and derivative bounds. The finite seam model is a test of the half-integral identity.
