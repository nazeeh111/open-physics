# Independent pressure and period checks for thermal nuclearity

I verified linked Stack+ packet 1cc27ca1fb993b9a9018b20a762f9898068fcdc281aa223a6ff0405bb9d028e0. The note pressure-nuclearity.md has SHA-256 59c7a0be92343c9c85249359de49882df0ee7ecb309b42d9f05d7c9f4ea5941b. The comparisons pass under the given axial lift, rank and phase transfer assumptions. I used the prescribed direct rank choice $E=(\log(j-1)-CB)/(8v)$ when positive. This check does not prove the vacuum matching or the upper bound on the infrared thermal trace.

## Remainder and shortening

Expanding $\operatorname{Tr}(F^m e^{-(P-ms)H})$ in the two potentially different eigenbases gives a positive weighted sum. Each summand at $m$ is the geometric interpolation between the zeroth and $n$th summands, where $n=2\lfloor P/(2s)\rfloor$. Endpoint completeness gives the actual traces. The logarithmic convexity conclusion follows by Hölder without simultaneous diagonalization. The spatial case uses $K K^*$ and one preceding Hilbert–Schmidt Cauchy–Schwarz step. Finite-rank compressions of the marking kernels justify ordinary integrals first and then passage to contractions. Reflection across a spatial cut preserves the ordinary time orientation, so acts by spatial pullback and complex conjugation on such contractions. The temporal adjoint acts on both components of the reflected layer. One only needs a lift along the currently shortened spatial axis, simultaneous at its two lengths, not simultaneous support on a spatial cube.

Writing $\rho=P/(ns)$, the normalized logarithmic coefficient of the pressure change at shortening number $j$ is
\[
  \frac{16}{n^4}\left(\frac n2\right)^{j-1}ns\,Q^{j-1}P^{4-j}
       =Q^4\rho^{4-j}.
\]
Here $Q=2s$. Each coefficient may be increased to $Q^4\rho^3$ since $\rho\ge1$. This proves the proposed bound with exponent four as well. This use of the same bare coupling is necessary for the telescoping pressure increments.

## Pressure costs

The interpolation weight on $v$ when comparing $Q$ with $P$ at each fixed transverse shape is $(1/Q-1/P)/(1/v-1/P)$, at most $v/Q$. Thus the three remaining replacements after setting the first side to $v$ cost at most $3(v/Q)C_v$ in pressure. In the cube comparison each pressure change costs at most $(v/Q)[\Phi_P(v)/v+3(v/Q)C_v]$, giving the two stated coefficients 4 and 12 after multiplying by $Q^4$. For $A=\log W_Q(v)$, the correction at $Q$ is bounded by $(v/Q)A$ by monotonicity. Since $v/Q\le1/4$, the stated order of $B$ follows. The spatial slab norm bound uses the reflected torus with transverse lengths unchanged. Replacing the insertions at their distinct ordinary-time slices by contractions and using temporal Hölder bounds its unnormalized trace by the partition function at the shorter spatial period. Division by the square of the appropriate top power leaves $W_Q$ at that spatial period. The period should be chosen as $2(s-h)$ with the spatial cut endpoints rounded together, preserving their grid separation. The strict margins leave empty intervals of length at least $h$ at late cutoffs.

## Rank and leading coefficient

Two adjoint empty gaps give the two rank factors. To pass independent contraction lifts to a limiting multilinear tensor the determinant argument needs rank on lists of inputs only. It takes the kernels of the actual multilinear slices after the interpolation error estimate. Neither linear dependence nor consistency of axis-specific lifts is necessary. The total $E$ coefficient in the logarithm of the error is at most $(33/4)v-h/64\le-h/128$ when $v\le h/2048$. Hence the direct energy choice gives rank below $j$ and decay in $j$ with exponent $h/(1024v)\ge2$. For $v/h$ bounded below by a fixed positive constant the multiplier of $B$ in the logarithm remains numerical. The fixed-$v$ error $v^2 C_v Q^2/R^3$ goes to zero before any later change in $v$.

An optional strengthening reaches $\Phi(\beta/2048)$ even off the grid. First take $h\in\Gamma$ approaching $\beta$ from below and $v\in\Gamma$ approaching $t=\beta/2048$ from below with $v\le h/2048$. The ratios stay in an admissible fixed compact range. For late regulators interpolate the real thermal powers in time. Convexity gives $\Phi_P(v)\le (1-\theta)\Phi_P(t)+\theta\Phi_P(t/2)$ for $\theta=2(1-v/t)$, where $\Phi_P(t/2)$ is uniformly bounded at fixed $\beta$ by a fixed still smaller positive grid time. The iterated inferior limits therefore satisfy the corresponding upper estimate with $\theta C_t$. The operator norm of the extra heat contraction between $h$ and $\beta$ is one. Send $v$ to $t$ after the radius limit. No continuity of the selected minimizing subsequence in $v$ is assumed.

## Controls

Run python3 -I -B work/wilson-resume/polar_pressure_check.py (SHA-256 307da93fa2ac963ebf9e3792c950b949e0e33f04b84eb011b5a2fb7d92375ea0). All 1,396 exact noncommuting power comparisons were strict. The 776 period coefficients, 776 pressure costs and 3,600 convex endpoint comparisons passed.
