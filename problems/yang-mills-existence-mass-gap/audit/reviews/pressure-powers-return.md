# Periodic pressure, diagonal normalization and thermal powers

Stack+ packet **d205b84a14f45471caa901ebb0cc64012ccc2800e3f0d3e21da37518ee0875e9** verified current in the trace project. The source has SHA-256 **8b0889b76e4e9cca14daf0ed7d580f3dd81bd4929954f28765aaf67a8af075af**.

**Verdict.** Sections 4 and 7 pass, including the conversion to normalized thermal powers at fixed bare coupling. This check uses the short-history probability and pointwise exchange inputs to the intermediate estimate in section 6. It does not independently prove those inputs or the construction of the original trajectory.

## Diagonal estimate

Restriction to the repeated argument is measurable by measurability of the diagonal map into the product sigma algebra. For zero $q_j(u)$ take identical pairs in the pointwise inequality to force $q_{j-1}(a,u)=0$. The densities used in the application are finite everywhere. The product telescopes also across zero denominators by the specified zero-ratio convention. With the truncated set $B_n$ the two squared Cauchy–Schwarz factors are bounded by $z_n$ each. In one factor integrating first in $a'$ uses $\int_{B_n} p_j(a'\mid u(a))\,d\lambda(a')\le1$ at the actual fixed diagonal tuple. The bound is therefore $z_n^2\le e^{\epsilon/2}z_n$. Monotone convergence and Hölder applied to the $M$ roots give the same exponential factor once.

The open tests in sections 2 and 3 are relevant. In the last paragraph of section 5 a strictly positive restricted pointwise marginal implies a nonempty open section of positive Haar measure after allowing $a$ to vary. This permits normalization at every remaining tuple. With only almost-everywhere control the diagonal lemma fails already for $M=2$ on Lebesgue probability on $[0,1]$. Set $q_0$ equal to one off the diagonal and four on it, all other functions equal to one and $\epsilon=0$. The crossed inequalities hold almost everywhere, but the repeated integral equals two.

## Recursion

One has $D_{k+1}=R_{k+1}L_k^4/s_k^4$, so $A\ge L_kR_{k+1}^{1/4}$ gives the exact required comparison. For $m>N$ the proof only uses the numerical schedule and the bare estimate. The latter follows by matching Haar coordinates at each initial site, paying for the changed plaquettes across faces with per-plaquette cost at most $2\beta$. This includes $k=N$ with $s_N/a_N=4$. For $m=k+3$ the ratio $A$ has three factors $L_i$ and the factor four. If $b_{m-1}<b_{\min}$ the index belongs to a fixed finite set. Otherwise $A/L_{m-1}$ fails one size inequality at the preceding index. This gives the claimed logarithmic overshoot. Inserting it in $b_m=b_k+s_0\log(A/4)$ leaves an $O(1+\log b_m)$ term that can be absorbed with an additive constant independent of $P,N$.

Cubing and using $(1+\log b_m)^9\le Cb_m$ gives the two powers $31+96+1=128$ and $31+1=32$. The induction closes since $32+128\cdot3/4=128$ and $(1+\log K)^{128}(1+K^{3/4})/K\to0$. For a general short side the first smaller scheduled side loses at most $L_{k-1}^4$ in the physical pressure, giving power $129$. For $4\le r\le P$ and $P>4$, the interpolation weight is $\theta=(1-4/r)/(1-4/P)\ge1-4/r$. Thus $1-\theta^4\le16/r$. The unmarked interpolation uses a single finest step as slab width and only needs even step counts. At $P=4$ the only side in this range is $r=P$.

## Thermal trace

For the original spatial torus, the same positive transfer and its normalization must be used at times $\tau$ and $P$. Subtracting $(\tau/P)\log W(P)$ from $\log W(\tau)$ cancels the transfer norm exactly, leaving $\log Z(\tau,P,P,P)-(\tau/P)\log Z(P)$. Dividing by $\tau P^3$ gives the pressure difference. In the range $\tau\le P/2$, spatial monotonicity and $W(P)\le W(\tau)$ give the bound with factor two by absorption. Multiplication by $\tau P^3$ converts the two pressure costs into the claimed powers. For $\tau>P/2$ use monotonicity at $P/2$, with the bounded factor for $2\le P/2\le4$ included in the constant. If $P=4,N=0$ the permitted times satisfy $\tau\ge4$, and the constant-vector lower bound on the transfer norm together with $Z(4)\le1$ suffices. A separate bare calibration on the smaller torus would invalidate the comparison.

**Controls.** Run **python3 work/infrared-resume/pressure_powers_check.py**, SHA-256 **291989f57b9ae167eee181cdd552e23e5b05e7864f4629260caca5ac54b97993**. All 84 sharp diagonal examples, 45 exact thermal-power tests and 419 interpolation checks passed. The diagonal examples attain the factor $e^{\epsilon/2}$ for arbitrary tested multiplicities. Changing the kernel prefactor only at the shorter time makes the pressure ratio too small in every power comparison.

One optional exponent improvement is available by retaining $(1+\log b_m)^9$ rather than replacing it by $C b_m$. The induction then has target $K b_k^{127}(1+\log b_k)^9$, since $31+3\cdot127/4=126.25$ leaves a positive power to absorb the extra logarithms. The manuscript's stated larger exponents already hold.
