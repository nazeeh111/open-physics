# Independent check of the curl measurement and spectral cutoff

Root Stack+ packet **663477d4b470d2b4c910c591a2b26f0d79ec98302a3202a9e8e84105d04a512c** verified current. The reviewed curl-weight source has SHA-256 **e162e18fb518c5feecfbd5b48f4bed90cd8e6026dcbc261c94719d957ef1b8ae**.

**Verdict.** Pass for section 4 and section 5 through the all-scales corollary, using the preceding angular compression result. The hypotheses explicitly require one common cyclic local net in the given representation. The proof establishes a lower bound in the gapless alternative. It supplies no independent Yang–Mills upper bound.

## Local measurement

The spatially invariant subspace is the vacuum line. A nonzero joint projection on a bounded portion of the rest axis strictly above zero would be orthogonal to its image by every small nonzero boost, contradicting strong continuity. The closed cutoff used for the local energy bound contains the open cutoff used here. The local hypothesis applies to spectral projections of the absolute value of the closed real smear. The proof uses neither essential self-adjointness of the smear nor cyclicity of the curl subalgebra alone. If the net is obtained from strong commutation, the cyclic family as a whole must have the domain and energy bounds required there.

For $h=\log(4/p_0)$ and $r=2^{-10}$ we have $h>1>r$. The Poisson density at $ih$ on the interval is at least $1/(2\pi h)$. The mean of the logarithm of the modulus is at most $-L/4$ by Jensen on the squared modulus. Nonpositivity of the logarithm justifies the direction after discarding the remainder of the boundary. The lower truncations are bounded subharmonic functions and handle zeros. The suppression factor is $\exp(-rL/(4\pi h))=\exp(-2h)$. After projecting and dividing by the lower norm $e^{-h}p_0$, the failure norm is at most $2e^{-h}/p_0=1/2$. The vacuum probability is below $1/4$, while $52(2s)(2r/s)=13/64<1/4$. This is a contradiction with room to spare.

The time average over an interval of radius $r/(2n)$ has operator cost $2n/(r(j-1))$ on separated rescaled bands, including both endpoint unitary terms. The first two band bounds sum to $2+2^{N+1}$. The rest cost at most $4\cdot3^N(2n/r)^n$, giving exactly $K_N-2$. For the projection $A$ one has $A\operatorname{Dom}Y\subset\operatorname{Dom}Y$ by the spectral theorem for $|Y|$. Symmetry moves $Y$ from $A\psi$ onto $\psi$, giving probability at least $(4K_N)^{-2}$. From $|Y|\ge(M/4) A$ on its range, the vacuum norm is at least $K_N\eta_N M$. This bound uses the actual fixed-energy point compression along the same phase.

## Finite cap and powers

In the truncated argument even a band straddling $B$ can be put in the remainder. For $j+1>B/s$ and small $s$ use $1+(j+1)s\le (1+1/B)(j+1)s$. The sum is $O_{B,k}(s^p(B/s)^{p-k+1})=O_{B,k}(s^{k-1})$ at $k>p+1$. Taking $k>6$ makes it negligible relative to $M(s)\ge c_0s^5$, with the test and its derivative order fixed before the limit. The vacuum comparison has slack to absorb this remainder at fixed $N$ even if $\eta_N$ is very small. This step does not estimate the remainder as a proportion of the potentially much smaller vacuum norm.

The maximum of $x^N e^{-2\sqrt x}$ is $N^{2N}e^{-2N}$ on $x>0$. For $x<1$ monotonicity bounds the point compression by $M(a)$. The positive integral dominates $(2x)^{-2N}V(ax)^2$ for $x\ge1$. Thus the constants $u_N,c_N$ follow exactly. The tail above $B$ in the angular estimate, weighted by $e^{-2\sqrt x}$, is uniformly $o(a^5)$ by the fixed polynomial bound. A near maximizer for the cap of order six satisfies $M(s)>(u_6/2)s^6/a$. Boundedness of $M$ on $(0,B]$ forces $s=O_B(a^{1/6})$, so the sequential finite-cap argument applies. Its two factors of $1/2$ give the claimed $\gamma$ after squaring.

With $B=1$ in reference units, the explicit constants have negative logarithms bounded by $C(N\log N)^2$. This uses the untruncated estimate, which holds at every $a$ and permits a variable $N$ without an onset depending on $N$. For $N$ and $D$ as chosen, both $(N\log N)^2$ and $D$ are $O((\ell\log\ell)^{2/3})$. The contribution for $x\ge e^D$ is at most $C(1+s)^p e^{-20\ell}$ by monotonicity of the polynomial envelope. This is eventually smaller than the lower bound of order $\exp(-5\ell-o(\ell))$. The vacuum curl has at most two spatial momentum factors of norm at most $s$, one in each summand, giving $V_D(s)\le 2s V_J(s)$.

## Exact controls

Run **python3 work/infrared-resume/curl_local_check.py**, SHA-256 **7e360aa56e4331c3ac2795d6988ca7cbb4a97e9b0e323f0c5b9600403b5da556**. Passed 1,024 band comparisons, 16 rare-projection normalizations, 77 cap and tail controls and 1,088 positive-weight inequalities. The endpoint exponent five in the finite cap would permit maximizers at the fixed upper endpoint for $M(s)=s^5(1+s)$, and the tail sum at derivative order six can have order $s^5$ even at growth exponent zero. These checks distinguish both strict exponent choices.
