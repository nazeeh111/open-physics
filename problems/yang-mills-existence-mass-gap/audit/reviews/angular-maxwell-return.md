# Alternate Wilson sequence and the shifted determinant

I verified Stack+ packet c0872ea0176b117424cb3fb024d9886c8b76a9ba11bc5da5a2c05f20eeaff2e7 under work/infrared-resume. The last two paragraphs of angular-ground.md, SHA-256 4939c4a144aed46294986d89e32f08769720ac281063798ebee52fcad3759b4f, agree with Section 5 of wilson-maxwell.tex, SHA-256 a81640a50ccbe6c6109c4e00e4bbce1159ca2a3059677365fbc5678afe120426, and Theorem 1.1 of wilson-zero-modes.tex, SHA-256 480e0b93c4be050d3f56bd9db941d56a4c2f99bdaef580ccfc935a28da944e20.

The diagonal choice can impose the required relative errors and growth inequalities simultaneously since each step uses a finite family of shapes and shifts. At one time step there are $3L^3$ normalized temporal convolutions. Restoring their common factor and taking $M$ powers produces $z_\beta^{3V}$ with $V=L^3M$. The error in the ground logarithm over this duration is $O(V\beta^{-1/3})=o(1)$ under the stated faster growth. The Gaussian Laplace error $O(V/\beta)$ is smaller. The remaining scalar is
\[
 \frac{\pi^3}{4}(2\pi)^{-3/2}(2\pi^2)^{-1}
                 =\frac1{2^{9/2}\sqrt\pi}.
\]
The power of $V$ multiplied by $M^{-6}$ gives $(L/M)^{9/2}$. Factoring each determinant term as $\exp(M\omega)|1-\exp(-M\omega+\mathrm i\theta)|^2$ cancels the oscillator exponential exactly, leaving the power $-6$ on the modulus. As a check, the unshifted quotient at lengths $M,M,2M$ has constant $2^{9/2}$ times the above scalar, namely $1/\sqrt\pi$, in agreement with the earlier entropy formula.

The fixed-$P$ limit of the product follows from the uniform lower bound on $L\omega_k/|k|$ on centered frequencies. The denominator product at temporal length $P$ becomes a fixed convergent product independent of $P$, hence disappears after taking its logarithm and dividing by $P^3$. The remaining logarithm has integrable size bounded by a constant times $1+|\log|p||$ near zero and decays exponentially at infinity. Dyadic shell sums yield the same tail control for the grids. The exponential series is absolutely integrable after summing coefficients, since its radial integral gives a multiple of $m^{-4}$. The integral of the $m$th undivided exponential with cosine is $t/[\pi^2 m^3(t^2+|\xi|^2)^2]$ by spherical integration, also at zero shift by continuity. Summing with factors $6/m$ gives $\pi^2 t/[15(t^2+|\xi|^2)^2]$. This is a relative logarithm per spatial volume. In particular the unshifted full trace diverges at each fixed period along this alternate trajectory.

Run python3 -IB work/trace-resume/angular_maxwell_check.py, SHA-256 cb00ba2f5a071408f45a1724e3a9830e16908b2b6bbaf130d45a05dcfccb8440. It tests 26,117 finite determinant reductions, detects 11,282 incorrect powers and checks 16 angular series numerically. The pressure sign criterion and its hypotheses on the calibrated sequence are separate.

## Final Section 5 comparison

I verified Stack+ a99009204699097bfc7e14161f1ae8108dfd7f100964f32c7c18d6a41a239e04 in work/infrared-resume and rechecked pressure-chords.tex SHA-256 0678bc0aa036d5d7a1d6ecab001a4527ec887de13bcc292153822179abd6060e. Section 5 preserves the determinant normalization and the single diagonal sequence for all listed shifts and periods. At fixed P the two neighboring integer powers control the unshifted continuum interpolation by monotonicity. Piecewise squeezing on a fixed compact positive interval gives uniform convergence to a continuous profile at each stage. The coefficient 35+64(13/20)^4−99(13/15)^4 is strictly negative, bounded away from zero after fixing the sampling interval. Both sign fractions therefore vanish in the stated order of limits. The radial substitution uses b=0 in the relative pressure formula. The divergent full fixed-P trace remains explicit and this alternate sequence has no claimed match to the calibrated trajectory. The earlier exact and numerical controls still apply.


## Released typesetting

On 15 December I compared the reviewed packet a99009204699097bfc7e14161f1ae8108dfd7f100964f32c7c18d6a41a239e04 against the revised pressure-chords.tex SHA-256 fd632d9323436ed159943f840dad9dbc947f4cea18f3c563baeaf963428b807f. The only change moves the two scalar identities following the finite product to a display. Both identities have the same values, and the original verification applies.
