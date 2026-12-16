# Energy weights and the local projection

I verified Stack+ packet 9b36be2ea71cf8415773d79e0421755f1fe723612762557be2da960441d734fc under work/infrared-resume, source heat-introduction.texpart SHA-256 a450517eef1c3fae6ec8a1005a78e101b9c8c5c169dc1d1cfdb1faf86b6d2302. I checked Theorem 1.1 and Section 2, using the detector probability estimate and the angular criterion already reviewed separately. These claims pass under their hypotheses.

## Effect probabilities and the summation loss

With $L$ large put $b=\epsilon L^{1/3}s$ and require $L\ge\epsilon^{-3}$. Then $b\ge s$ and $C_1(1+b/s)^3\le 8C_1\epsilon^3L$. Taking $8C_1\epsilon^3\le1$ lets the detector estimate apply at $b$, still at the original radius $1/s$. Compression norms are increasing for effects, so $q\le e^{-L}$ implies $p_0\le 8e^{-c\sqrt\epsilon L^{2/3}}$. This excludes $q=0$ and inverts to the stated power $3/2$ with universal constants.

The derivative of $v/\log(e+v)$ is positive and bounded above by $1/\log(e+v)$. For $j\le(e+u)^8$ the increment of $\phi$ is at most a fixed multiple of $\delta(1+u^2/\log^2(e+u))$, since the additional argument is at most $C\log(e+u)$. For larger $j$, the exponent $O(j^{3/8})$ is dominated by $c\sqrt j/2$ outside a fixed finite range. The summation is uniform in $\delta$ and in the stated range of $\lambda$.

As a discriminating check, applying the detector bound at the original energy $s$ would give only a squared logarithm. The resulting term $d^2$ fails the required absorption because $d^2/\phi(u)=\delta u/\log(e+u)$ diverges. The actual argument gives $d^{3/2}/\phi(u)=\sqrt\delta$, allowing absorption with constants chosen before any energy or degree.


## Domain and the universal rate

The law of the time sum is compactly supported by absolute convergence. Differentiating its first $n$ interval factors once each costs the product of their total variations, $C^n(n!)^2$. The bounded spectral blocks allow norm differentiation and the inverse energy-difference map gains $(j-1)^{-1}$ after rescaling by $s$. Optimization of $n$ makes the gain $4^{-n}$, bounded by $C e^{-c\sqrt j}$. The two initial blocks are included by increasing $C$. On the vacuum the matrix-element calculation restricts the input to the zero-energy line and uses $V$, without requiring an a priori finite norm at the point.

The closed symmetric realizations contain bounded-energy vectors by assumption. The spectral projection of the absolute value preserves the domain by spectral calculus. Thus moving $Y$ to the bounded-energy test vector in the projection estimate uses symmetry only. The band sum on the left of the operator comparison uses $\lambda=1$, while the vacuum side uses $\lambda=1/2$. Their difference in exponents yields the negative half of $\phi$ needed after the probability estimate. Polynomial growth assures the suprema are finite, with no degree-dependent constants in their comparison.

The rotation criterion has the same open energy cutoff and acts on the three curl components. On $x<1$ one uses monotonicity. For $x\ge1$ the ratio $e^{-2\sqrt x}/\mathcal W(x)$ is bounded by an absolute constant once $\delta$ has been fixed. The square of the weighted vacuum supremum is bounded by the integral of the positive sum measure, so $c_0$ is universal. A gap allows the same integral to vanish after normalization by $a^{10}$, using any decay power larger than ten and the degree of the cumulative energy measure.

Finally $R=K\ell^{1/3}\log\ell$ gives $\phi(R)/\ell\to27\delta K^3$. Choosing $27\delta K^3>24$ leaves a margin past the required exponent $10$ after division by two. On $y\ge R$ use monotonicity of $\phi(y)/y$ at large arguments and $pR=o(\ell)$, so a fixed theory's growth factor affects only the onset. This tail is $o(a^5)$ while on the rest of the supremum $V(ae^y)\le V(s)$. The factor $e^{-1}$ in the heat norm at $h=1/s$ and the numerical coefficient $c_1$ can be absorbed into the asserted exponent. The single-scale implication at the end follows with the stated strict inequality and the weak tail bound.
