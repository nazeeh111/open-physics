# A stronger global bound by extending an angular test

Use the definitions, reduction to finite pieces and estimates in contact.md, up to equation (3). Two modifications give

    liminf summed relative perimeter / volume ≥ (251/250) (36π)^(1/3) > 4.8553

for the same class, including nonperiodic partitions with dispersed chambers. The first modification is a sharp constant for the stripe construction. The second uses the symmetry of the derivative of a convex transport potential.

## The stripes

In (2) take b=h/(2m) with m=√6−2. On [2n,2n+1] the normalized mismatch probability is at least m for n≥1 since

    n+s²/2 − m(2n+s) = (s−m)²/2 + (n−1)(1−2m) ≥ 0,   s=t−2n.

On the other half-periods the bound 1/2 still works, and below 1 the expression is t/2. Thus the coefficient of C h in (2) drops to 1/m=(√6+2)/2. In (3) the factor multiplying hD becomes (√6+2)C+1.

## The extension

Write t=|y|, n=y/t for t>0, q=4 and a=h/2. Work at first with the mollified functions f_i in section 4 of contact.md. They still take values in [0,h] and are 2-Lipschitz. Denote their restrictions to the unit sphere by φ. On the closed unit ball put

    F(y) = y [a + t^q (φ(n)−a)],       F(0)=0.

This field is C¹, with derivative aI at zero. In the boundary integral on each cell evaluate at y=T_i^ε. There, with the outward normal ν,

    ν·F(y) ≤ φ(n) + a(1−t^q)
           ≤ f_i(y) + (2+q a)(1−ν·y).

The bracket in the definition of F is nonnegative, 1−t^q≤q(1−t), and |n−y|=1−t. At y=0 the same last bound holds directly. Consequently the extra boundary cost compared to the old upper estimate is at most (2+qa)(D−B) in the limit.

In the divergence theorem write M=DT_i^ε, τ=tr M−3. The trace of DF(y) times M−I, using symmetry of M, is

    [a+(1+q/3)t^q(φ−a)] τ + t^q (M−I) : A,
    A=q(φ−a)(n nᵀ−I/3)+sym(n ⊗ ∇_sphere φ).

Here a colon between matrices denotes their entrywise scalar product, and sym takes the average with the transpose. The coefficient of τ is at least −qa/3. Its contribution to the normalized integral is therefore bounded below in the limit by −qa B/3 since the integrated negative part of τ tends to zero. The two terms of A are orthogonal, since the spherical gradient is perpendicular to n. Their squared norms sum to at most

    H² = q² h²/6 + 2.

For the second term, the transport estimate of section 3 of contact.md with the weight t^q gives

    limsup Σ ∫ t^q |M−I|_F / (3V) ≤ Φ_{2/(2q+3)}(B).

Indeed the normalized average of t^(2q) over each piece tends to 3/(2q+3) by the uniform target distribution in the unit ball. Apply Cauchy–Schwarz to t^q √τ₊ √(2+4τ₊/9) and bound the remaining t^(2q)τ₊ by τ₊. The unweighted linear term costs 2B/3 as before.

The term tr DF(y) remaining after replacing M by I converges in integral by dominated convergence. Its average on the unit ball is three times the spherical mean of φ, by the divergence theorem and the prescribed value of F on the sphere. This is exactly the spherical test already estimated in section 4. First pass to the limit in transport smoothing for fixed test smoothing. Then remove the latter by uniform convergence on the ball. The error bounds above are independent of that smoothing and of the sampled centers. Boundedness allows expectations, or one can take Fatou's lemma with a uniform lower constant. The only sums here have finitely many cells at fixed window.

## The endpoint

Keeping the upper wall estimate of (3) with the improved stripe factor gives, for some 0≤B≤D,

    h−M_h ≤ (4K/√3) Φ_{2/3}(B) + H Φ_{2/(2q+3)}(B) + qh B/6
            + 2√[2(1+D)(D−B)] + (2+qh/2)(D−B)
            + h[(√6+2)C + 1]D + h P(Q)/(3V).

Keep h=77/125, K=233/100, C=9/2. If D≤1/250 all terms are bounded above by replacing D by 1/250 at fixed B. The program angular.py uses 10,000 subintervals for B and the same integer radial bound as lower.py. The left minus the upper bound on the right without the window error exceeds 0.001239. Thus the inequality is impossible for sufficiently large cubes. The reduction and rescaling of contact.md complete the proof.
