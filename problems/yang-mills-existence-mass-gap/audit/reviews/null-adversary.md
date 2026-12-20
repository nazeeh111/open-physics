# Null-pair support, independent review and stronger proof

**Decision.** The candidate in PLAN at 18:31 works. There is a shorter deduction from the fixed-frequency result, and a stronger direct proof. The direct proof below removes the entire light-vacuum lower hypothesis, including the rotation charge, local net, compression comparisons, spectral disintegration and power estimates. It uses only the physical representation subsection of null-pairs.tex. I checked this as a mathematical argument. It gives no Wilson rate estimate.

## Stronger proof by a second complex variable

Keep the diamond and the resulting thin exclusion of the draft. Assume a missing nonparallel pair, and use the resulting fixed positive constants \(B,v_0,\kappa\). Take e.g. \(L=10\) and fix \(s>0\) with \((L+2)s<\sqrt{v_0}\), \(2(L+2)s<B\). For small \(r>0\), take any exterior unit vector supported in
\[
 s\le p^0\le2s,\qquad p^2\le\kappa s^2 r,
 \qquad \widehat{\mathbf p}\in C
\]
for one of finitely many small closed caps covering the sphere. Set \(b=s\sqrt r\). Fix just one direction \(n\) satisfying \(|n\cdot e|\le1/2\) for all \(e\in C\). Use both signs of this direction only.

For \(A=J(f)\) with any real test of compact support, let \(d_j,Q_j,F_\pm\) be the draft commutator, charge and half-time Fourier transforms. The two holes of Lemma zeros hold. The first covers real \((sz,\pm s\sqrt{z^2+r}\,n)\), \(|z|<L\), locally for this fixed \(r\). The second covers fixed real neighborhoods of \((4.5s,\pm4.5s n)\), independent of \(r,\psi\) and \(A\) of this form. In fact the first term has energy at most \(2s\). For the second, a near-null vacuum momentum \(q\) in the stated angular patch has \(s^2<-(p-q)^2<(8s)^2\) and \(q^2\le s^2\). Thin exclusion kills the entire block of \(A^*\) there. We use a common real neighborhood and both signs.

For \(w\) close to \(r\) let
\[
 G(z,w)=\tfrac12\sum_{\pm n} F_{\operatorname{sgn}\Im z}
       (sz,s\sqrt{z^2+w}\,(\pm n)).
\]
Near \(w=r\) this is a joint holomorphic germ for all \(|z|<L\). For real \(z\) use the first hole and distributional edge-of-the-wedge. For nonreal \(z\) both evaluations are in the appropriate tube at \(w=r\). At a zero of the radicand the symmetrization is an even analytic function of the root, so it descends. Germs agree by uniqueness. Write \(a_h(z)=[(w-r)^h]G(z,w)\). These are holomorphic throughout \(|z|<L\), even though the first hole has no prescribed thickness.

**Global coefficient bound.** For \(z=x+iy\) off the real line, \(|z|<10\), take \(|w-r|\le c r |y|\) with e.g. \(c=1/100\), \(0<r<1\). The identity
\[
 y^2-(\Im\sqrt{z^2+w})^2
 =\frac{2y^2\left(\Re w-(x/y)\Im w-(\Im w)^2/(4y^2)\right)}
 {|z|^2+\Re w+|z^2+w|}
\]
gives tube depth at least \(c' s r |y|\) since the parenthesis exceeds \(r/2\). In particular the branch points cause no losses. The bounded causal commutator gives a bound \(C_{A,s,\psi}(r|y|)^{-4}\) by the support volume estimate. Cauchy in \(w\) yields
\[
 |a_h(z)|\le C_{A,s,\psi}(r|y|)^{-4}(c r|y|)^{-h}.
\]
Apply disk submean to \(\log |a_h|\) on disks of fixed radius \(1/2\), ignoring the real line of area zero. The negative logarithm of \(|y|\) has uniformly bounded positive-part integral. Consequently for \(|z|\le 9\)
\[
                |a_h(z)|\le C_{A,s,\psi,r}(K/r)^h
\]
with \(K\) fixed independently of \(r,\psi,A\). The factor \(r^{-4}\) can stay outside the exponential in \(h\).

**Local coefficient bound.** The second hole gives fixed complex neighborhoods by [Bros and Moschella, Theorem A.3, p. 49](https://arxiv.org/pdf/gr-qc/9511019#page=49). Their theorem gives a tuboid for *every* pair of functions with the specified domains and matching boundary values. The two full opposite cones have full convex hull, so this gives a common complex neighborhood independent of the functions. Restrict to a smaller fixed closed disk \(D\) about \(4.5\) in \(z\) and \(|w|\le 2\rho\) about zero for sufficiently small \(\rho>0\), using the two local square-root branches there. At \(w=r\) the continuations agree with the germs by the defining tubes and uniqueness. For \(r<\rho\) Cauchy gives
\[
                   |a_h(z)|\le C'_{A,s,\psi,r}\rho^{-h}
                       \qquad(z\in D).
\]
Only the radius needs to be common. All prefactors may vary with the vectors, the word and the scale.

**Filling the tip.** Two constants in \(\{|z|<9\}\setminus D\) give a fixed \(\theta>0\), the positive minimum of the harmonic measure of \(\partial D\) on \(|z|\le1\), with
\[
 \sup_{|z|\le1}|a_h(z)|
   \le C''_{A,s,\psi,r}
             \left((K/r)^{1-\theta}\rho^{-\theta}\right)^h
\]
for small \(r\). The Taylor series is therefore holomorphic for \(|z|<1\) and \(|w-r|<(r/K)^{1-\theta}\rho^\theta\). Crucially the radius exceeds \(2r\) for all sufficiently small \(r\), independently of the word and vector. This yields one function holomorphic near \((0,0)\).

For each fixed \(z=\pm i t\), \(0<t<\sqrt r\), the germ at \(w=r\) agrees with the respective tube expression all the way down the real segment to \(w=t^2>0\). Indeed the original tube expressions are analytic locally about each positive \(w\) for that nonreal \(z\), including the zero of the radicand by evenness. Uniqueness along the segment suffices, with no gluing at real \(z\) for the smaller lengths. The result at \((\pm i t,t^2)\) is thus \(\pm Q_j/(st)\) by the zero-spatial-frequency charge law. Holomorphy near \((0,0)\) forces \(Q_j=0\). This argument fixes \(r,\psi,A\) first and only then takes \(t\downarrow0\).

**Two applications.** First, with \(A=J(f)\), pick a real approximate identity whose Fourier transform stays away from zero on the fixed bounded energy shell. Vanishing for all exterior vectors and all \(j\) kills the projection of \(J(0)\Omega\) on the displayed cut, since \(|\mathbf p|\) is bounded below there. Take the finite union over caps at one common small \(r\). This gives a true vacuum hole on \(s<p^0<2s,\ p^2<\kappa s^2r\). On any such open region the single-component vanishing implies all stress components vanish by the same open-frame argument as for spacelike blocks. The only potentially remaining metric multiple vanishes by conservation against the vacuum at nonzero energy. Covariance of the union of vacuum supports now excludes every nonzero momentum of invariant mass below \(\sqrt\kappa\,s\sqrt r\), including all nonzero null momenta. Centering removes zero.

Second, allow *any* compact word \(A\). The first hole is unchanged. The second now holds uniformly because the vacuum stress itself has an invariant mass gap, while the first term still has time frequencies at most \(2s\). The second hole may be smaller. Choose a new sufficiently small \(r'>0\) after fixing it and uniform across all words by Theorem A.3. The same argument gives \(Q_j=0\) for all words and all exterior vectors in the new cut. By totality and boundedness of spatial generators there, the entire spectral projection on this new cut is zero. If \(m=0\), positive spectral points arbitrarily near zero can be boosted to energy \(3s/2\), with invariant masses unchanged and arbitrarily small. This contradicts that open spectral hole.

This proves the null-pair implication with only the local physical hypotheses. It avoids invoking any lower bound on the vacuum weight, singular or otherwise. The common complex radius in the second hole, the exponent strictly below one in the global-to-local coefficient comparison, and holding the exterior vector fixed during continuation to the tip are essential.

A purely elementary variant takes \(L=16\), estimates the global coefficients on \(|z|\le15\), and applies Hadamard's three-circles theorem about \(4.5\) with radii \(\operatorname{rad}D,6,8\). The weight of the first bound is \(\log(8/6)/\log(8/\operatorname{rad}D)>0\). The radius-six disk contains \(|z|\le1\). The same \(c=1/100\) works since \(1-16c-16c-c^2/4>1/2\). This avoids computing any harmonic measure.

## Short proof from the earlier result, and sharper propagation

The sign and domains of the draft's endpoint propagation lemma are correct. [Bros and Epstein, Property A, pp. 9–12](https://arxiv.org/pdf/hep-th/0204118#page=9) applies to full tubes and a neighborhood of the open straight timelike segment. The boundary values after completion agree in the open diamond, as in their interpretation directly following the theorem. The draft's compact-arc chord argument correctly converts this to a timelike arc, and works also on the arc with order and signs reversed. A single small exterior neighborhood works by compactness for the entire arc. The diamond itself, unlike a complex continuation radius, is independent of the exterior vector and compact word. The plateau multiplier supported in the spacelike part gives a bounded row by the compact input cutoff. Totality then recovers the point block. These points exclude the main possible failure modes, namely using bare zeros on a surface, applying Property A with just endpoints, or recovering a bounded row from vanishing on a word-dependent patch.

The following light-cone calculation simplifies the geometry, including at null endpoints. Write \(k=p-q\), \(k^2=-b^2\), choose the spatial axis along \(\mathbf k\), and let \(k_+=a>0\), \(k_-=-d<0\), where \(x_\pm=x^0\pm x^1\). Then \(ad=b^2\), \(p_+=q_++a\), \(p_-=q_--d\), with common transverse momentum. At length \(B>0\) use the timelike arc
\[
 K_+=x,\quad K_-=-B^2/x,\quad K_\perp=0,\qquad x>0.
\]
Here plus and minus denote coordinates. Let \(x_* =\max(a,B^2/d)\). Choosing one endpoint just above \(x_*\) and one below \(\min(a,B^2/d)\) puts \(k\) strictly in the open diamond. Along the arc \((q+K)^2\) increases. Its limiting upper value at \(x_*\) is
\[
 U_B=\begin{cases}
 p^2+(B^2-b^2)p_-/d,& B\ge b,\\
 p^2+(b^2-B^2)p_+/a,& B\le b.
 \end{cases}
\]
If the starting pair is supported, the endpoint lemma guarantees a supported point on each such compact arc. Let the upper endpoint decrease to \(x_*\) and take a subsequence with the lower endpoint fixed. This gives a supported pair \((q,p')\) at length \(B\), with \(q\) exactly unchanged and \(p'^2\le U_B\). This conclusion uses neither charge nor a vacuum lower estimate.

In the rest frame of \(p+q\) the transverse components are zero, so \(p_-\le p^2/a\). For \(B\ge b\) this gives \(U_B\le (B/b)^2p^2\). Thus in the draft one may take any \(\kappa>0\) with \(\kappa B^2<v_0\). No perturbation of null vectors is needed.

One can now apply the previous fixed-frequency theorem alone. Take supported pairs \(q-p=(\tau,\sqrt{\tau^2+b^2}\,n)\) with \(\tau>0\) fixed, \(b\downarrow0\), \(p^0\to0\). The theorem gives this for one subsequence. In the frame of these pairs use the axis along \(p-q\). Then \(d=\tau+\sqrt{\tau^2+b^2}\ge2\tau\), so
\[
 q^2\le(p^0)^2+2p^0(\tau+\sqrt{\tau^2+b^2}),\qquad
 U_B\le (p^0)^2+B^2p^0/\tau .
\]
Both go to zero. The supported pairs at length \(B\) therefore converge, after taking canonical rest-frame representatives, to the missing null pair's orbit. This proof only needs one fixed-frequency sequence with input tending to zero at any rate. There is no need to extract an exponent. Alternatively apply the same rest-frame bound directly to Proposition light of fixed-frequency.tex, where \(p^2/b^2\le s^2\) and \(q^2\le (L+2)^2s^2\).

The closure adds every collinear future null pair and pairs with one or both endpoints zero as limits. No assertion about an actual null projection or a pointwise density follows. For any spacelike difference, boosts orthogonal to the spatial axis in its zero-time frame also give the full interval of input energies from the edge to infinity, by moving the common transverse momentum continuously.

## Quantitative massive consequences

The two-variable proof has universal radii after rescaling. This gives a useful statement when \(m>0\). Suppose at length \(B\) there is no supported pair with both squared masses below \(V>0\). Write \(L=16\),
\[
 s=\frac{\sqrt V}{4(L+2)},\qquad
 \kappa=\min\{1/4,V/(2B^2)\}.
\]
There is no need to require \(s<B\). For the shell and angular-strip exclusions at lengths \(b\le B\) use the rest-frame bound above. For \(b>B\), use the other branch of \(U_B\) in the original frame. It is at most \(p_+q_-\le4p^0q^0\le8(L+2)s^2<V\), because the exterior has \(p^0\le2s\) and the other leg has \(q^0\le(L+2)s\). This covers both uses of the thin exclusion.

After dividing momenta by \(s\), the first application has the same two fixed real patches for every theory and scale. All coefficient radii above are universal, even though their prefactors need not be. Fix a common small \(r_*\) accordingly. The result is a vacuum stress gap of at least \(M_0=s\sqrt{\kappa r_*}\). For the second application use \(s'=M_0/10\) and the same \(\kappa\). The rescaled strip stays below the stress gap, with a uniform neighborhood. Decrease \(r_*\) if needed so it serves both applications. Then
\[
                m\ge s'\sqrt{\kappa r_*}=s\kappa r_*/10 .
\]
This bound has a numerical, possibly tiny, common constant. It uses only the local physical hypotheses. By taking the contrapositive, supported pairs exist at each \(B\) with
\[
             \max(p^2,q^2)\le C\big(m^2+(mB^2)^{2/3}\big) .
\]
For the ordered system one has the stronger input \(M_2\le2m\) from ordered-fields.tex, under its additional Euclidean Ward and slab assumptions. The first application alone then gives \(2m\ge M_2\ge M_0\) since every stress component has the vacuum hole. The conclusion improves to
\[
             \max(p^2,q^2)\le C\big(m^2+mB\big).
\]
These follow by splitting \(V\ge B^2/2\) and \(V<B^2/2\) in the definition of \(\kappa\), enlarging the universal constant to make the exclusion impossible. This compares masses in the support and does not lower-bound any matrix element.

The order \(mB\) cannot generally be replaced by \(m^2\) for \(B\gg m\). Take the even vacuum sector of a free real scalar of mass \(\mu=m/2\) with its Wick stress. Even local words generate this sector. A spacelike transfer of a quadratic field can only replace one on-shell constituent by another. The creation and annihilation terms have timelike transfer. At least one spectator remains, of total future momentum \(h\) with \(h^2\ge\mu^2\). Write \(p=h+a,q=h+c\), \(a^2=c^2=\mu^2\), \((a-c)^2=-B^2\). Then
\[
 \max(p^2,q^2)\ge\tfrac12(p^2+q^2)
   =h^2+\mu^2+h\cdot(a+c)
   \ge 2\mu^2+\mu\sqrt{4\mu^2+B^2}.
\]
The inequality survives closure and is attained in support by one spectator at rest with active momenta \(\pm B/2\) in its frame. Although a particular mixed component may vanish at the symmetric point, nearby wave packets with a nonzero replacement coefficient suffice. This rules out forcing both endpoints exactly on the physical massive threshold. It is also a control against confusing the full scalar vacuum sector with its even restriction.

## Check of the 18:44 Chebyshev proof

I read the updated plan after independently deriving the Taylor proof above. The Chebyshev argument is valid and shorter. At fixed positive \(\mu\), the compact interval of real \(w\)'s yields joint local holomorphy along that interval by the tubes, root symmetrization and local gluing. The same compactness on a slightly smaller closed \(z\) disk gives the finite prefactor needed for all the coefficients. Local boundedness of the original real neighborhood alone would not give the required common complex radius, but Bros and Moschella's Theorem A.3 does. On the smaller \(z\) disk, subtract the Taylor polynomial in \(w\) of degree \(j-1\) before integrating against the \(j\)th Chebyshev mode. The resulting geometric estimate is uniform for all sufficiently small \(\mu\). On the outer disk boundedness of each coefficient suffices, with the prefactor free to depend on the actual vectors and \(\mu\). Three circles then interpolates. For the normalized interval, the logarithm of the ellipse parameter through zero equals
\[
 \operatorname{arccosh}\frac{\delta+\mu}{\delta-\mu}
   =2\operatorname{arctanh}\sqrt{\mu/\delta}.
\]
For example \(\mu=\delta\tanh^2(\theta\log(2)/8)\) gives the desired strict slack. The Chebyshev series converges normally on a complex neighborhood of the entire segment from zero to \(\delta\). It agrees on the initial real interval by uniqueness of the continuous cosine expansion. After substituting \(z=\pm i t,w=t^2\), use the one-variable identity theorem on the component containing \([0,\sqrt\delta]\), multiplying by \(t\) first. No assumption on the gap at smaller real shells enters. The use of fixed \(s'=M/10\) for the second stage as in the plan is sound. Arbitrary words do not invalidate the common radius because the full tubes and the second real patch are fixed.

## Sharper massive theorem through the analytic Jost–Lehmann–Dyson domain

This independent argument strengthens the massive conclusions above. It also supplies the factor two without adding Euclidean hypotheses. Use the analytic completion result of [Bros, Messiah and Stora, Journal of Mathematical Physics 2 (1961), 639–651, especially §IV, p. 648](https://doi.org/10.1063/1.1703750), checked against [the original journal text](https://electronicsandbooks.com/edt/manual/Magazine/J/Journal%20of%20Mathematical%20Physics/PDF/V02/JMP1961V02N05.pdf#page=10) and [Borchers, Theorem 1.4.6](https://www.esi.ac.at/preprints/esi773.pdf#page=11). The input is holomorphy in *both full tubes* with gluing over a region between two globally defined spacelike graphs. The complement of the resulting envelope is the closure of the union of complex hyperboloids \((k-u)^2=\lambda^2\) with real centers \(u\) and real \(\lambda\ge0\) whose real parts as loci avoid this region. This analytic version matters for compact words, whose commutators have a compact enlargement of causal support. An unqualified appeal to a distributional representation requiring exact cone support would not suffice.

Here and below a gap \(M>0\) means that the centered vacuum vectors of all three spatial momentum densities have invariant mass at least \(M\). One may replace them by the spatial curls throughout, or by a finite polynomial in the wave operator acting on the currents or curls, provided the polynomial is one at zero. Indeed each such operation preserves the two tubes and cannot enlarge the first term's support. The charge is recovered by integrating over space, for a curl by integrating against \(-x_i\) in component \(D_{ij}\) for fixed \(i\ne j\). Spatial Laplacians give zero against a constant or linear weight and time derivatives act on a constant charge. If gluing reaches zero the charge vanishes by testing with the scaled charge test as in spacelike-transfer.tex, with at most one additional power of the scaling parameter. The test is Schwartz away from the Fourier origin to every inverse power. Thus the same contradiction works for all these choices.

**First consequence.** Every such gap satisfies \(M\le2m\). Otherwise fix \(m<a<a'<M/2\), and take any exterior vector with compact spectral support in \(q^0+|\mathbf q|<a\). For \(k=q-p\), the first term of the commutator has \(k^0\le a-|\mathbf k|\) and the second has \(k^0\ge\sqrt{M^2+|\mathbf k|^2}\). Thus with \(r=|\mathbf k|\), the real gluing contains
\[
 a'-\sqrt{r^2+\eta^2}<k^0<\sqrt{M^2+r^2},
             \qquad 0<\eta<a'-a.
\]
For any avoiding hyperboloid its lower sheet lies below the lower graph and the upper sheet above the upper graph. This follows from connectedness and their signs at large spatial radius. Letting the radius tend to infinity in every direction shows
\[
              |\mathbf u|\le u^0\le a'-|\mathbf u|.
\]
At each fixed spatial point the two sheet values sum to \(2u^0\), so the lower one is at most \(2a'-M<0\). The complex closure also misses zero. Otherwise the centers are bounded by the preceding inequality and the masses are bounded by the equation at the approaching complex points. A limit hyperboloid would pass through zero and satisfy the same weak inequalities. Completion therefore gives a real gap about zero. The charge vanishes for all these exterior vectors and all compact words. By totality the indicated low cut has only zero spatial momentum. This contradicts the spectral threshold and boost covariance, also for \(m=0\), since a neighborhood of \((m,0)\) has nonvacuum vectors and a positive rest ray cannot carry a nonzero vector. This establishes the factor two for the vacuum currents, or for the curl and hence the spin-two edge when the decomposition is given.

**Second consequence.** Assume \(m>0\) and \(m\le M\le2m\) as above. For every \(B>0\) there is a supported pair with
\[
 q=(m,\mathbf0),\qquad (p-q)^2=-B^2,\qquad
        m^2\le p^2\le m^2+B^2(2m/M-1).
 \tag{*}
\]
The exact rest point is a support point, with no eigenstate assumption.

To prove this, use \(Q=(m,\mathbf0)\), lower graph \(h(r)=m-\sqrt{m^2+r^2}\) and upper graph \(g(r)=\sqrt{M^2+r^2}\). Put
\[
 R=\sqrt{B^2+B^4/M^2},\qquad
 t_*=-B^2/M=M/2-\sqrt{(M/2)^2+R^2}\le h(R).
\]
First there is a supported pair \((Q,Q-k)\) with \(|\mathbf k|=R\) and \(t_*\le k^0\le h(R)\). Suppose the whole compact segment, including directions, were missing. It is strictly spacelike. By closed support, absence for all components persists in a thickening with exterior near \(Q\). Subtract the scalar vacuum expectation from each word \(A\), leaving the charge unchanged. For all exterior vectors confined to \(q^0+|\mathbf q|<m+\epsilon\) off the vacuum, with \(\epsilon\) sufficiently small, the first term has
\[
 k^0\le h(r)+\epsilon
\]
because every nonvacuum intermediate momentum has mass at least \(m\) and \(\sqrt{m^2+r^2}\) is 1-Lipschitz. Their exterior points tend uniformly to \(Q\) as \(\epsilon\to0\). Hence gluing holds between \(h(r)+\epsilon\) and \(g(r)\), and additionally at each \(|\mathbf k|=R\) throughout \(t_*-\eta<k^0<g(R)\), for a fixed sufficiently small \(\eta>0\).

Apply Property A to the vertical segments at radius \(R\). This enlarges the real gap to the region above
\[
 l_\epsilon(r)=\min\big(h(r)+\epsilon,\ t_*-\eta+|r-R|\big)
\]
and below \(g(r)\). Indeed for every extra point the upper diamond condition follows from \(h(r)+|r-R|\le\max(R,m-R)<g(R)\) with room for small \(\epsilon\). To ensure strictly spacelike smooth graphs convolve \(l_\epsilon(|\mathbf k|)\) with a smooth nonnegative mollifier of radius \(\epsilon\), add \(2\epsilon\), and mix with \(h(r)+3\epsilon\) in proportions \(1-\epsilon,\epsilon\) in fixed units. The resulting lower graph is above \(l_\epsilon\), below \(h+3\epsilon\), has gradient norm strictly below one, and converges to \(l_0\) locally uniformly. It stays below \(g\).

For each small \(\epsilon\) the analytic envelope must fail to contain zero, since otherwise the charge argument annihilates every nonvacuum vector in this open cut, whereas \(Q\) is in the spectral support by the definition of \(m\) and covariance. Thus there is an avoiding hyperboloid through zero, including a possible limit hyperboloid. The bounds at infinity give \(|\mathbf u|\le u^0\le m+3\epsilon-|\mathbf u|\), which again justify compactness even for complex closure points. Pass to a limiting hyperboloid as \(\epsilon\downarrow0\). The lower sheet passes through zero and is bounded above by \(l_0\le h\), the upper sheet lies above \(g\). At zero their sum gives \(u^0\ge M/2>0\). Tangency of the lower sheet to \(h\) at the spatial origin forces its gradient \(\mathbf u/u^0\) to vanish. Thus \(\mathbf u=0\) and \(\lambda=u^0\). At radius \(R\) its lower value is
\[
 u^0-\sqrt{(u^0)^2+R^2}\ge t_*> l_0(R),
\]
a contradiction.

For the supported pair just obtained use the light-cone arc with \(k'=p-Q=-k\). Its length \(b\ge B\) and plus coordinate \(a=R-k^0\le X=R+B^2/M\). At length \(B\), the second branch of the arc bound yields a supported pair with \(Q\) unchanged and other squared mass at most
\[
 (m+a)(m-B^2/a)\le(m+X)(m-B^2/X)
       =m^2+B^2(2m/M-1).
\]
The monotonicity follows by differentiating in \(a>0\). This proves (*). For the even scalar example, forcing one endpoint exactly at threshold fixes its spectator and active particle both at rest. The other squared mass is then \(m^2+B^2\), attaining (*) with \(M=m\).

**Removing isolated vacuum shells.** If the vacuum stress spectrum has only finitely many squared masses \(\sigma_i>0\) below any prescribed \(M^2<(2m)^2\), apply (*) to \(\prod_i(1+\Box/\sigma_i)J\). Each wave operator acts on the vacuum spectrum as minus the squared mass. This preserves the charge and the support inclusion. Taking \(M\uparrow2m\) and using closure forces both masses exactly \(m\) at each spacelike difference, hence all pairs on that mass shell by Lorentz invariance. Compactness at fixed \(Q\) follows from \(p^0=(p^2+m^2+B^2)/(2m)\). The same reasoning applies to the curl if only its discrete low shells have this property. This last conclusion needs the indicated spectral condition. The even scalar has a continuum starting at \(m\) and shows the limitation.

### Shorter verification of the massive argument

There is a direct test avoiding limits of centers. If the real gluing region between the spacelike graphs contains \((t,\pm Rn)\) and \((T,0)\), with
\[
                -R<t<0,\qquad T=t-R^2/t>0,
\]
then the analytic Jost–Lehmann–Dyson envelope contains zero. Under the lift \(k\mapsto(k^2,k)\), the three lifted points have barycenter zero with positive weights \(\lambda/2,\lambda/2,1-\lambda\), \(\lambda=T/(T-t)\). The barycenter is interior to the convex hull because each of the three points varies on an open patch of the lifted surface and the tangent spaces at two distinct points already span the ambient five-dimensional space. Equivalently, for every avoiding hyperboloid the polynomial \((k-u)^2-\lambda_0^2\) is negative on the gap, and its value at zero is the same convex combination of its values at the three points. Center compactness as above handles limiting complex points. This is the lifted convex hull in the original paper, §IV, p. 648.

In the factor-two proof take \(R\) large, \(t=a''-R\) with \(a'<a''<M/2\). Then \(T\to2a''<M\) and both required times are strictly inside the glued region. In the rest-endpoint proof take \(t\) slightly below \(t_*\) inside the added interval. The function \(t-R^2/t\) is increasing, has value \(M\) at \(t_*\), and stays positive. Hence \(T\) is strictly inside the original gap at radius zero for sufficiently small \(\epsilon\). Both proofs now end immediately by charge annihilation. This version uses no tangency calculation.

The factor-two result applied to the manuscript's first charge test gives
\[
      m\ge \tfrac12 s\sqrt{\kappa\mu}.
\]
Keeping its original \(s,\kappa\), this is \(m\ge \sqrt\mu\,B\min(1,\sqrt{v_0}/B)^2/(128\sqrt2)\). With the extended arc argument one may use \(s=\sqrt{v_0}/32\) for every \(B\), since \(8(12+2)/32^2<1\). This gives the two-regime bound \(m\ge c\min(\sqrt{v_0},v_0/B)\), without any Euclidean assumption. Thus the order \(m^2+mB\) for the smallest available common squared-mass ceiling holds on the local real-time inputs alone.

## Checks and scope

The reviewed manuscript snapshot has SHA-256 4c44ed7dd88b57497ba17faf86156beb0c64743eb4cdcef878a0be4db52fa1a3. The completed Chebyshev version uses \(L=12\), ball radius \(1/20\), \(s=\min(B,\sqrt{v_0})/32\), \(\kappa=\min(1,v_0/B^2)/8\). The two tests and the coefficient, charge and scale constants agree. In particular the ordinary two-test bound has denominator 2560, and the sign of each half-line transform agrees with the stated Fourier convention. The thermal orbit margin follows by the given rationalization for \(v_0\le B^2/2\). The real disintegration of the Wilson measurement and its strict rate remain separate questions.

The supporting files were checked against Stack+ packet 03f5111b2fcf0bca5e5f2a9575bea742ddafe401d5952dd4143a08090d4cb2c1 at the project root. Its integrity and then-current inputs passed. Later diffs to bounded-transfers.tex and fixed-frequency.tex clarified hypotheses, limits and review credit. None changed the arguments used here. The specialized Stack+ tool search returned no matching analytic continuation method.

Run `python3 null_pairs_stress.py` from the problem directory. The run passed 972 endpoint-arc cases, 540 angular cases, 1288 complex-tube cases, 12 Taylor and 12 Chebyshev radius cases, 36 massive kinematic and spectator cases, and 780 massive completion cases. Negative controls include a nonzero common transverse momentum, colliding angular directions, a missing imaginary-depth factor, a shrinking local analytic radius, and a Bernstein ellipse that misses zero. These are deterministic finite calculations. The support and analytic theorems require mathematical review and cannot be certified by these controls.
