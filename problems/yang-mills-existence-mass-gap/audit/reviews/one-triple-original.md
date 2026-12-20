# Independent review of the single stress three-point criterion

I reviewed Stack+ packet
`ca353fd6c6cf0bed63fb5e10409eccf6cfdf1568f2d1c00321c59cf142d0e5bc`.
The original three-point manuscript had SHA-256
`8f0560e82831accfa4ce23b5ae974105a22e3169515413162e9502c015ad8683`.
Line references without a filename refer to this snapshot. The integrity and current-file check passed. I checked the companion proofs and the specific external analytic and slab statements cited below. This is a mathematical review of an implication, with separate finite checks. It does not certify the external reconstruction or the interacting decay estimate.

## Decision

**The conditional criterion survives review.** The intended measurement takes a whole-word average before the square, removes both regulators at each fixed list of positions, and detects the lower edge of the sum of the two intermediate energies. A common gap gives strict exponential improvement over the cone. Conversely a missing nonparallel null pair forces a low-energy exclusion for the positive vacuum measure of the measured component. A second use of the charge law on all compact words transfers that exclusion to the full Hilbert space in each phase.

**Medium severity, repair the orientation step in the Wilson proof, lines 1124–1167.** The printed equality of squared linear combinations survives. The association of positions with the bra and ket needs one extra observation for complex coefficients. The positive-time convention in [OS/Slabs, lines 21–24 and 106–109](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Slabs.lean#L106-L109) puts the earlier slab on the left. The [ordered recursion, lines 38–45](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Fields/Tall.lean#L38-L45) and `ordered-fields.tex` 455–502 agree. Thus the printed positions put \(y\) on the left and \(x\) on the right. Write \(D_j\) for the limiting calibrated Euclidean triple after the factors of two have been removed. Hermiticity gives

\[
 D_j=(-i)^3\overline{A^0_n(z_j)}=i\overline{A^0_n(z_j)}.
\]

The observed \(D_j\) is real, being a limit of expectations of products of **real** calibrated clovers. Hence the averaged unfiltered \(A^0_n(z_j)\) is purely imaginary and \(D_j=-iA^0_n(z_j)\) for every \(j\). This common scalar disappears even when the \(c_j\) are complex. Conjugating only the \(A_j\) in a complex linear combination generally changes its modulus. The control in `readings()` detects this failure as soon as reality is removed. Stating the reality argument resolves the issue. Equivalently, place \(x\) at the earlier time \(-2t-nd-\theta\) and \(y\) at the later time \(2t+nd\) to obtain \(i A^0_n\) directly. Time reflection of all three clovers gives the same overall minus sign. The signs themselves are replaced by their conditional means before using odd parity.

**Remaining high-impact dependency, lines 1045–1077 and 1210–1227.** The stated Wilson conclusion needs the matched family and the strict infinite-volume rate. The denominator and finite-list comparison suffice for a fixed \(n\). They give no bound uniform in \(n\), no diagonal choice of mesh and volume, and no strict exponential improvement. An actual proof of the rate with the listed limits would settle the missing implication on that family. The snapshot explicitly leaves this open.

I found no further defect requiring a change in the theorem. The following are new consequences, tests of the proof, and limits of the argument.

## A deterministic reading at one offset per integer

The almost-everywhere result at lines 943–962 leaves a practical question. Every offset on the common grids could lie in a null exceptional set. There is a direct prescription which avoids any generic choice.

Enumerate a countable dense set \(z_0,z_1,\ldots\) of grid offsets in the box. For \(n\ge1\) put \(j(n)=v_2(n)\), the exponent of two in \(n\). Replace \(W_n\) by

\[
             \widetilde W_n=C^{-1}|A_n(z_{j(n)})|.
\]

**The limsup rate is identical.** This works for the two windows, for arbitrary bounded continuous filters with the same block formula, and for the unfiltered triple. The uniform upper bound in the manuscript gives one direction. For the other take any positive \(\lambda\) strictly below the new rate and put \(R=e^{-d\lambda}\). For each fixed \(j\), \(r=2^j,\ q=2r\), the measured integers in this class are exactly \(n=r+qk\), \(k\ge0\). For the compact distribution at that offset form

\[
      D_j(F)=T_{z_j}\big(x^r F(x^q)\big).
\]

It is supported in \([0,1]\) and \(|D_j(y^k)|\le C'R^r (R^q)^k\). The moment lemma gives support in \([0,R^q]\). On the strictly positive axis \(x\mapsto x^q\) is an invertible smooth map and \(x^r\ne0\). For a test \(f\) supported above \(R\), take \(F(y)=y^{-r/q}f(y^{1/q})\) there and extend by zero below the support. Thus \(T_{z_j}(f)=0\). The possible singularity of the inverse at zero never enters. Continuity in the offsets now gives the same vanishing on the entire box. The finite-energy recovery at lines 896–923 finishes the proof. A different constant depending on \(j\) in the progression estimate would also suffice.

For the **unfiltered** test there is no spatial quadrature. With the fixed reflected pair and one ordinary triple per integer, define

\[
 D_n=\lim_{\ell\to\infty}\lim_{N\to\infty}
           \frac{|Z_n(z_{j(n)})|^2}{b_t^3}.
\]

The measured rate \(-\log(\limsup D_n^{1/n})/(2d)\) equals \(\Lambda_0=2M_J\). In particular the common gap satisfies

\[
           \frac{\mu}{1280}\Lambda_0\ \le\ m_*\ \le\ \frac12\Lambda_0 .
\]

The first bound follows by transferring vacuum exclusion below every \(M<M_J\) to every phase and applying lines 540–568. The second follows from centering and the phase spectral thresholds. For two disjoint windows the deterministic schedule eliminates the offset average only. The convolutions defining those windows remain. The proof needs the data for all large integers, including the sparse classes. This is a theoretical reduction of placements, with no guaranteed finite stopping rule.

## A sharp heat multiplier bound

The polynomial prefactor in lines 864–877 can be removed. For a bounded \(S\) whose block support lies in \(E+E'\ge a\), with \(a<\infty\), one has

\[
              \|e^{-\tau H}S e^{-\tau H}\|
                    \le e^{-\tau a}\|S\|\qquad(\tau>0).
\]

For \(b<a\) the multiplier \(e^{-\tau|E+E'-b|}\) has norm at most one on operators. Indeed average \(e^{-iub}e^{iuH}S e^{iuH}\) against \(\tau\,du/(\pi(\tau^2+u^2))\), a probability with that Fourier transform. Finite spectral steps and dominated strong convergence work exactly as in the manuscript. On an open neighborhood of the support this multiplier equals \(e^{\tau b}e^{-\tau(E+E')}\). To apply the zero-block argument, represent the latter exponential on the positive half-line by a smooth extension on the left with integrable Fourier transform. The difference vanishes on that open neighborhood. This avoids any assumption about synthesis on the boundary \(E+E'=a\). Take \(b\uparrow a\). Empty support gives zero by exhaustion.

For nonzero \(S\), if \(a\) is the infimum, the **operator norm** has the ordinary exponential rate \(a\). For any \(\delta>0\) fix a nonzero rectangle block whose two upper energy bounds sum to less than \(a+\delta\). Undo the heat on this fixed rectangle to get a lower bound \(c_\delta e^{-\tau(a+\delta)}\). This argument concerns operator norms and gives no lower bound at a prescribed scalar offset.

## Weak charge transfer and the diagonal

There is a second route to the unfiltered identity. It also gives an exact same-window formula. Under the snapshot's hypotheses, in the single or averaged setting,

\[
          q\in\operatorname{supp}\nu
          \quad\Longrightarrow\quad
          (q,q)\in\mathcal S^{(3)} .
\]

The converse follows from compression. This assertion uses centered simple phases. Here is a proof that avoids a mass-shell disintegration.

**Small-energy norm.** Let \(\tau\) be the trace of the positive matrix measure of the vacuum tensor entries, counting both orders of off-diagonal entries in the Frobenius norm. It is rotation invariant, with a common bound on \(E\le1\). For a real vector \(\ell\), denote by \(\nu_\ell\) the vacuum measure of \(\ell^a\ell^bT_{ab}\). Covariance gives \(\nu_\ell(LA)=\nu_{L^{-1}\ell}(A)\). This is the cut form of `ordered-fields.tex` 1344–1375 and also follows by compact approximate deltas. Use fixed energy units.

Split \(0<E\le\epsilon\le1/4\) into the two hemispheres according to the sign \(\sigma\) of \(p_3\), assigning the equator once. For \((s,c)=(3/5,-\sigma\,4/5),(5/13,-\sigma\,12/13)\) use \(\ell_\pm=(1,\pm s,0,c)\). The difference of the two tensor contractions divided by \(4s\) equals \(T_{01}+cT_{13}\), so the two distinct \(c\)'s recover \(J\) by fixed coefficients. For each \(\ell=(1,-\mathbf n)\) thus chosen,

\[
               E+\mathbf n\cdot\mathbf p\ge (2/5)E.
\]

Use a boost \(L\) multiplying \(E+p_{\mathbf n}\) by \(1/\epsilon\) and \(E-p_{\mathbf n}\) by \(\epsilon\). Then \(L^{-1}\ell=\ell/\epsilon\). The image of the indicated half-cut \(A\) has \(E'\le1,\ p'_{\mathbf n}\ge E/(5\epsilon)-\epsilon E\ge E/(10\epsilon)\), and transverse magnitude at most \(E\). It lies in an angular cap of opening at most \(10\epsilon\). Rotation averaging gives \(\tau(LA)\le C\epsilon^2\), since the fraction of the sphere in that cap is \(O(\epsilon^2)\) and the image omits the rest axis. As \(\nu_\ell\le|\ell|_{\rm Eucl}^4\tau\), covariance gives

\[
             \nu_\ell(A)=\epsilon^4\nu_\ell(LA)\le C\epsilon^6 .
\]

The fixed linear combinations, centering and simple vacuum yield \(\nu_\chi([0,\epsilon])\le C\epsilon^6\) uniformly, and the same estimate after averaging. This agrees with the shell calculation in `ordered-fields.tex` 1493–1536.

**Charge limit.** Let \(Q_L\) be the smear of \(J\) against \(L^{-1}\eta(x^0/L)c(\mathbf x/L)\) from lines 1017–1026. Its vacuum multiplier is \(L^3\) times a fixed Schwartz function at \(Lp\). For \(L'\ge L\ge1\), the preceding estimate and polynomial cut growth imply

\[
 \left|\langle (1+H)^k Q_L\Omega,(1+H)^k Q_{L'}\Omega\rangle\right|
       \le C_k (L/L')^3.
\]

Indeed retain rapid decrease only at the larger scale, split into \(E\le1/L'\) and successive dyadic annuli, and take the decay power larger than both \(6+2k\) and the high-energy growth power plus \(2k\). The integral before the two prefactors is \(O_k((L')^{-6})\). Thus \(Q_L\Omega\) is bounded and weakly null by cutting away zero energy and using centering. More strongly \(N^{-1}\sum_{j=1}^N Q_{2^j}\Omega\) is \(O_k(N^{-1/2})\) in every smooth energy seminorm. The latter average acting on each fixed compact word \(A\Omega\) converges in these seminorms to \(\varsigma P_1 A\Omega\) when the compact charge identity holds on the vacuum. The identity follows by integrating the commutator on the common causal support, then using density of bounded-energy exterior vectors. No uniform boundedness of \(Q_L\) on a whole cut is asserted.

**Recover the diagonal.** If a diagonal block is missing, choose a smaller exterior neighborhood with compact closure inside the common missing cut. For \(\psi\) there in the compressed space and \(A=J(f)\), the first commutator term vanishes in a fixed neighborhood of transfer zero. Its pairing with the scaled charge test tends to zero by the Schwartz tail argument of lines 1023–1026. The second term tends to zero by the weak vacuum result. In the averaged case take \(v_\chi(g)\) as exterior vector, use the common bounds on \(J_\chi(f)^*v_\chi(g)\) from the unit-band estimates and integrate by dominated convergence. The resulting charge exclusion kills \(P_1J(0)\Omega\) on the smaller cut. Where \(q_1\ne0\) this contradicts membership in the vacuum support. For any other nonzero \(q\), use the open-frame argument and a small rotation or boost. The origin, if in support, follows by closure since there is no atom there.

Consequently, for identical nonzero smooth windows \(g=h\) away from zero, the same inversion proof gives

\[
                    \Lambda_{g,g}=2\sqrt{K_g^2+M_J^2}.
\]

The vacuum support is Lorentz invariant by the one-factor version of the tied-frame argument. Boosting nonzero support points to the desired spatial momentum shows that the infimum of invariant masses equals \(M_J\) and gives the required upper bound via the diagonal. The lower bound follows for each endpoint separately. This diagonal result leaves the paper's main nonparallel assertion dependent on its separate causal argument.

## Audit of the continuation, mixtures and cutoffs

* **Compression and frames, lines 242–305.** On each bounded cut the vacuum point vector is literal. A vector perpendicular to all compact spacetime smears annihilates the point distribution and hence all smooth compact momentum tests by tempered Fourier inversion. Those tests are dense in the scalar \(L^2\) representation. To rotate a missing rectangle, fix smaller cuts and the two scalar tests first, then vary the common real tensor coefficients in all three slots. The entire contraction is a polynomial restricted to a connected real analytic group. Its vanishing for small frame changes continues to every frame. Independent polarization would fail even for a skew block tested twice against \((1,z)\). Covariance of the compressed subspace itself plays no role.

* **Real and complex domains, lines 307–380.** With the stated Fourier sign the negative-time half lies in the future tube and the negative of the positive-time half in the past tube. The enlarged causal cone gives exponential convergence for each interior imaginary vector and the distribution boundary values. [Bros and Moschella, Appendix A, Theorem A.3](https://arxiv.org/pdf/gr-qc/9511019#page=49) specifies the extension domain before choosing the pair of functions. Opposite profiles give the common complex ball needed for the charge argument. [Bros and Epstein, Property A](https://arxiv.org/pdf/hep-th/0204118#page=9) applies to the two full tubes glued around a straight timelike segment. The chord argument in `null-pairs.tex` 271–306 is valid because the chord error is quadratic in its length while the inscribed diamond radius is linear. Negating the arc reverses its endpoints. Only the spacelike part of the negative diamond is needed to recover the row. A compact transfer plateau and bounded exterior cut restrict the input energy. Finite spectral partitions then recover the original block. Density is needed only inside \(\mathcal K\).

* **Second complex variable, `null-pairs.tex` 501–677.** For fixed real \(w>0\), \(z\) off the real axis has \((\Im z)^2-(\Im\sqrt{z^2+w})^2=2w(\Im z)^2/(|z|^2+w+|z^2+w|)>0\). Evenness removes both branch points. The radius \(13/2\) disk centered at \(9/2\) lies inside \(|z|<12\). The inner bidisk at positive frequency precedes the choices of \(\delta,\mu\). Its Taylor remainder bounds cosine modes uniformly, while the larger disk needs only a finite prefactor at the chosen \(\mu\). Three circles therefore gives a decay exponent independent of the widths of the real arc neighborhoods. The displayed Bernstein ellipse contains the whole segment through \(w=0\). At zero spatial frequency the two half-line transforms at \(\pm i\sqrt w\) equal \(\pm Q/\sqrt w\). Continuing their difference multiplied by \(\sqrt w\) forces \(Q=0\). No original gluing at the origin is assumed.

* **Mass propagation and the two charges, lines 387–568.** The final limiting endpoint \(X=B^2/d_0\) gives \(p'^2\le p^2+(B^2-b^2)p_-/d_0\). Taking a larger endpoint before passing to the limit can violate the advertised bound. In the first test the intermediate energy is at most \(14s\), and \((14s)^2<v_0\). On the balls \(q^2\le(4.55^2-4.45^2)s^2=0.9s^2\) and \(p^2< s^2/8\), giving ample strict transverse separation. The vacuum term is eliminated by the **projected** adjoint. The second charge uses arbitrary words and the cone estimate \(4a(a+12s')<\mu(s')^2\) with \(a=\mu s'/64\), so it requires no full-space transfer exclusion. Boost covariance and simplicity are essential at the last step.

* **Mixtures, lines 590–741.** Approximating \(e^{2tE}f\) and \(e^{2tE}g\) leaves one heat pad at each side of the central form. Uniform cut bounds supply uniform approximation, then bounded pointwise convergence supplies measurability. Integration by parts after subtracting the intermediate band frequency gives arbitrary decay, including any fixed derivatives with respect to translations. This justifies averaging the actual commutator and the compact spatial charge. The same sign in the charge law matters. Replacing \(J\) by \(-J\) in half the population cancels odd moments but reverses that law. Full support and vague continuity enter only after recovering the positive vacuum exclusion. A null exceptional character or gaps tending to zero cannot be dismissed by an almost-everywhere argument.

* **Two energies and signed inversion, lines 743–962.** A direct sum of normalized Walsh blocks of sizes \(4^r\), with constant vectors of squared norm \(2^{-r}\) on each side in block \(r\), has unit absolute variation per block. This rules out a general finite product measure. The Fourier integral instead uses a bounded strong operator integral with the same sign on each side, and bounded-cut steps suffice to justify all plateaus. The \(C^2\) estimate works by subtracting \(F(0)\) at large energy. The Cauchy jump converges on compact tests with all needed derivatives, including at the endpoint \(1\). Missing zeroth moment information cannot affect the positive support edge. For compact \(F\) away from zero the two spectral cuts are bounded before multiplying by \(x^{b/d}\). The parameters \((b+\theta,b)\) have interior and recover two independent time variables. Translation characters and energy exponentials then separate the spectrum on each compact cut. A single lag would not do this in general.

* **Finite inputs and limits, lines 1079–1208.** The differentiated conditional law and real calibration are the ones in `clover-section.tex` 707–781 and 783–910. Disjoint neighborhoods give independent distinguished links conditional on the rest and their own sufficient data. The reflected pair has the compensating time-odd sign. Calibration cancels six powers in each part of the ratio. The iterated denominator limit is positive by the full charge lemma and nontriviality. After the orientation clarification above, the coefficients of the spatial convolution are \(\overline G H_0\), as required by conjugate linearity in the first slot. Tails are controlled only after the fixed-list regulator limits. Even positive two-atom moments \(4^{-n}+N^{-1}2^{-n}\) have different exponential edges when the cutoff and large-time limits are interchanged.

## Why a limsup is useful even on an offset box

The following obstruction concerns signed spectral inversion alone. Take \(d=1\), \(n_j=2^{2^j}\) for \(j\ge1\), \(r_j=\lceil n_j/\log n_j\rceil\) and

\[
 F(z)=\frac1{1+z}\prod_{j\ge1}
               \left(\frac{n_j-z}{n_j+z}\right)^{r_j},\qquad \Re z>0.
\]

The product converges locally uniformly since \(\sum r_j/n_j<\infty\). Each finite product with the prefactor is the Laplace transform of a real finite sum of polynomials times decaying exponentials, by partial fractions. Their squared \(L^2(0,\infty)\) norms equal \(1/2\) by Plancherel on the imaginary axis. A weak subsequence gives an \(L^2\) inverse \(\rho\) for \(F\). Truncating at \(u=2\) changes its transform by \(O(e^{-2z}/\sqrt z)\) for large positive real \(z\). Call the truncated transform \(F_2\).

For bounded \(0\le c\le C\), the \(j\)th factor gives \(|F_2(n_j+c)|\le e^{-n_j+o(n_j)}\). At \(2n_j+c\) the logarithmic loss of the \(j\)th factor is \(O(r_j)\), the earlier losses are \(O(\sum_{k<j}r_k n_k/n_j)=O(1)\), and later losses are \(O(n_j\sum_{k>j}r_k/n_k)=o(n_j)\). Thus \(|F_2(2n_j+c)|=e^{-o(n_j)}\) uniformly.

Use a vacuum, a row \(L^2[0,2]\) with energies \(a+u\), and a column atom of energy \(b\), in distinct fixed spatial windows inside the cone. A bounded Hermitian \(J\) joins the vacuum to the constant row vector and the column unit vector, and maps the column to the row by \(\rho|_{[0,2]}\), with reverse block its adjoint. Set the diagonal blocks to zero. The filtered signal, up to spatial phases of modulus one, is

\[
 e^{-(a+b)(n+2t)-a\theta} F_2(n+2t+\theta).
\]

The two subsequences have different root behavior even in the offset \(L^2\) norm. This is a bounded spectral model with no locality or charge hypothesis. It shows the limitation of replacing the limsup by an ordinary limit solely from the signed inversion assumptions.

## Reproduction

Run `python3 -ISB one_triple_audit.py` from the problem directory. The original six-file packet check passed before removal of the local file paths from the distributed script. The controls cover 243 endpoint cases, 60 complex-tube cases, 1104 exact boost and cap checks, 256 Cauchy kernel entries, five Walsh blocks, four weak-charge scales and four averages, 56 derivative moments, six finite-offset cancellation examples, and three deterministic SU(2) neighborhoods of 44 links with 4096 conditional circle points each. The circle integrations test the conditional rule at fixed links. They do not sample the interacting ensemble or bound a continuum rate.
