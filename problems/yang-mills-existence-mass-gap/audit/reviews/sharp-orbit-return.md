# Sharp estimate from prescribed Wilson column histories

I checked the geometric implication against center-levels.tex (Theorem 1.2 and §§2–3) and center-pairing.tex (Lemma 2.1). This is a conditional sharpening. The quantitative tilted pressure estimate below needs its own proof.

## Statement and graph

Write \(X=(\mathbb Z/H)^2,\ M=H^2,\ s=\sqrt\beta/R^2,\ n\asymp\sqrt\beta R\). Use the stationary Wilson time law at each fixed finite torus, transfer \(P\), normalized vacuum \(\psi\), skeleton \(T=P^n\). Assume \(s\to\infty,\ \log n=o(s)\) and the prescribed local marks of Theorem 1.2 for every sufficiently small fixed choice of thresholds. Fix any \(\epsilon\in(0,d/4)\). Choose pairwise disjoint conjugation-invariant disks about the center values, permuted by the center, with the following additional property.

At original integer times \(a<b\), require every column to be in a specified common disk at \(a\), outside the union of all disks at \(a<t<b\), and in a specified different common disk at \(b\). Suppose uniformly in \(a,b\) and in the pair of disks that the probability is at most
\[
                        \exp[-(d-\epsilon)Ms].
\]
It suffices that this hold under the stationary law. The hypothesis is for one broadcast event, with just one pair of original times, for each requested accuracy and fixed well radius. For a sequence of parameters the lower thresholds on \(H,\beta\) may depend on the accuracy. For trace disks every test involved is a column test. For disks in a bi-invariant metric on \(\mathrm{SU}(q)\), use the short holonomy based at layer zero. Spatial reflection preserves these conjugation-invariant tests too.

Assign each sampled vertex the label of its disk or the symbol \(*\) outside. In \(X\times[0,K]\) declare an edge bad if it has a \(*\) endpoint or its two labels differ. With the mark threshold chosen sufficiently small each bad edge or one of its endpoints is marked, by compactness at equality in \(|\mathrm{Tr}\,P|\le q\) and separation of trace neighborhoods for distinct disks. Use a bounded choice of witnesses as in center-pairing.tex. Thus the probability any \(l\) prescribed edges are all bad is at most \(e^{-csl}\), uniformly in \(K\). Join bad edges if they lie on a common elementary plaquette. Only bad edges join.

Fix \(0<\gamma<1/4\). At each end there is a label held by at least \((1-\gamma)M\) columns, except with probability \(o(1)\) uniform in \(K\ge H\). In detail, if this fails then no connected component of good edges has \((1-\gamma)M\) vertices in that slice. Use the neighboring cylinder of height \(H\) into the interval at that end. By summing good components up to a balanced cut, the argument of center-pairing.tex Lemma 2.1 gives at least \(c_\gamma M\) total edges in bad components containing a horizontal edge of this end slice. The same lower bound applies to the full cylinder, by containment. Let \(B\) count the sum of the sizes of all actual bad components of the full cylinder containing any horizontal edge in either end slice, counting each component once. For each \(\ell\) the rooted connected sets touching either end number at most \(4 M C^\ell\). Hence
\[
          \mathbb E B\le 4M\sum_{\ell\ge1}\ell C^\ell e^{-cs\ell}.
\]
By Markov, except with probability \(o(1)\), both majorities exist and \(B\le\gamma M\). This estimate does not deteriorate as \(K\) grows. An exponential moment as in Lemma 2.1 is optional.

## The odd crossing component

Suppose the two majorities are different on this good end event. Let \(f\) be the indicator of the initial majority label, equal to zero at \(*\). Its mod-two difference \(df\) vanishes on every good edge. For each bad component \(C\) restrict \(df\) to \(C\) and extend by zero. This is a closed cochain, because all bad edges in any plaquette lie in the same component. For every \(C\) not counted by \(B\), the sum of its restricted differential on a vertical line from \(0\) to \(K\) is constant mod two over \(X\). Sum the plaquette equations along the vertical strip over any horizontal bond. The only uncanceled horizontal edges are at the ends, where the restricted cochain is zero.

The full vertical sum is odd at at least \((1-2\gamma)M\) columns. Components counted by \(B\) have vertical edges at at most \(\gamma M\) columns. Thus some single component \(C\) not counted by \(B\) has odd vertical sum in every column. In particular \(l=|C|\ge M\).

In each column split its vertical edges in \(C\) into maximal consecutive strings. Both endpoints of every string have genuine labels. Indeed at an outside vertex all incident edges are bad. The two temporal edges there are joined through a horizontal edge by two plaquettes, while at a cylinder end any such meeting would put \(C\) into \(B\). Odd parity implies one string has different endpoint labels in that column. In the original steps inside that string take two consecutive visits to the union of disks with distinct labels. Such visits exist since the string starts and ends in different disks. They have only outside steps in between, and the case of adjacent visits is included.

## Product inequality, entropy and spectral conclusion

For each column and each fixed choice of its pair of visits and labels take the indicator of this whole column history. Spatial chessboard gives for the product of such tests \(f_x\)
\[
         \mathbb E\prod_x f_x(x)\le
         \prod_x\left(\mathbb E\prod_y f_x(y)\right)^{1/M}.
\]
Indeed use a periodic original-time circle longer than the required history. Reflection positivity in both horizontal axes is exactly that of center-levels.tex, applied to the full time interval in every cell \(x\). For a finite list of tests add a positive constant and normalize each by its broadcast expectation to power \(1/M\). Among assignments maximizing the expectation minimize the number of adjacent unlike pairs. Reflecting across a bond with different assignments and its opposite bond gives two maximizers by Cauchy–Schwarz. Their mean number of disagreements is strictly smaller, a contradiction. Thus a constant assignment maximizes. Remove the regularization, then take the time circle to infinity at fixed regulators and fixed \(K\), using the Perron limit. Histories of different columns may interlace arbitrarily. No independence appears in this proof and there is no cost per original time step for the choice of assignments.

Let \(l_x\) be the number of vertical edges of \(C\) in column \(x\). Given \(C\), every pair of original times is drawn from at most \(2n l_x\) points by taking the union of their closed step intervals. There are at most
\[
          \prod_x q^2(2n l_x)^2\le
                    \exp(C l + C M\log(2n))
\]
choices of all pairs and labels. For each choice the product bound gives \(e^{-(d-\epsilon)Ms}\). The same event requiring \(C\) to be an actual bad component also costs at most \(e^{-csl}\). Interpolate these bounds with powers \(1-s^{-1/2}\) and \(s^{-1/2}\). Sum over at most \(C M(K+1) C_0^l\) connected subsets of size \(l\), first over choices and then over \(l\ge M\). Since \(c\sqrt s\to\infty\), the probabilities of unequal end majorities in the good end event total at most
\[
             C M(K+1)\exp[-(d-\epsilon-o(1))Ms].
\]
In particular the argument includes a wall advancing only one column at a time with arbitrarily long stalls. Counting unconstrained choices of crossing times separately before fixing a connected component would incorrectly cost \(K^M\).

Take \(K=\lfloor\exp((d-2\epsilon)Ms)\rfloor\). The right side is \(o(1)\) since \(\log M=o(Ms)\) uniformly even for unrestricted growing \(H\). At a slice with the prescribed majority \(z\), let \(F=z^a\), zero if no such majority exists. Then \(F\psi\) is gauge invariant, of zero long momentum and of the corresponding center character (up to inversion under the convention for group actions). For every \(a=1,\ldots,q-1\),
\[
        \operatorname{Re}\langle F\psi,P^{nK} F\psi\rangle\ge 1-o(1).
\]
As \(\|F\psi\|\le1\), the largest transfer eigenvalue \(\lambda_a\) in that sector satisfies \(\lambda_a^{nK}\ge1-o(1)\). Thus the lowest energy per original step obeys
\(-\log\lambda_a\le o(1)/(nK)\). Taking the accuracy arbitrarily small gives the desired \(\exp[-(d-o(1))Ms]\) upper bound on the first energy of each nontrivial character. This is a tunneling estimate on the short circle, without a positive lower bound on a physical mass.

## A sufficient tilted pressure estimate

Let \(V_0\) be a nonnegative continuous class potential vanishing exactly at the center, in units such that its pressure weight is \(R^{-3}V_0\) per column. The Agmon metric uses density \(\sqrt{2V_0}\) in the normalized trace metric. For a fixed start well choose a smooth real class function \(\Phi\) increasing from that well by at least \(d-\epsilon/2\) in every other well and satisfying \(\frac12|\nabla\Phi|^2\le V_0-\kappa\) outside all the wells for some \(\kappa>0\). For fixed accuracy take a slightly contracted distance to the starting center, choose the disks sufficiently small, and convolve on the group with smooth conjugation-invariant approximate identities. The weak gradient bound for distance follows by integrating the density along short geodesics, and smooth averages preserve the strict inequality away from the disks by Jensen and uniform continuity. The contraction, disk radius and smoothing are fixed before increasing the lattice parameters. If \(V_0\) varies with \(R\), common bounds and continuity moduli plus a uniform positive minimum off the disks are needed, or one can pass to a common lower approximant.

Use \(L=\sum_x\Phi(P_x)\) and conjugate by \(e^{sL}\) with the increasing sign at the later time. Extend \(\Phi\) to the ambient matrix space by nearest \(\mathrm{SU}(q)\) projection near the group with smooth cutoff in the tubular neighborhood. This makes the ambient gradient at every group point tangent, an important restriction for the sharp constant. Extend each column by composition with its matrix product on the operator-norm unit balls. The Hessian bound \(C_\Phi R\) follows by block row sums as in center-levels.tex. At a group array the exact gradient identity is
\[
                  |g(U)|^2=R\sum_x|\nabla\Phi(P_x)|^2.
\]
Each factor derivative transports the tangent vector by left and right unitary multiplication, isometries for the normalized metric. In the proof of the conjugation lemma keep the cost of completing the square before replacing it by a uniform constant. With \(b=\beta-C_\Phi sR\) one has
\[
  \frac{s^2}{8b}|g(U)+g(V)|^2
     \le \frac{s^2}{4b}\big(|g(U)|^2+|g(V)|^2\big).
\]
This gives a half weight at each endpoint with full exponent
\[
                G=\frac{\beta}{2bR^3}\sum_x|\nabla\Phi(P_x)|^2.
\]
The same Cauchy and unshifted Fourier comparison costs at most \(C_\Phi MR^2s/\beta=C_\Phi M/\sqrt\beta=o(M/R^3)\) per step when \(R^3/\sqrt\beta\to0\). It gives for arbitrary left and right all-column constraints \(J_1,J_2\) of this type a bound by the geometric mean of
\(\|J_i e^{G/2}P e^{G/2}J_i\|\) times this cost in exponential form. For the unprojected kernel the constrained weighted norm equals the projected norm, since the invariant nonnegative weights and restrictions commute with gauge averaging and a positive top vector may be averaged. This last fact matters after adding the endpoint restrictions.

It therefore suffices to have, with \(J\) requiring every column outside the disks, the estimate
\[
             \|J \exp(\tfrac1{2R^3}\sum_x V_0(P_x))P
                   \exp(\tfrac1{2R^3}\sum_x V_0(P_x))J\|
                      \le \exp(o(M/R^3)).
\]
The exponent \(o(M/R^3)\) may be replaced by any fixed small fraction of \(\kappa M/R^3\). Every interior outside endpoint pays strict negative slack uniformly, absorbing the shift cost. The two unrestricted ends cost only \(O_\Phi(M/R^3)=o(Ms)\) in total by the boundedness of the gradient. Multiply the single-step norms inserting the outside constraints at each internal site, telescope the conjugations, and extract the factor \(e^{-sM(d-\epsilon/2)}\) at the ends. This yields the required broadcast estimate even for a one-step jump and arbitrary durations outside. A pressure estimate only for a small unspecified multiple of the potential cannot yield this sharp constant.

## Discriminating check

work/wilson-resume/sharp_orbit_check.py, SHA-256 5b3e96e794b9b21fe784cf5e4bb8bca4bf521ad2b5bf3fedf9f0918d99f47b70, exhausts 26,973 changes of end labels on small cylinders with one periodic spatial direction and a third outside state. It checks 27,135 odd components with 63,166 column occurrences involving a long string. Nine delayed walls of periods 4, 8 and 16 with delays 1, 3 and 9 all give a single odd crossing component. These controls test parity, plaquette adjacency and maximal strings. They give no evidence for the separate sharp pressure estimate.
