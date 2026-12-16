# Local labels, filtered spectral measures and direct interval bounds

I verified Stack+ 6985c2ab9bd48da5b69db3b3658a9dbbd45a22b6edabb110e274989a0ce5fc1f and work/wilson-resume/center-pairing.md SHA-256 b60f6709a51460a57900d9cc2ba871d13bde9d37759008a25d1781584433124c. Sections C–D pass under the two operator bounds there. I give a direct interval strengthening below. These results use the same finite transfer for every label.

## Smooth functional calculus

Write $Q$ for the projector through energy $\Lambda$ and $\epsilon$ for the compressed commutator bound $\|[T,D_z]Q\|\le\epsilon$. With the prescribed smooth bounded $g$ on the energy **line**, $G(t)=\chi(t)g(-\log t/h)$ is defined also for $1<t<2$ and extends by zero across $0$. Indeed it vanishes below $e^{-h\Lambda}$. Only agreement of $\chi$ with one on $[0,1]$ and a fixed compact positive-side support are needed. If $g$ is instead initially defined on $[0,\infty)$, one should extend its negative side smoothly with controlled first three derivatives before using this formula. The composed derivatives through order three on $[e^{-h\Lambda},2]$ have $L^1$ norms bounded by $C K (1+h^{-3})e^{3h\Lambda}$. For $|\xi|\le1$ use the zeroth norm, and for $|\xi|>1$ the third derivative in the Fourier transform. The resulting bound on $\int|\xi\widehat G(\xi)|\,d\xi$ is finite.

Duhamel on the bounded generator $T$ gives
\[
 [e^{i\xi T},D_z]Q
  =i\int_0^\xi e^{i(\xi-s)T}[T,D_z]Q\,e^{isT}\,ds ,
\]
since $Q$ commutes with every bounded function of $T$. There is no unbounded generator domain issue. Fourier inversion now bounds $[G(T),D_z]Q$, and the adjoint estimate with $\bar G$ bounds $Q[G(T),D_z]$. The remaining high-high block vanishes because $G(T)$ is supported in $Q$, including zero on the null space of $T$. Taking $\eta$ sufficiently small compensates the factor $e^{3h\Lambda}$ in $e^{-cL}$, while any actual $h^{-3}$ loss in the continuous-time regime is only polynomial. The separately used constant function one acts on the whole Hilbert space including the null space.

## Locality and centering

Let $m_{\rm unchanged}$ be the average over the unaltered columns using denominator $M$. The changed term has norm at most $r/8$. Any two configurations with identical unaltered column traces have means within $r/4$ of each other. A fiber containing one of the radius-$r$ core points of label $z$ thus stays entirely inside $D_z$ and outside every other label support. Commutation with bounded functions of the unaltered data suffices for the asserted local preservation, since one can select the fibers by the scalar condition $|m_{\rm unchanged}-z|\le9r/8$. The radius-$r$ core at $z$ is included in that condition and all of that set has $|m-z|\le10r/8<2r$. The disjointness of the labels gives the other zero actions. Thus $[D_z,O]Q$ has norm at most twice the low-energy mass outside the cores, with a uniform finite-group factor at most. In a projected application, formulate this condition for the unprojected observable first. The left and right gauge projections commute with the label indicators and scalar column traces.

Write $p=\|D_z\psi\|^2$ for their common probability, $D=\sum_zD_z$ and $b_z=\langle\psi_z,O\psi_z\rangle$, $\psi_z=D_z\psi/\sqrt p$. Since $p=1/q+O(e^{-cL})$, the norm approximation $O\psi_z=p^{-1/2}D_zO\psi+O(e^{-cL})$ and its sum hold uniformly in the labels. Also $\|(1-D)O\psi\|\le C e^{-cL}$. The identity $\sum_z D_z G(T)D_z=G(T)D+\sum_z[D_z,G(T)]D_z$ proves the uncentered reduction. At fixed finite transfer $G(T)\psi=g(0)\psi$ exactly. For $\psi_z$ the error is the commutator applied to $\psi$, hence $O(K e^{-cL})$, including on $\bar G$ for the other pairing. Expanding the centered expressions gives the variance of the label means with **positive** sign:
\[
  q^{-1}\sum_z |b_z|^2-|b_\psi|^2
       =q^{-1}\sum_z|b_z-b_\psi|^2+O(e^{-cL}).
\]
This applies to general bounded complex $O$ and the spectral measure is positive even if $g$ is complex. In the center-invariant case all label means are identical and all label spectral measures are exactly related by the common unitary symmetry.

Common weak extraction on $[0,\infty]$ and compactness of the finite list of means suffice for the stated equality. Smooth compact tests identify all finite-energy mass, including the atom at zero. The constant one fixes the total mass and hence any atom at infinity. Equality on the open interval of positive energies follows from positivity. It does not specify which cutoff, observable family or phase would supply a physical lower threshold.

## A direct guarded comparison

One can strengthen the comparison to characteristic functions at the cost of enlarging the energy interval by any $\delta>0$. Let $P_t=Q_{[0,t]}$ and $\Pi_I$ denote the spectral projector of an interval $I$. For $0\le t\le\Lambda$,
\[
  \|P_t D_z(1-P_{t+\delta})\|
       \le
     \frac{\epsilon e^{ht}}{1-e^{-h\delta}} .
\]
In fact, put $A=T|_{\operatorname{ran}P_t}$ and $B=T|_{\operatorname{ran}(1-P_{t+\delta})}$. For $X=P_tD_z(1-P_{t+\delta})$, the expression $AX-XB=P_t[T,D_z](1-P_{t+\delta})$ has norm at most $\epsilon$ by taking the adjoint of the given one-sided commutator bound. Since $A\ge e^{-ht}$ and $B\le e^{-h(t+\delta)}$,
\[
     X=\int_0^\infty e^{-sA}(AX-XB)e^{sB}\,ds
\]
with convergence in operator norm, proving the estimate. It includes the infinite-energy subspace of $T$. For $I=[a,b]$ with $2\delta\le a\le b\le\Lambda$ and $I^+=[a-\delta,b+\delta]$, the two exterior tails give
\[
           \|\Pi_I D_z(1-\Pi_{I^+})\|
                       \le C\epsilon e^{h\Lambda}(1+(h\delta)^{-1}).
\]
The same bound with one tail holds for $I=[0,b]$ and $I^+=[0,b+\delta]$. These proofs use only the commutator on energies through $\Lambda$, even when $b+\delta>\Lambda$. Applying the one-tail estimate at $t=0$ also gives $\|(1-P_\delta)\psi_z\|\le C\epsilon(1+(h\delta)^{-1})$.

For the local vector $v=(O-b_\psi)\psi$ put $Wv=(D_zv)_z$. This is a contraction and $W^*Wv=Dv=v+O(e^{-cL})$. The exterior estimates applied to each fixed label bound both $\Pi_I^\oplus W(1-\Pi_{I^+})$ and $\Pi_I W^*(1-\Pi_{I^+}^\oplus)$ by
\[
       \epsilon_\delta=C(\epsilon+e^{-cL})
                      e^{h\Lambda}(1+(h\delta)^{-1}).
\]
Therefore the norms of $\Pi_Iv$ and $\Pi_I^\oplus Wv$ each are bounded by the other with $I$ replaced by $I^+$, up to $O(\epsilon_\delta)$. To see the first direction insert $W^*Wv$ before decomposing the summed vector into its inside and outside parts. For the other direction split $v$ itself. Squaring costs at most a universal multiple of $\epsilon_\delta$ after using the uniform norm bounds, also when $\epsilon_\delta\ge1$.

On each label,
\[
       D_zv=\sqrt p\,\big((O-b_z)\psi_z+(b_z-b_\psi)\psi_z\big)
                                         +O(e^{-cL}).
\]
For the positive band both $I$ and $I^+$ stay away from zero by at least $\delta$, so the last vector is negligible by the bound on $\psi_z$ outside low energy (one may use $\delta/2$ to bypass boundary atoms). For the intervals beginning at zero with $b\ge\delta$, its projection differs from itself by the same small amount. Its pairing with the first term then vanishes up to that small error by the centering at $b_z$. Thus with
\[
      \nu=q^{-1}\sum_z\mu_{\psi_z}
               +q^{-1}\sum_z|b_z-b_\psi|^2\delta_0 ,
\]
we get
\[
            \mu_\psi(I)\le \nu(I^+)+C\epsilon_\delta,\qquad
            \nu(I)\le\mu_\psi(I^+)+C\epsilon_\delta .
\]
The guard appears to the first inverse power, including for unscaled energy guard $a_H\delta$ when testing physical energies. The estimate does not require a differentiable spectral cutoff or exclude atoms near either endpoint. An unguarded comparison would generally require additional separation.

I ran python3 -IB work/infrared-resume/pairing_spectral_check.py, SHA-256 80dd446099ae0249c30f2d7b9e3ce0059a538bcfe474a5e793251da05b78f8c7. The script verifies 3,300 exact two-level Sylvester equalities. Dropping the inverse spectral distance fails in 3,025 cases, and 22 small commutators coexist with an order-one off-block label norm.
