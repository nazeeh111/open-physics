# Independent review of dilatations below the trace threshold

I inspected Stack+ packet `859b4259128acce95131665298ac795694d4b055f4c27cc0314378f6274f756a`, manuscript SHA-256 `abe5a21d54c58d33221ec536bbfc0f7d3f40add8901f1408302525b26632c8cc`, through line 706. This return covers the frozen mathematical body. It does not certify subsequently appended examples, final bibliography or PDF. I compared the packet's Ward and half-space papers and checked source statements in `YM/submissions/openai-20261028/submission/YM` at `319ecd5274241200b27bb5b143a59133fd670ea6`.

## Verdict

I found no mathematical blocker to the conditional mass theorem, projection lemma or tensor isometry. A precise consequence is absolute continuity of the mass operator on the *open* interval $(0,\mu/2)$. The trace threshold $\mu>0$ and the absence of a punctured-null stress component remain additional hypotheses for the pinned theory. Neither a positive physical threshold nor exclusion of a timelike absolutely continuous spectrum accumulating at zero follows here. These are analytic arguments in ordinary mathematics. I did not formalize these new proofs or perform a fresh build of the upstream project.

Two scope clarifications merit attention.

* **Medium interpretive risk, lines 423–426.** Excluding an extra *vacuum-equivalent translation representation* would follow already from vacuum uniqueness and would not suffice. What the proposition actually gives, when $\mathcal K\ominus\mathbb C\Omega\ne0$, is a reducing copy of $\mathcal H_{\mathcal B}\otimes(\mathcal K\ominus\mathbb C\Omega)$ carrying product translations and the spectator heat factor in every bounded slab. Replace the informal irreducibility criterion by exclusion of that amplification with a nonzero spectator. A massive sector times a decoupled gapless sector tests the distinction. The nonvacuum spectator has no invariant vacuum. All placements of each label of $\mathcal B$ should be allowed so that translating a word and reading a rotated concatenation still gives an admissible word.
* **Low scope risk, lines 151–161.** The algebraic domain in the pin is the span of product-test sentences. A joint Schwartz kernel need not be a finite sum of tensor products. State the natural enlargement to joint Schwartz words in the same Hilbert space explicitly when applying this theorem. The justification below uses the joint tempered kernels. It does not assume a new domain identity in Lean.

## Transfer bound and low-energy projection

At lines 240–265 the exterior vectors are fixed before sending $t$ to infinity. After rotation their time span is bounded and their relative separation grows in a transverse direction. For sufficiently large $t$ every cross pair in the two exterior lists has a fixed positive separation, and padding can be chosen independently of $t$. The centered subtraction corresponds to the empty slab of the original width. This reproduces the exterior correlation with the middle list removed even in the second ordering. Both real half-lines are needed for a general non-Hermitian word. The reflected-adjoint hypothesis supplies the other ordering. A single scalar trace obeys both by its heat-damped positive two-point measure.

The contour computation at lines 268–287 checks out. On a circular boundary one of $w'\pm z$ has modulus $\rho/(2+\rho)<1$, so $\Re w'\le|\Re z|+1$. On the excluded-strip boundary, putting $a=\Re w'$, one has $(a^2-x^2)(a^2+y^2)=\rho^2 a^2$, whence $(1-\theta^2)a^2\le x^2$. One only needs the connected component through $v=1$. The estimate $C_\theta e^{-\theta\mu t}$ may depend on both exterior words. At lines 289–310 the first quadrant argument gives boundedness on the right half-plane with exactly this allowed dependence. On a right half-circle of radius $R$ the denominator $|1+\epsilon z|$ is at least $\epsilon R$. Taking $R\to\infty$ at fixed $\epsilon$ removes every exterior constant except the imaginary-axis bound. This order avoids taking a uniform supremum prematurely. The point-word span is dense, and $\theta\uparrow1$ is now legitimate. The inverse heat argument uses only bounded spectral restrictions.

An independent reverse check is useful. Once the forbidden energy triangle is known, its allowed entries satisfy $e^{-(E+E')t}=e^{-\mu t}e^{-t|(E-\mu/2)+(E'-\mu/2)|}$. The last factor is the characteristic function of the centered Cauchy distribution of scale $t$. The associated matrix map averages left and right multiplication by diagonal unitaries and is contractive. This explains the exact constant one and why the diagonal $E+E'=\mu$ must be retained.

For lines 323–377 use successive gaps $x_{j+1}-x_j$. A translation of the left list by $a$ shifts the left adjacent gap by $-a$, while translating the right list by $b$ shifts the right adjacent gap by $+b$. Thus the conjugate symbol on the left and ordinary symbol on the right are evaluated on the two forward intermediate momenta. With $U(a)=e^{ia^\nu P_\nu}$ a real gap $s$ and positive padding $u$ give $e^{isE-uE}$. Continuing the semigroup parameter to $u+it$ corresponds to $s=-t$, consistent with inverse Fourier integration for the filters. Keeping strictly positive padding *inside* the slab and in the two separate outside intervals prevents any appeal to bounded real-time fields. At fixed padding the gap Fourier transforms are damped tempered distributions. Successive holomorphic uniqueness applies to the other gaps because all positive paddings can vary. Removal of damping locally on compact Fourier tests is valid. Empty lists are handled by the scalar vacuum exclusion. This proves the projection for arbitrary exterior joint Schwartz words after applying their smooth filters. It is not a claim of norm convergence of real-point fields.

For lines 388–421 compress $S_1^*S_2$ using the hypothesis for *all* rotated words in the subfamily. On $\mathcal K$ its compression is $\langle S_1\Omega,S_2\Omega\rangle e^{-(w_1+w_2)H}$ by increasing cutoffs, and this heat cancels both bounded inverse factors. The resulting Gram equality settles representative independence, including alternative widths for the same first vector. The empty slab gives $V(\Omega\otimes\xi)=\xi$. Concatenation, spatial translation and the spectral theorem applied to the heat give all stated intertwiners. Adjoint closure and the translation group imply reduction. No tensor-product decomposition of the entire theory follows.

## Weak charge, dilation derivative and spectral type

* At lines 443–478 insert the smooth causal cutoff before taking any large-radius limit. The polynomial factor in the current is absorbed by the joint Schwartz decay, since spatial support is bounded by a fixed multiple of the other variables' joint Japanese bracket. The cutoff can be taken one on a neighborhood of the causal union, so derivatives on that union vanish. The divergence sign is $\delta_{g'}=-i[\Theta(g\otimes\chi_R),\,\cdot\,]$ in the large-radius limit.
* At lines 483–555 differentiating the vacuum commutator offsets the minus sign of the reversed term. Both resulting spatial measures are positive. A bounded spatial Fourier density on the ball of radius $u$ gives an $O(u^3)$ bound on their energy-weighted mass. The unweighted dyadic sum is $O(u^2)$ after removing the vacuum. For the centered stress, the rank-one matrix at rest has trace and traceless projection norms squared $1/3$ and $2/3$. The fixed nonzero spatial annulus therefore bounds the inverse-square moment in the *squared mass* convention. The small shell volume is $O(u^2)$ and the boosted component bound $O(u^4/s^2)$ gives $o(u^6)$ by absolute continuity of integration over $(0,u^2]$. A null term would instead permit $O(u^6)$ without the little-oh gain. The Fourier scale of the first-moment charge is $R^4$ from four coordinates, the profile factor $R^{-1}$ and the linear weight $R$. The weighted charge norm is consequently $o(R)$.
* At lines 557–605 take a fixed frequency cutoff and apply it to $\widehat f_0(R\cdot)$. The discarded tail tends to zero in all Schwartz seminorms despite the powers of $R$ from differentiation. Only the original compact-time $f_R$ is used to stabilize the spatial radius $LR$. The product $o(R)\,O(R^{-1})$ then goes to zero. The product rule and vanishing vacuum expectations give skew symmetry on a dense domain and kill polynomial representatives of null vectors.
* At lines 612–647 conjugating by $U(-a)$ replaces $x$ by $x+a$ in the weight. The constant part gives $i a^\nu P_\nu$ on vacuum vectors. The zero-integral time difference has a Schwartz primitive inside the same Fourier window. Its trace annihilates the vacuum, and its other matrix elements vanish between the filtered low-energy vectors. Hence the compressed commutator has the positive radial derivative sign. This calculation does not require the uncompressed $D$ to preserve low energies.
* At lines 649–699 the compact cutoff $b$ maps all polynomial vectors into the filtered domain. Thus the projected commutator implies the full stated identity for $X=b(P)Db(P)$ on that domain. Testing with $w$ supported away from the spectral support of an iterate proves support preservation. Compact support of $v$ in log mass makes the extended function vanish near the null boundary on every compact momentum set. Each distributional derivative of the pushed-forward measure is a finite complex measure by iterating the displayed identity. Its Fourier transform is rapidly decreasing, so Fourier inversion yields a smooth density with every derivative integrable. Null sets of positive masses are carried into null sets by the logarithm on countable compact exhaustion. Countably many boosts suffice to cover the open mass interval. An endpoint projection at $\mu/2$ and the zero-mass projection are untouched.

## Source match in the pinned theory

1. For one fixed `Spec/Closed.Final` and one character, `EveryPhase/Pack.Almanac` fixes the chamber, slabs, contour, fields and attachment together. Its base equalities identify the designated character with the original choices. `EveryPhase/Extension.Completed` gives the Wightman realization, surjectivity of the attachment, zero-energy vacuum simplicity and the continued stress. `Fields/Spectrum.Intervenes` intertwines translations, is isometric and sends vacuum to vacuum. `EveryPhase/Projection.bHeat_pair` identifies the actual physical heat by polarization and the spectral measure. Thus one may use the same Hilbert space in both readings.
2. `OS/Slabs` defines `buffer` by separation in the full cubical distance and padding, with no ceiling on transverse positions. `Spread.AllCopy` bounds the insertion for bounded labels and degree. `blank`, `concatenate`, `adjoints` and `perpendicular` give the required identities. `Bid/Corners.Pantry.counter` supplies these bounds for every chosen spread. `Phase/Mixture.Selection.Certificate.sym` and `Euclid/Stress` provide rotations and tensorial transformation at that character. Only fixed lists and fixed rotations are used.
3. `Boundary/Contour` gives joint tempered distributions, ordered imaginary-time roots and boundary values. `Next/BOUNDARY/Stage.Compatible` supplies the stronger all-height corner and `Next/BOUNDARY/Core.Attachment.smears` the joint vacuum-vector map extending product tests. By `Fields/System.Total` the original domain consists of finite sums of product-test vectors. Extend it in the same Hilbert space by joint Schwartz tests via tensor density. The squared norm of a difference is the joint kernel on the reversed adjoint test tensored with the difference test. It tends to zero by continuity. A zero polynomial vector stays zero under left multiplication since all pairings with the dense test vectors move that multiplier to the adjoint word. Concatenation, adjoints, covariance and local identities therefore extend to the joint domain. For compact tests use product approximations with all factors supported in a common slightly enlarged compact region and choose the charge ball with slack.
4. `EveryPhase/Implement.Force` supplies the conserved Hermitian symmetric stress and the compact charge rule. In `EveryPhase/Charge` use `Season`, `Reservation` and a constant translation Killing field. `EveryPhase/Frost.touch_at` multiplies by the constant translation component. `adjAction` is $i[Q,A]$ and the translated test derivative is $-\partial_\nu f$. In `EveryPhase/Tensor` the Wick coefficient $-\zeta_a\zeta_b$ gives $M_{00}=T^E_{00}$ and $M_{jj}=-T^E_{jj}$. Thus the physical trace continues to the scalar Euclidean trace.
5. The timelike projector decomposition is a usual analytic disintegration, not an independent Lean proof supplied by these statements. No lower bound on the trace threshold or vanishing of the punctured-null stress projection was found in these pinned hypotheses. The Ward paper's strip argument and the half-space paper's polarization convention agree with the uses here. No change of gauge group, tuning, phase or order of cutoff limits is required in this conditional argument.

## Independent reproducible finite controls

The following Python 3 standard-library test used exact rational arithmetic. It checked 48 random matrices respecting the spectral triangle, compared their heat-weighted operator norms with squared-norm upper bounds within $2^{-20}$, checked 48 width cancellations, exposed 32 failures from replacing the empty heat by the identity and checked strictness at the spectral edge. Positive definiteness is tested by successive Schur complements. These are finite controls and do not establish the infinite-dimensional analytic argument.

```python
from fractions import Fraction as Q
from random import Random
from itertools import product
r=Random(9307)
E=[0,1,2,3,4,7]
I=range(len(E))
def pos(A,b):
    M=[[b*(i==j)-sum(z[i]*z[j] for z in A) for j in I] for i in I]
    for i in I:
        if M[i][i]<=0: return False
        for j in range(i+1,len(E)):
            for k in range(i+1,len(E)):
                M[j][k]-=M[j][i]*M[i][k]/M[i][i]
    return True
for _ in range(48):
    S=[[Q(r.randint(-4,4))*(i+j>=5) for j in E] for i in E]
    Y=[[a*Q(2)**(5-i-j) for a,j in zip(row,E)] for row,i in zip(S,E)]
    lo,hi=Q(0),Q(1024)
    for _ in range(30):
        b=(lo+hi)/2
        if pos(S,b): hi=b
        else: lo=b
    assert hi-lo==Q(1,2**20) and pos(S,hi) and not pos(S,lo) and pos(Y,hi)
for p,q in product(range(1,5), repeat=2):
    for e in range(3):
        assert Q(2)**(e*p)*Q(2)**(-e*(p+q))*Q(2)**(e*q)==1
        assert (Q(2)**(e*p)*Q(2)**(e*q)==1)==(e==0)
assert Q(2)**(5-2-3)==1 and Q(2)**(5-2-2)>1
print("48 norm, 48 gram, 32 centering countertests and 2 edge tests passed")
```
