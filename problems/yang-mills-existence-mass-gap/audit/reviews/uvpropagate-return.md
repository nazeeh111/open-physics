# Independent review of the ultraviolet propagation proof

I checked Stack+ packet `b5a9188d43d36ece9ad9b88255f1d196e5733d4b300bfeb5ff2aea9d34be6b99`, the frozen manuscript through line 1443 at SHA-256 `62d40f09565d0149053bb345316e76d83579928943147d070da971818ea1a3a8` and the graded-shear input at `dd282c31f09306c6dfa6f51e060879c0a5a2e006516e33890823de1cb02cc507`. My assigned scope was Sections 5–8. I treated the pressure, local Gaussian and finite-dimensional expansion results as inputs and inspected their statements and relevant uniformities. Subsequent source matching, PDF and build are outside this return.

## Verdict and two clarifications

I find the power propagation and shear activation mathematically sound given the stated estimates, subject to the following two local clarifications. The proof gives a lower bound along a sequence for the common shear coefficient. It depends on the signed insertion input, including a cost exponent independent of the truncation horizon, and on the moving-spectator hypotheses from the graded-shear paper. It does not give long-time decay of any normalized heat correlation.

1. **Medium risk in applying the single-field proposition, lines 839–889.** A regular singleton is a sum of anchored terms, but gauge invariance of the truncated sum was not explicit. It is needed both for the local comparison theorem and for the chamber norm of the residual. If termwise gauge invariance is available, state it. Alternatively replace the truncated $g$ by its average over independent vertex gauges of its local box. This preserves the supremum, local derivative bound on the invariant healthy set, support after inclusion of endpoints and the transformation of copies. To reprice, first take the reflected product of residuals with the averaged function. Conditional independence given the finest links converts the product into the corresponding joint expectation with block marks. The boxes and collars of the distinct copies are disjoint. The joint law is invariant under simultaneous fine and coarse gauge transformations extending any vertex gauges on these boxes, while each original fine mark is gauge invariant. Consequently the expectation of that product with averaged $g_i$ equals the expectation with the unaveraged $g_i$. Apply the signed singleton cancellation $f_i-g_i$ only to the latter. This avoids needing an unproved pointwise estimate for $f_i-g_i^{\rm av}$ on flagged configurations. The finite sign test below detects the failure of separate averaging on overlapping boxes.
2. **Low scope risk at lines 1049–1056 and 1275–1296.** The dyadic pigeonhole argument uses integer-valued $I_j$, or a fixed positive lower bound on nonzero increments. The proof then adds dependence of $L_i$ on $I_{i+1}$. State the first assumption. The second dependence can be dropped. On the indicated constant-profile plateau, descend from $j$ to the first $k$ with $b_k\le0.70b_j$. Monotonicity of $L_i$ gives $b_{\lceil3j/5\rceil}\le(0.60+o(1))b_j$, and $b_{i+1}-b_i=O(\log\ell_j)$ in this interval. Hence the stopping index is at least $3j/5$ with $b_k=(0.70+o(1))b_j$. All indices between it and $j$ are interior with comparable $b$. This suffices since $s_k=r^{0.70+o(1)}>r^{3/4}$. If using the original proof, restrict the comparability claim to $k\ge3j/5$.

## Repricing and fusion

* The chamber centers are separated by at least $\ell^P\ge B^2$ eventually for $P\ge5$. A spanning walk of a connected cover with $l$ balls, plus detours to $t'$ distinct centers, has length $O(B(l+t'))$ in periodic maximum distance. Visiting the $t'$ centers costs at least $(t'-1)B^2$. With $t'\ge2$ one obtains $l\ge cBt'$ uniformly. Thus $C t'\log b\le100l$ eventually for every *fixed* $C$. Reassigning each marked term to one contained center and using the rooted bound costs at most $M$ per family, without a factor $V$. Distinct addresses justify the product majorant before extracting the coefficient.
* After the $M$th root the excess logarithm is $O((a_J/a_j)^4(b^{-\nu/2}+\exp(-H^{1/10})))=o(1)$, independent of the period once the box threshold is met. This uses the pressure comparison at the same $b_j$. No lower bound on a gas density at a flagged field is used. The radius $\ell^4$ truncation costs $\exp(-c\ell^2)H^{O(1)}$, since each connected ball advances $O(\ell^2)$ sites. A fixed $P$ larger than the halo power is necessary for disjoint products. Increasing the residual power $A'$ absorbs every fixed $H$ cost in the chessboard telescope. The single function for a translated mark must be used consistently across all displacement tests at a given level.
* Put $A=154410+2\omega_4$. The power loss in $A_0^{-1}$ is $6\cdot25734+6+2\omega_4=A$, up to $o(1)$. The normalized $a_m^{-D}E$ costs at most $b^{A+1+o(1)}$. With the specified $w,w'$ the exponent margins in the early condition, terminal condition and both repriced signed singletons are respectively $5588+\omega_D$, $5590$ and $5588$, before the vanishing losses. The repricing ratio is $b^{\omega_D+2}$ even when $R$ grows faster than every power of $b$. The $Q_\lambda$ factor $8E$ cancels the sum of coefficients at cost $1/2$. Thus the resulting bound is $3e^4/(2w')$. This calculation requires the *signed* $R^{-1/8}$ singleton bounds and both polynomial representations in lines 949–965. Separate positive estimates for the two terms would not prove the result. The argument uses a finite sum or one converging in the indicated chamber norm.
* At fixed $D$ all large constants depending on $D$ can enter the starting scale. The power $K=160000+2\omega_4$ must stay independent of $D$. For $\omega_4=0$ and $\xi=10^{-6}$ the required integer horizon already exceeds $800050000009$. This use of an arbitrarily large but fixed degree is consequential in any check against the calibrated family.

## Matching windows and the induction

Both constituents of each initial pair are chamber-centered by the rounding of $r$. Their signed-flip expectations cancel. At the time axis the reflected Maxwell contraction on quadratic Wick polynomials is positive definite. For the reference directions the difference of the two reflections interchanges the $1a,2a$ entries with coefficient $-2$, $a=0,3$, and cancels the other entries. Rotating the polynomial back gives a nonzero shear combination. Continuity keeps its quadratic coefficient positive at a sufficiently close rational ray. The extra inverse power on the remainder is justified by the fixed offset cross-contractions and the higher Wick degree. Using $s_b=H^{c_D+o(1)}$ on each registered scale gives $s_b b^\xi\le b^\gamma$ eventually. The far expansion's uniform absolute error is still $o(1)$ after multiplication by $R^8$.

The initial finite-dimensional comparison is identified by evaluations approaching a fixed full-rank list and a dense set of fixed shapes. This needs a common limit comparison for the same labels and one finite-level function across displacements, not a newly chosen Gaussian function for each separation. For zero-mean singletons the basis estimates at finitely many fixed multiples bound all polynomial coefficients uniformly on the coordinate unit sphere. A common ultrafilter suffices for bounded coefficients and field representatives at each fixed registration. The finer-cutoff limit precedes volume, and both precede the varying-window iteration. The argument does not require any comparison across growing lists before these limits.

The chosen fusion level satisfies $a_{m+1}/r\le16\ell_j$ and $a_m/r=O(\ell_j^2)=H^{o(1)}$. The centers have Euclidean norm $r/2$ and fit the required ancestor. The old and new chamber grids are nested by odd division. At window scale $T=h_k/r\ge b^{\xi/5}$ the ratio $a_k/a_m$ is $T$ up to fixed powers of $H$, and the large chamber contains the distinct earlier subchambers. The error in replacing $W$ by the flip-odd singleton is at most twice the single fusion cost. Bilinearity of the correlation adds a term quadratic in that cost, harmless once the fixed horizon is imposed. Passing to a sublimit of the bounded quota representatives uses fixed $m$, without requiring a uniform $k$-basis norm of this new singleton before applying the comparison at $R=1$.

The bound $b^{K+8\xi+o(1)}T_i^{8-D}\le b^{-2}T_i^{-1}$ has strict power slack. Dividing by the induction lower bound leaves an error uniform in all $i$. The near-unit interpolation values control *all* coefficients of $P_i-1$ since the interpolation degree is fixed before the level tends to infinity. In particular, for nodes in the following window, subtracting the evaluations at that window's first node cancels the entire constant term, while all other coefficients are multiplied by $O(b^{-\rho})$. More explicitly the new relative oscillation is at most $2C_L(\eta_j+\epsilon_j)b^{-\rho}+C'\epsilon_j$ after adjustment of constants using the lower factor $1/2$. Taking $\eta_j$ slowly decreasing closes the induction. An absolute error accumulated once per window would be inadequate. The final factor $2^{-(l-1)}$ is $T_l^{-o(1)}$ since $l\le\log T_l/(\rho\log b)$. This gives $C_r(h)\ge(r/h)^{8+o(1)}$ on the claimed sequence.

## Graded activation

The graded-shear norm bound is used at truncation $D=5$, total weight $8$ and $\alpha=3/4$. It requires through degree $11$ in the weak expansion, including the colliding exterior group. Rotation is applied to the weak estimates and spectators before taking a reflection norm. The rotated trace pairs have time offsets of size at most $r/4$, negligible relative to $d_r=r^{3/4}/4$. The reflected norm of each centering singleton is $O(r^{-3-\varepsilon})$. The desired term has weight $r^{-2-6(3/4)-\varepsilon}=r^{-6.5-\varepsilon}$ and the rotated stress norm is $O(r^{-3-\varepsilon})$. For $e_0>3/4$, the extra heat time is positive with the indicated spatial shift. Since $W=r^8\log^2(1/r)Y'_r$, the lower bound yields $\|Y'_r[d_r]\|\ge r^{-7+o(1)}$, leaving a half-power margin. Hence $|\lambda(r)|\ge r^{-4+o(1)}$. At fixed padding the smaller $O(r^{-2-\varepsilon})$ error gives the squared lower bound in each phase with nonzero fixed-padding stress norm. Common OPE coefficients, not equality of phase spectra, transfer the lower bound. No heat-decay rate at large time results from this ultraviolet normalization alone.

## Independent controls

This Python 3 standard-library test passed. Its interpolation cases probe all endpoint sign patterns in degrees one through five at a long step and allow adverse additive errors at both evaluations. It tests the induction mechanism, not uniformity in arbitrary degree. The gauge test contrasts disjoint and shared rotations.

```python
from fractions import Fraction as Q
from itertools import product
from math import prod
xi=Q(1,10**6)
for w4,wD in product([0,1,23,10**9],[0,2,300000,10**12]):
    K=160000+2*w4
    A=6*25734+6+2*w4
    assert (K+wD+1)-(A+3)==5588+wD
    assert K+wD+1-(A+1)-wD==5590
    assert K-1-(A+1)==5588
    D=10+(K+10)*5//xi
    assert K+8*xi-(xi/5)*(D-9)<-2
for B in [1,2,6,10]:
    for n in range(2,8):
        a=2*B**2+3
        mask=range(0,n*a,a)
        assert min(min(abs(i-j),n*a-abs(i-j)) for i in mask for j in mask if i!=j)>=B**2
def mean(f): return sum(f(x) for x in product([-1,1],repeat=2))/4
X=(5,2)
g=lambda x: (2+3*x[0],7-5*x[1])
assert mean(lambda x:prod(a-b for a,b in zip(X,g(x))))==(5-2)*(2-7)
assert sum(prod(a-b for a,b in zip(X,g((z,z)))) for z in [-1,1])/2!=(5-2)*(2-7)
for L in range(1,6):
    nodes=[Q(1,a) for a in range(1,L+2)]
    def val(Y,x):
        return sum(y*prod((x-b)/(a-b) for b in nodes if a!=b) for y,a in zip(Y,nodes))
    eta,eps,Qstep=Q(1,10**4),Q(1,10**6),10**8
    for signs in product([-1,1], repeat=L):
        Y=[Q(1)]+[1+s*eta for s in signs]
        c=val(Y,0)
        assert abs(c-1)<Q(1,2)
        J=[val(Y,x/Qstep) for x in nodes]
        assert J[0]-eps>=Q(1,2)
        assert max(abs(y-J[0])+2*eps for y in J)<=eta*(J[0]-eps)
assert 8-4*Q(1,4)==7 and 7-(2+6*Q(3,4))==Q(1,2)
print("16 pricing cases, 24 periodic grids, 2 gauge tests, 62 interpolations, activation margin passed")
```
