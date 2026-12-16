# Transverse weight versus the spin-two average

**Verdict.** Theorem 1.1 passes the independent mathematical review of §§1–4. The proof uses a loss depending on an arbitrarily fixed positive epsilon. The estimates supplied here cannot be promoted to a no-loss comparison, an exponential rate, or a gap without more input.

Stack+ packet `aa8a8d45db96bc43cc0a6c66b7b70f387f5947a161832a1640dc3ead2bb44f15` is stored at the workspace root. The packet artifact and the checked source both have SHA-256 `53ba6071cf2d94de4f5487a890eee7c34180f7210fb743b116992905aa9ea39a`. The separately supplied interface `work/scale-anomaly/hs3a.tmp` has SHA-256 `27a601ba99e3b2fc6adaf6896fc469e546c29069108151afd50d60d1d0620a40`. Its quoted upstream shell bound and relative-time tail estimate are external inputs to this review. I checked the implication of its stated Proposition for (1.4), including the apparent mismatch of radii.

## Intended result and checks

For a fixed Poincaré representation and fixed compact joint word in a bounded positive-energy band the claim is a bound on squared vacuum spectral weight, null component included, by a nearly linear power of the *same* stress's filtered spin-two weight. The approximate version takes a family of vacuum commutator estimates and a small charge norm instead. Neither statement depends on an infinite-volume comparison or a uniform cutoff limit.

- Lines 259–318. On the plateau twice differentiating the radial polynomial contributes `−2∑ Tii + 6T00 − 2Θ = 4T00`. Remaining terms are outside the causal shadow. At rest scalar polarization boosts to `T00=|p|² b/s` with `Θ=−3b`. The spin-two projector has the specified 2/3 entry. The null-rotation argument also works for a singular null-shell measure since positivity and covariance give an invariant range carrying a positive metric. A unipotent action there is trivial. In the two null generators the coefficients of nn, ne, ee and np successively force the invariant symmetric tensors to be combinations of pp and the metric. The derivatives and conservation remove them. Scaling the square gives powers `2+10−4−3+1=6`. No assumed null exclusion is needed.
- Lines 320–364. The real region on the curve is the union of intervals with `(D+1)/2 < |z| < 2c²/(D+1)`. At `c=(D+1)/(2 tan(π/8))` the Poisson measure of this union is 1/2. The largest `|t|+|x|` there is `4c²/(D+1)`. An additional unit for the finite difference still fits inside `20(D+2)`. The first difference and its translates in time are therefore controlled precisely where assumed. At the interior point the spectral multiplier is nonnegative with the claimed lower bound.
- Lines 370–424. Set `a=X*X`, `v=YΩ`, and `m_j=⟨v,a^jv⟩`. Cauchy–Schwarz for the two positive polynomial forms with insertions 1 and a gives log convexity at odd and even j. Hence `m_1 ≤ m_0^(1−1/m) m_m^(1/m)`, also if any moment vanishes by direct Cauchy–Schwarz. Locality moves both Y factors past the entire a power before the final bound by the product of norms. The smoothed previous G factor is thus retained exactly once. No bounded-word or self-adjoint-closure property enters. The same argument applies to joint tests, sector by sector in the finite lists, by approximation by tensor tests inside a fixed slightly enlarged box. For each fixed R take the approximation inside the continuous vacuum forms before any estimate that depends on R.
- Lines 444–507. A half-frequency singleton vanishes at its designated end even for vacuum energy zero, because the Fourier profile has a zero there. The moment argument moves a *singleton* only. At every non-end term the number of blocks strictly decreases. Products of the other slots can be held fixed to justify the endpoint use of the spectral theorem. A connected commutator block spanning a disconnected graph vanishes by splitting at the last commutator or by induction. Components separated by the spacelike graph criterion commute with all other components and their adjoints. Iterating the displayed Cauchy–Schwarz argument at most j times can require orders as high as j times 2^j, which are finite and independent of the profile support. All remaining time growth is polynomial with fixed exponent because the components can be translated independently *after* separating their norms. Each component has at least two slots, giving `R^(2r−l)≤1`. The uniform seminorm dependence follows from half-line integration by parts for compact profiles. Therefore the order k is chosen before fixing the larger support size. A zero-length constant slot is harmless because the derivative profile kills it.
- Lines 517–570. The rotated Sobolev argument differentiates only the translated word on the right of the rotation operator. The invariant spectral region costs no angular derivatives and the squared multiplier averages to at most a constant times `|p|^(−2)`. If d is smaller than `2L/R²` the unaveraged bound `R² < 2L/d` suffices. The post-average fourth norm uses only four ordinary translated words after inverse boost. Derivatives in the growing time filter are unnecessary for that bound, so its exponent is independent of m,k and the new support size.
- Lines 574–708. The quantifier in the induction is for every compact word. Thus the prior constants for the finitely many rotations and adjoints can be fixed before the next k, support size and charge. The bump filter lower bound on the unit interval costs a factor tending to one for each fixed choice of h and K₀. Above `4h log R` the modulus of each rescaled bump is at most a fixed number smaller than one and the first Fourier factor absorbs the time derivative. The new support size depends only on the new constants. On the retained region, `γ≥R^(1−κ)` gives `p₋≤2 R^(−2+2κ)` and `s≤4 E R^(−2+2κ)≤R^(−2+4κ)` eventually. The small-d sum converges by `2k>M₀+3`. The cost through V and the angular factor is at most `2κ(2N−6)+2κ` in the power of R. The remaining log powers fit within the strict margin in (4.4).
- Lines 710–776. Combining the two-constants and interpolation powers gives `V^(1/4) G^(3/4−1/(4m)) M^(1/(4m)) K^(1/(8m))`. Inserting G costs at most `3δ/16` and losing `α/(4m)` from the V exponent costs at most `(2N−6)/(4m)` as a power of R. The window condition on a cap follows from `p₊≥d` and `p₋≤2/(dR²)`. In particular `RE'≥1/2` and `RE'≤1+2 max(1,d)`. The support remains of order R because the large transverse coordinates are not magnified by the longitudinal boost. The cap count cancels the new R² weight exactly. Iteration uses finitely many steps chosen only after fixing epsilon and N. The high energy, tiny energy and `V_N≥1` exceptions are indeed trivial with the allowed polynomial and exponential constants.

## Approximate-charge interface

**Minor clarification recommended if invoking hs3a.** Its square sum is dyadic with a fixed prefactor, but Theorem 1.1 is for every R. Choose the dyadic r with `R≤r<2R`, and let `Q_R=Q^c_{0,r}`. The square sum gives `r²∥Q^c_{0,r}Ω∥→0`, hence `R∥Q_RΩ∥=o(R^(−1))`. Choose `L>2D₀+1`, let G bound the radius of supp g and choose `D>2D₀+2(G+1)+2`. The first word has total coordinate norm at most `2D₀R≤2D₀r`. The second has spacelike separation from every point of the charge box at least `(D−2D₀)R−(G+1)r>r`. Arbitrary translated polynomial-growth families still have that growth in r. If rapid decay failed uniformly for the R-dependent choices, pick a violating subsequence with distinct dyadic r and extend by zero on the other radii. This contradicts the family estimate in hs3a. The profiles are fixed after choosing D₀, and D is fixed before bounding the translations. No uniformity in the scale prefactor of the dyadic sum is required.

## Reproducible finite diagnostics

The following checks use deterministic sample points. They test the powers and the cap normalizations separately from the analytic argument. On Python 3 the 480 nonnormal matrix cases passed, with largest ratio of the two outer sides 0.9393. The maximum boundary ratio was 5.8284, below the permitted 20. The 5,000 cap cases had minimum boosted energy 1.016 and maximum rescaled energy 2.096. All 15 recurrence tests passed. The stable formula for p₋ avoids catastrophic cancellation near a null ray.

```python
from math import sqrt,exp,cos,sin,pi,tan,atan,log
from random import Random
r=Random(9480)
def op(X,Y):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]
def adj(X): return [[v.conjugate() for v in row] for row in zip(*X)]
def kron(X,Y): return [[a*b for a in x for b in y] for x in X for y in Y]
def vnorm(v): return sqrt(sum(abs(x[0])**2 for x in v))
def ev(v,X): return op(adj(v),op(X,v))[0][0].real
def rand(n,m):return [[complex(r.uniform(-1,1),r.uniform(-1,1)) for _ in range(m)] for _ in range(n)]
def power(A,n):return A if n==1 else op(A,power(A,n-1))
def eye(n):return [[int(i==j) for i in range(n)] for j in range(n)]
ratios=[]
for _ in range(120):
 v=rand(6,1); v=[[x[0]/vnorm(v)] for x in v]
 X=kron(eye(2),rand(3,3));Y=kron(rand(2,2),eye(3));a=op(adj(X),X);b=op(adj(Y),Y)
 y=op(Y,v)
 for m in (1,2,3,7):
  am=power(a,m)
  lhs=vnorm(op(X,y))**2; mid=vnorm(y)**(2-2/m)*ev(y,am)**(1/m); rhs=vnorm(y)**(2-2/m)*(vnorm(op(b,v))*vnorm(op(am,v)))**(1/m)
  assert lhs<=mid+1e-8 and mid<=rhs+1e-8
  ratios.append(lhs/rhs)
print('matrix checks',len(ratios),'max ratio',max(ratios))
cost=[]
for D in (0,1,2,5,16,256,1024,65536):
 c=(D+1)/(2*tan(pi/8)); assert abs(1-4/pi*atan((D+1)/(2*c))-.5)<1e-13
 cost.append((4*c*c/(D+1)+1)/(D+2))
print('boundary ratio',max(cost))
gam=[]
for i in range(5000):
 R=10**r.uniform(3,14); d=exp(r.uniform(-.24*log(R),log(log(R))));E=d*(1+r.random());s=r.random()/R**2
 p=sqrt(E**2-s);theta=.1*r.random()/(R*d);pplus=E+p*cos(theta);pminus=(s+p*p*sin(theta)**2)/pplus
 gamma=R*min(d,1); boosted=R*(gamma*pminus+pplus/gamma)/2
 assert .25<=boosted<=10*(1+d)
 gam.append((boosted,boosted/(1+d)))
print('cap min and rescaled max',min(x for x,y in gam),max(y for x,y in gam))
for N in (3.01,4,8,36,400):
 for eps in (1,.1,.001):
  a=0
  for j in range(128):
   if (2*N-6)*(1-a)<eps/2: break
   a=(1+3*a)/4
  assert abs(a-(1-(.75**j)))<1e-12 and (2*N-6)*(1-a)<eps/2
print('iteration checks 15')
```
