# Independent review of local lift recovery

## Snapshot and verdict

Stack+ packet `7dba4963f0798b3f98b43d910da258c2dc967728942c6341aa828c53ad58b405` passed integrity and current-evidence checks at the start of review. I read its 603-line `local-lifts.tex` at SHA-256 `df52618f48bdfa53b75ffab8cc8ab82189f253f8712078cf2196616ccecbde85`. This review concerns that snapshot and the proposed extension `work/reviews/lift_fixed.tex` at SHA-256 `d073f9a3e2436e0606e6c3a3bfd04ef9d8f7df29caae4b0113913e4c7eb5894b`. I reviewed source statements and proofs by inspection. I did not compile the full upstream Lean repository.

I found no blocking mathematical discrepancy in the exchange, the low-energy inclusion, or recovery of the separated hierarchy on the projected law under the stated size and identification assumptions. The main additional result is that for the calibrated family, a radius chosen separately for each label and desired power suffices for arbitrary fixed separated words in the mesh-first limit. A positive physical gap and a comparison with a separately selected quotient Wilson law remain open.

## Findings with severity and resolution

1. **Scope-critical, lines 463–548.** The recovered law is the pushforward of a specified Wilson law. Summing over lifts keeps the exact-cochain constraint. It gives no direct comparison with a separately run Wilson model on the quotient. The coincidence of the mixed separated hierarchy permits the original phase space, identified labels and selected character to be retained. It does not imply that unrelated selections of pure phases agree. The text observes these limits. A claim about the latter model would require a separate universality and phase-identification argument. A claim about the entire local space requires totality of the indicated words, as explicitly hypothesized. The argument supplies no line or bundle data absent from those words.
2. **Substantial extension, lines 403–461.** The growing radius in the snapshot is sufficient under the general size condition. Fixed radii for all separated words at any preassigned power follow from simultaneous lift exchange and bounds on reflected arrays of each single label. The exact radius condition in the proposed insert is $\kappa(cR_\lambda-b_\lambda)>M$ for $\beta\ge\kappa\log(1/a)$ and $\log(1+\|X_\lambda\|_\infty)\le b_\lambda\beta$. No dependence on the other letters or word length is needed. The proof uses complex reflection, including conjugation. In the fallback argument using the companion conditional-localization estimates, one must choose the physical period first, then the macroscopic cell size, then the level for the repeated array of a fixed finite number of copies, then remove the terminal cutoff. That proof gives no bound uniform in a simultaneously diverging number of copies.
3. **Sharp limitation on the extension.** For the free local rule on the sign cover onto the trivial group, the proposed insert proves an error at least $\exp(-C\beta R)$ uniformly for $R\ge1$ and $\beta\ge2$. The proof selects a strictly positive term on a rectangular prism in the duplication proof of the [Kelly–Sherman inequality](https://doi.org/10.1063/1.1664600). The reference is D. G. Kelly and S. Sherman, J. Math. Phys. 9 (1968), 466–484. Taking a direct product includes a nontrivial compact quotient and a disconnected covering group. Consequently uniform accuracy beyond every power cannot generally follow from a single fixed radius for this rule. Whether it holds for a connected simple covering group is a different question. This limitation concerns the local formula and says nothing against the actual conditional expectation.
4. **Minor, lines 489–516.** The $O(b_N)$ size condition is justified at fixed depth for fixed or bounded reference coefficients. If describing larger cutoff-dependent families, keep the latter qualification explicit. The primitive estimated coefficient is at the chosen reference depth, which rules out using a bound on a different terminal parameter as if it were normalized there. The manuscript uses the calibrated cylinders and the fixed-depth hypothesis. An explicit bound on the reference labels removes any ambiguity.

## Source trace

* On the [assessed revision](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028), `Source/Construction.lean` lines 42–68 identify the factory cylinder, normalized reference value and calibrated transfer. `Source/Insertion.lean` lines 77–113 identify the terminal stencil with $a_N^{-d}$ times the scaled fixed section and give the backward coefficient bound and bare coordinate equality. Apply the backward inequality to the actual inverse image of the reference vector under `terminal`. The terminal coefficient size is bounded by the reference size times $\prod_{j>\mathrm{ref}}^N C_j$. The column inequality of `RG/History.lean` yields $\log C_j\le\log L_{j-1}$ once the stage index is at least one. Since $a_j=a_{j-1}/L_{j-1}$, the product is at most $C/a_N$. The remaining growth on a compact stencil is a fixed power of $t_N^{-1}\le\sqrt{b_N}$. With $\beta_N\in[b_N/2,2b_N]$, the size condition for the fixed-radius result follows. `Source/Construction.lean` lines 70–99 give the actual translation, reality and signed symmetry identities.
* The needed prior array work is already present in [`Extraction/Around.lean`](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Extraction/Around.lean#L24-L120) and [`Extraction/Held.lean`](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Extraction/Held.lean#L55-L115). The local copies have Git blob IDs `dd63db78067fe6f4785fc926d3e65df22f777014` and `1c7cf8b2e75867259302a164f4835c04ebcec945`. `Spin.uses` includes a conjugation controlled by the parity of reflections. `Around.interior_from` passes from centered budgets for an orientation orbit to a bound for an arbitrary interior cell offset with a margin. `Around.image_` supplies the finite orientation budgets given `CenteredBook`. In `fits_budget` the individual `X.rootTest` bound occurs before planting the mixed word. This is sufficient for the use in the insert. The direct proof in the insert instead obtains alignment by shifting a tiling one step, bracketing the anchor coordinate by nested-grid points and using the companion finite $L^1$ estimate at fixed period. Merely invoking pointwise convergence on generic configurations would not justify the reflected arrays because their distinct points can agree in several coordinates.

## Checks on the finite and spectral arguments

* **Lines 167–230.** The discrepancy is multiplicative with $a_e=V_eU_e^{-1}$, so the correct exchange is $(U,V)\mapsto(bU,b^{-1}V)$ for $\mathrm{d}b=c'$. Here $\mathrm d$ denotes the cellular coboundary. On all chosen plaquettes the second holonomy is multiplied by $(c')^{-1}$. On each elementary three-cube either all nontrivial entries or none are retained, so $\mathrm{d}c'=1$, including after trivial extension beyond the margin. The dual cycle bounds in a finite rectangular dual box since its second homology is zero with every abelian coefficient group. The dual three-chain gives a compactly supported one-cochain after choosing the dual orientation. The $s+3R$ path bound and the extra layers leave the filling strictly interior. The leftover flat cochain on $I$ is a vertex gauge since the filled cubical box is contractible. The support and selection survive the exchange, but an arbitrary deterministic filling need not yield an involution. Recomputing the original filling from the inverted selected discrepancies gives the inverse. Tests below distinguish this point over a group of odd order.
* **Lines 232–316.** Each unoriented plaquette belongs to four unit four-cubes. Dissemination of the cost $\beta/8$ therefore leaves inverse coupling $\beta/2$. The normalization bound from the small-link Haar balls is uniform in the torus. For the actual two-replica law both marginals have the original Wilson measure and the shared data are only the projected links on the box. For the free law the original lift is one term of the local partition sum, yielding the second estimate. The exchange is interior so no exterior coupling is altered. In the simultaneous version the first box permitting exchange stays the first permitting exchange after the change. Independence given the original links factors the differences, while cost on the union of disjoint boxes charges every large component event.
* **Lines 318–402.** On positive-time cylinders time translation is symmetric and reflection positivity gives log-convex squared norms under repeated translation. Boundedness implies contraction, including null vectors. The projected closed subspace is invariant and hence reducing. For fixed $n$, conditioning on the projected links in the shifted box gives a uniformly equicontinuous sequence in volume since only the finitely many incident plaquette terms enter log ratios. A uniform subsequential limit is enough for the distance to the closed projected subspace, so the selected subsequence need not be common for all $n$. The reflected error is an exterior test. The bound on the squared distance has exponent $c\beta n/10$ up to bounded rounding loss and a polynomial, while any spectral weight in $[0,b]$ would cost at least $\exp(-2bn)$. The threshold $c\beta/20$ is correct in lattice units, excluding $\ker T$ from the logarithm as stated. This is an inclusion into the projected sector, and a gap in that sector remains a separate requirement.
* **Lines 403–487.** The general radius satisfies $v_B=O(\beta)$, so $v_B\log(2+\beta)=o(\beta^{5/4})$ and $aR\to0$. Fixed-word telescoping is valid for pairwise positive physical separations. The comparison survives polynomial summation and the mesh-first extraction. At logarithmic size $O(\beta)$, any $R\to\infty$ with $R^3\log\beta=o(\beta)$ also yields all powers by the same argument. This does not give fixed-radius accuracy beyond all powers.

## Exact discriminating tests

The following Python code uses only integer arithmetic and the standard library. The first test takes two disjoint six-face stars and a flat vertex gauge direction in a $C_6$ lift of a $C_2$ projection. The reference weights $16,8,2,1,2,8$ are proportional to the Wilson weights in the faithful character at $\beta=2\log 2$. This is a restricted finite cochain test. It detects the wrong sign of the second lift and distinguishes invertibility from involutivity. The second test realizes complex slab kernels as real block matrices. It checks midpoint estimates, bracketing, and words with distinct complex labels. Omitting conjugation gives a zero right side for a nonzero test. The final test verifies all edge multiplicities and parity choices in six prisms of increasing size.

```python
from itertools import product
from math import prod

# C6 over C2. Two disjoint oriented six-face stars and one flat
# vertex coboundary supply the three C3 coordinates of each lift.
G = list(product(range(3), repeat=3))
signs = (1,-1,1,-1,1,-1)
def faces(x):
    return tuple((a+2*e*x)%6 for a,e in zip((0,0,1,4,0,2),signs))

def W(u):
    return prod((16,8,2,1,2,8)[a] for x in u[:2] for a in faces(x))

def swap(pair, wrong=False):
    u,v = pair
    c = (v[0]-u[0])%3
    b = (c,0,int(c!=0))
    return (tuple((x+y)%3 for x,y in zip(u,b)),
            tuple((x+(1 if wrong else -1)*y)%3 for x,y in zip(v,b)))

pairs = list(product(G,G))
assert len(set(map(swap,pairs)))==len(pairs)
assert len(set(map(W,G)))>1
for u,v in pairs:
    r,s = swap((u,v))
    assert faces(r[0])==faces(v[0]) and faces(s[0])==faces(u[0])
    assert (r[1],s[1])==(u[1],v[1]) and W(r)*W(s)==W(u)*W(v)
bad = sum(swap((u,v),True)[1][0]!=u[0] for u,v in pairs)
nonsquare = sum(swap(swap(p))!=p for p in pairs)
assert bad and nonsquare
print(len(pairs),bad,nonsquare)

# Gaussian integer matrices, encoded by 4-by-4 real integer matrices.
def mat(r,i=(0,0,0,0)):
    return tuple(tuple(r[2*(a%2)+b%2] if a//2==b//2
            else (1 if a>=2 else -1)*i[2*(a%2)+b%2]
            for b in range(4)) for a in range(4))

def mul(A,B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col))
            for col in zip(*B)) for row in A)

def adj(A):
    return tuple(zip(*A))

def tr(A):
    return (A[0][0]+A[1][1], A[2][0]+A[3][1])

Id = mat((1,0,0,1))
def times(*xs):
    r = Id
    for x in xs:
        r = mul(r,x)
    return r

def board(A):
    p,q = tr(times(A,adj(A),A,adj(A)))
    assert q==0 and p>=0
    return p

nmid = nword = 0
for t in [(4,1,1,3),(1,2,2,1),(1,1,1,1)]:
    T = mat(t)
    ks = []
    for B in [mat((1,0,0,0),(0,1,0,0)),mat((3,1,0,2),(1,-1,1,0)),
              mat((2,3,-1,1),(2,3,-1,1))]:
        K = [times(*([T]*x+[B]+[T]*(11-x))) for x in range(12)]
        d = [board(A) for A in K]
        for j in range(1,11):
            assert d[j]**2 <= d[j-1]*d[j+1]
            if 3 < j < 9:
                assert d[j] <= max(d[3*(j//3)],d[3*(j//3)+3])
            nmid += 1
        ks += [K[2],K[5]]
    estimates = list(map(board,ks))
    for a,b,c,d in product(range(len(ks)),repeat=4):
        p,q = tr(times(ks[a],ks[b],ks[c],ks[d]))
        assert (p*p+q*q)**2 <= prod(estimates[j] for j in [a,b,c,d])
        nword += 1
A = mat((1,0,0,0),(0,1,0,0))
AT = mat((1,0,0,0),(0,0,1,0))
assert tr(times(A,AT,A,AT))==(0,0)
assert tr(times(A,A,A,A))==(1,0) and board(A)==4
print(nmid,nword,"adjoint control passed")

def face(vs):
    return {tuple(sorted((a,b))) for a,b in zip(vs,vs[1:]+vs[:1])}

for R in (1,2,5,10,30,100):
    L = 4*R+10
    corners = [(0,0),(1,0),(1,1),(0,1)]
    def rim(z):
        return [(x,y,z) for x,y in corners]
    ends = [face(rim(z)) for z in (0,L)]
    walls = []
    for z in range(L):
        a,b = rim(z),rim(z+1)
        for i in range(4):
            walls.append(face([a[i-1],a[i],b[i],b[i-1]]))
    path = [ends[0]]+walls[::4]+[ends[1]]
    crossed = {next(iter(g & h)) for g,h in zip(path,path[1:])}
    counts = {}
    for f in ends+walls:
        for e in f:
            counts[e] = 1+counts.get(e,0)
        assert len(f & crossed)%2 == int(f in ends)
    F = len(ends+walls)
    assert len(crossed)==L+1 and F==4*L+2
    assert len(counts)==2*F and set(counts.values())=={2}
print("prism path and parity passed")
```

The executed output was

```text
729 486 486
90 3888 adjoint control passed
prism path and parity passed
```

The first line records all 729 pairs, 486 failures of the wrong-sign rule, and 486 pairs where the chosen bijection squared is not the identity. These checks are finite controls and carry no numerical claim concerning a continuum spectrum.


## Follow-up review of the proposed free-law improvement

**Substantial strengthening, no blocking flaw found.** The owner subsequently proposed erasing a prescribed discrepancy component in the free replica alone, including components meeting the boundary. This improves the estimates used in the snapshot and in the fixed-stencil insert. In the latter one can replace $C\exp(Cv_{B_i}\log(2+\beta)-c\beta R_i)$ by $C|I_i|\exp(-c'\beta R_i)$ per occurrence. Here $|I_i|$ counts sites of the original support box, and the threshold condition uses the resulting $c'$.

For fixed $U$ prescribe a connected component $P$ of the discrepancy support in each relevant box, including its nonidentity central values $c_p$. Extend by the identity to other plaquettes **of the box**. On any internal three-cell the prescribed component contains every nontrivial face or none, so the resulting cochain is closed. The cubical box is contractible and $H^2(B;A)=0$. Choose a primitive $b$ on its links depending only on the prescription. There is no support requirement on the boundary here. Multiplication $V\mapsto b^{-1}V$ is injective on the prescribed event and preserves projections. It replaces $V_p$ by $U_p$ on $P$ and preserves all other internal holonomies. By the free conditional denominator, its probability given $U$ is at most
\[
 \min\left(1,\exp\left[-\beta\left(\delta|P|-2\sum_{p\in P}w(U_p)\right)\right]\right).
\]
Indeed the cost decrease on $P$ is at least the quantity in parentheses. This remains true for multiple independently sampled free replicas on disjoint boxes with the sums taken on their union. For any real $z$, $\min(1,e^{-z})\le e^{-z/16}$. Applying the local action lemma to the union yields
\[
 \exp\left[\big(C\log(2+\beta)-\beta\delta/16\big)\sum_i |P_i|\right].
\]
There are at most $C|I_i| C_1^k (|A|-1)^k$ possible prescriptions of size $k$ meeting the insertion box, by a walk on the bounded degree graph. Summing over $k\ge R_i$ gives the stated product. For the actual two-replica law the original two-marginal argument already allows the same improvement in the counting factor from $v_B$ to $C|I|$. This proof for the free law does not apply to an arbitrary fixed exterior.

**Boundary test.** On a corner edge of a four-box exactly three incident faces are internal. For the sign group, changing the edge from positive to negative while the other internal links are positive costs six units of free action. Set the three exterior opposite translates of that edge to negative with all other exterior links positive. This cancels the six-unit cost exactly in the full action. A primitive on boundary links is legitimate only in the free rule. The following code also tests the erasure orientation and cost bound on all three-face configurations of the $C_6$ example. It returned `432 38 free and exterior control passed`.

```python
from itertools import product

# C6, projection to C2. L(k) is twice the normalized Wilson cost.
L = [0,1,3,4,3,1]
assert min(L[k]+L[(k+b)%6] for k in range(6) for b in (2,4)) == 2
tests = strict = 0
for p in product(range(6),repeat=3):
    for b in (2,4):
        v = [(k+b)%6 for k in p]
        assert tuple((k-b)%6 for k in v)==p
        delta = sum(L[r]-L[k] for k,r in zip(p,v))
        alpha = 6-2*sum(L[k] for k in p)
        assert delta >= alpha
        tests += 1
        strict += int(alpha>0)

# C2, negating a corner edge. First three faces belong to B.
U = (1,1,1,-1,-1,-1)
V = tuple(-p for p in U)
cost = lambda f: sum(1-x for x in f)
assert cost(V[:3])-cost(U[:3])==6
assert cost(V)-cost(U)==0
print(tests,strict,"free and exterior control passed")
```

### Further implications and scope

* For the spectral inclusion at fixed $n$ use the explicit continuous local replacement. The bound with $C|I|$ passes directly to any local weak limit by continuity. This removes the compactness argument for the ambient conditional probability, and gives the same spectral cutoff.
* At fixed $\beta$ the same argument gives conditional total variation control, with total variation defined as the supremum of differences on events. Include the entire projection and original links outside the surrounding box in the data. For any event testing the data and $U|_I$, average its indicator over the finite vertex gauges in $A$ on $I$. These transformations preserve the data, and the joint laws of $U$ and of the free replica on $B$ are invariant under the respective transformations. The averaged test is unchanged by any flat central cochain on $I$. Thus exchange bounds the difference between the joint laws with the actual and free interior by $C|I|\exp(-c\beta R)$. The bound extends to a local weak limit, since integration against the finite free kernel preserves continuity and total variation is lower semicontinuous under weak convergence on the compact configuration space. Disintegration gives the integrated total variation of the two conditional interior laws. By projection and the triangle inequality this also bounds, up to a factor two, the mean conditional dependence between the interior and exterior given the entire projection. In particular the decreasing sigma fields generated by the whole projection and the exterior of increasing boxes have intersection equal to the projection sigma field modulo completion. Apply reverse martingale convergence to each bounded local cylinder, then use density. This is a statement under the inherited law. It gives no uniform bound for every prescribed exterior and no general uniqueness assertion for all infinite-volume boundary conditions.
* With a common envelope $L(a)=o(\beta/a)$ for the log norms and support radii $s(a)=o(1/a)$, one may use $R=\lceil\sqrt{(1+L(a)/\beta)/a}\rceil$ for all insertions. Then $aR\to0$, and $\beta R$ dominates the envelope, $\log |I|$ and every fixed multiple of $\log(1/a)$ in the logarithmic tuning regime. This extends the elementary separated comparison to mesoscopic insertions. The common envelope matters when telescoping a word. The repeated-array proof can instead assign bounds per label under its stronger moment hypotheses.
* A Wilson loop on a contour $\gamma$ inside the box needs only components meeting a specified spanning cellular two-chain $S$ whose boundary is $\gamma$. Multiplicative Stokes for the central cochain then gives exchange of its holonomy. The counting factor becomes $C|\operatorname{supp} S|$. This distinction is consequential. On a thin tube supporting a flat central cochain with nontrivial holonomy on $\gamma$, a center-charged loop may have free lift average exactly zero by the change of variables by that flat cochain. For the sign group in the ambient box the high-temperature expansion gives $\mathbb E\chi_\gamma\ge(\tanh\beta)^{|S|}$ by adding the fixed mod-two spanning chain to each closed surface. Thus the recovery argument on a box does not yield a genuine line observable of the quotient theory.
