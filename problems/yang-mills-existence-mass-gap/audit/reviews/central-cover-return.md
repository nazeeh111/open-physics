# Independent review of the central extension and walk count

I verified Stack+ packet **94f79d53da676ed06f20a334d968d99ec16141d01b75fe15291779ac008b049f** against the project. The manuscript under review had SHA-256 **7fe7f32ea395187e607673d11ec002a256f43c2e259aaea3249228e5e9ead245**. Sections 2 and 3 pass. I checked the interaction with later hypotheses and the scope of the spectral inference. This review takes the earlier localization, chessboard and phase-selection inputs as conditional results.

## Central repair

Canonical small lifts are equivariant under conjugation, so a lifted plaquette divided by its small lift is central and unchanged by moving the basepoint. Changing the chosen lifts changes the defects by a coboundary. In a flat elementary cube a vertex frame exists because square boundaries generate all circuits of its graph modulo homotopy. Hence the signed defect sum is zero, and compactness of the lifted link space gives a common smallness threshold. One only needs to define the canonical lift on that neighborhood. Faces containing large plaquettes are assigned coarse value zero directly. This avoids requiring a globally conjugation-equivariant lift of arbitrary elements.

Coarse subdivision cancels interior fine faces in the three-cell identity. A three-cell carrying nonzero coboundary therefore has a plaquette above the auxiliary threshold, shared by both adjoining boxes. The resulting dual cycle decomposes over the prescribed components, including supersets larger than the actual bad boxes. Using the tree lift, each extra adjacency has discrepancy a period multiple with each coordinate smaller than the period. The sweep identity is a chain homotopy with the endpoint paths of parallel edges accounting for the projected collapsed edges. At most $4k_R$ oriented positive edges and four sweeps of length at most $2k_R+3$ suffice. Sweeping all possible edges independent of the coefficients gives the stated geometric dependence.

All boxes incident to a face with a correction are included in its enlargement. Thus boundary two-faces incident also to unselected boxes have the required unchanged coarse defect. A two-cell can realize a prescribed central sum by changing one boundary lift before extension and restoring it afterward. The projection of the boundary is unchanged. On a three-cell the signed sum over its spherical boundary vanishes, exactly the obstruction to removing the fine defects there by edge factors. On a four-cell the elementary identity gives a closed two-cochain on the boundary three-sphere, and the second cohomology vanishes for the finite kernel, including noncyclic kernels. This local use of exactness allows a nonzero global torus class. The simply connected cubical lemma in Section 3 of the companion *Conditional localization of gauge observables at a fixed block scale* only requires boundary plaquette bounds in the cover and retains the links. At each step the lifted boundary has canonical small plaquettes after stripping factors. The extension constants can first be fixed from the lifted $1/q^2$ bound. Taking $A_0$ sufficiently large, followed by $C_0$ large compared with $A_0^2$, gives the claimed slack. Independent Haar-ball perturbations preserve it. A countable dense choice must use strict slack, as stated.

The slab-angle construction has curl $1-m^2$ at the transverse origin and one on the rest of the square. Its signed sum on the whole transverse torus is zero in the integer angles, while reduction to the canonical lifts contributes the nonzero central parity. A globally small configuration has constant transverse parity by summing the elementary cube identity between slices. The chosen $x,u$ coordinates are strictly interior to their coarse intervals. Distinct chosen slices cannot share a box containing the transverse links that change these parities. This tests a worst-case deterministic cost and does not bound the frequency of such fields.

## Dyadic summation and subsequent scope

The initial sites for the walk count are the fixed insertion centers. With $m$ visits and $D=m e^{hs/32}$ total length, one can bound the number of signed coordinate sequences by $2^{4m}\binom{4m+\lfloor4D\rfloor}{4m}$. The order is the order along the walks, so no independent factor $m!$ occurs. Periodicity only creates possible duplicate representations. The bounded number of starts adds at most an exponential in $m$. Connected sets rooted there cost $C^{sm}$ after summing the dyadic size range. Disjointness of the original components allows the $e^{-hsm}$ estimate. For large $h$ this leaves the printed $e^{-hsm/2}$. Dyadic levels $s\le K$ cost at most a logarithmic multiple of $e^{-hK/2}$ and the remaining levels give a geometric tail. The deterministic allowance contributes $4K\sum_{s\le K}s<8K^2$ over dyadic $s$, while $\sum_s 4s^2 e^{-hs/32}$ is exponentially small in $h$. The winding exclusion and size comparability are necessary for the stated placement-independent winding bound.

The enlarged regions remain connected and all original components contributing correction data to a face lie in that region. An additional enlargement reaching a local agreement ball from outside would force a connected region crossing the specified annulus in one of the two fields. This is ruled out by the density test when $q=o(MB)$. The conditional moment step retains the explicit action-cost and marked-density hypotheses. The estimate for a fixed tilted mean uses truncation before division by that mean. No uniform lower bound on a shrinking phase neighborhood enters that order of limits. In the final embedding the optimized time scales as $\lambda_r^2/u^2$ and the exponent as $\lambda_r^2/u$. Rounding costs $e^{u a_r}$. This is absolute error on each fixed word and does not imply an empty interval. No proof of the Wilson inputs or of a Yang–Mills gap follows from this review.

## Independent controls

I computed integer cellular coboundaries on all equal-sided subdivisions of the cube boundaries for side lengths one through three in dimensions three and four. Consecutive coboundaries composed to zero exactly. Over each of the fields of orders 2, 3, 5 and 7, the second cohomology dimension was one for the two-sphere and zero for the three-sphere. The two-sphere result is a negative control against omitting the total-defect condition. The separate walk controls passed 20 placement counts and 513 dyadic sums.

```python
"""Boundary cochain ranks and dyadic walk budgets independently of the sweep."""
from itertools import combinations,product
from math import comb


def boundary_cube(d,n):
    cells=[]
    for k in range(d):
        choices=[]
        for axes in combinations(range(d),k):
            for x in product(*(range(n+int(i not in axes)) for i in range(d))):
                if any(i not in axes and x[i] in (0,n) for i in range(d)):
                    choices.append((axes,x))
        cells.append(choices)
    return cells


def coboundary(cells,q):
    small={c:i for i,c in enumerate(cells[q])}
    for axes,x in cells[q+1]:
        row={}
        for j,a in enumerate(axes):
            rem=axes[:j]+axes[j+1:]
            y=x[:a]+(x[a]+1,)+x[a+1:]
            row[small[rem,y]]=(-1)**j
            row[small[rem,x]]=-(-1)**j
        yield row


def rank(rows,p):
    basis={}
    for row in rows:
        v={i:x%p for i,x in row.items() if x%p}
        while v:
            k=min(v)
            if k not in basis:
                inv=pow(v[k],-1,p)
                basis[k]={j:c*inv%p for j,c in v.items()}
                break
            t=v[k]
            for j,c in basis[k].items():
                v[j]=(v.get(j,0)-t*c)%p
                if not v[j]:
                    del v[j]
    return len(basis)


def sphere(d,n):
    c=boundary_cube(d,n)
    maps=[list(coboundary(c,q)) for q in range(d-1)]
    for a,b in zip(maps,maps[1:]):
        for row in b:
            total={}
            for i,co in row.items():
                for j,w in a[i].items():
                    total[j]=total.get(j,0)+co*w
            assert not any(total.values())
    for p in [2,3,5,7]:
        ranks=[rank(mat,p) for mat in maps]
        h2=len(c[2])-ranks[1]-(ranks[2] if d>3 else 0)
        assert h2==int(d==3)
    print("dimension",d,"side",n,"cell counts",list(map(len,c)),"H² dimension",h2)


def walk_panels():
    checks=0
    for budget,m in product([2,7,17,63,513],[1,2,4,16]):
        slots=4*m
        increments=2**slots*comb(slots*(1+budget),slots)
        assert increments <= (6*(1+budget))**slots
        checks+=1
    for K in range(1,514):
        allowance=sum(4*(2**j)*K for j in range(K.bit_length()))
        assert allowance<8*K*K
    print(checks,"placement bounds and 513 dyadic sums pass")


for d,n in product((3,4),(1,2,3)):
    sphere(d,n)
walk_panels()

```
