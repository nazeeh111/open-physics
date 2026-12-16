# Joined coverings and conditional collar estimates

Stack+ packet **d9c4514304e7ee69a867eece559be2c7c853e72214f20e01ab04137df1014680** verified against the stated project. The source SHA-256 under review is **b10b2956970227b1cbcfb989517b1a9af0edde80fdf331434fb37fdedc750377**. Sections 3–5 pass under the stated local estimates and the common repair rule.

## Common geometry and signed terms

For the separated case each closed box reads at most one of $A,C$. Its status in a crossed field is inherited from one of the two original fields. Prescribing the union of their bad boxes, then sweeping all possible dual edges before looking at the actual coefficients, gives the same repair regions and available reads for all four fields. Individual corrections can differ. Independence of the selected subset follows from using the original data for each region, the same tie-breaking choices, and the same perturbation at each internal link. A changed region has at most $Cq^4 n$ internal links. The bound on the change of its log density and the one-sided action estimate give the claimed removal cost, since $bq^4=O(M_1)$ and $bH^{1/4}=o(M_1)$. A crossed-field probability estimate is unnecessary.

The Boolean expansion tests whether each region meeting the one-step enlargement is retained. The coefficients vanish unless every index supplying the inventory is incident. Exact coverage therefore restricts to each incidence component, and summing optional exclusion edges enforces disjointness. Optional edges forming loops after contraction cancel. For the others the greedy least spanning tree partitions the connected choices into intervals of edge subsets. The absolute signed sum is bounded by the count of spanning trees, also with parallel edges. Each lifted tree fixes one optional-edge assignment for the given incidence data. Possible choices of incidence were paid for by the coefficient sum before applying the tree bound. The resulting size inequalities use $3+16\log 3<100$ and $q^4e^{-H^{1/10}}\to0$. Rooted tree summation at the least unprocessed index bounds the partition product before the artificial region weights are removed. The exact result is a convolution exponential on subsets. For products of two such sums the connected partition is the join, obtained by identifying the two copies of each index. Replacing it with the sum of the two original logarithms in the convolution algebra would fail.

## Nonincident corrected links

Weights at an absent index can depend on the data of that region through its repaired links. Including a common superset of all available reads, including flag tests at isolated indices, makes the two cancellation maps bijections on each omission class. In the surviving terms choose one possible read on each side. The ordinary radius is $O(q)$ and each remote read uses the data of one original component of size $k_R$ within $O(qk_R)$, even if several components contributed to its corrected face. Only those two reads need be connected for the lower bound on total length. A nonincident original component is included in full in $U^+$ and needs no enlargement or iteration. If both reads use it the cost doubles by a constant factor.

In a pruned tree with $u$ indices, $v$ terms and at most two terminal terms the term degree sum is at least $2v-2$, hence the index degree sum is at most $2u$. Connecting each index internally and attaching the terms costs $O(q n(U))$. The remaining ball traversals and term attachments cost $O(B l+B u)$, and $B<q$. This proves the walk estimate with the two remote costs included. Sparsity at $K M B$ absorbs the $q n(U^+)$ term because $q=o(MB)$. The surviving factor $e^{-2l}$ supplies the exponential in $d(U)/B$. The summation over index subsets can be bounded by ordered increments to first visits of distinct corners, costing $C B^4$ per visit. This does not require a further factorial.

A discriminating algebraic control uses three region indicators $(i,j,k)$ and a forced weight at the middle region $t j(1+\epsilon(1-i)(1-k)ac)$. The two outer repaired links read data $a,c$. The Boolean coefficient with only $j$ incident is $t(1+\epsilon ac)$. Its singleton joined difference is $t^2\epsilon(a-b)(c-d)$ for two pairs $(a,c),(b,d)$ of original data. It survives with neither outer index incident. Omitting such remote reads would give a false cancellation. The example tests the combinatorics and makes no claim about a particular microscopic Wilson field.

## Area cost

Two conditionally independent replicas have the original marginal law. For each assignment of $k$ specified boxes to the replicas, Cauchy–Schwarz gives the product of square-root probabilities on the two copies. The prescribed-bad-set estimate absorbs $2^k$ choices after decreasing its constant. Winding costs an exponential in $H_0 N_0$ and the diameter is $O(qN_0)$. At every fixed starting link the number of placements of $j$ visited representatives in the dyadic class $[s,2s)$ is at most $[C(1+e^{H_0s/32})]^{4j}$. The requirement $sj$ distinct marked boxes gives exponential decay after the connected-set count. On the good event the deterministic part of the size estimate is at most $4L\sum_{s\le L}s<8L^2$ over dyadic $s$. The other term is exponentially small in $H_0$ times the walk length. Absorbing this latter cost in the dense case gives the root-exponential tail in $m$. The bound on the union of all witnesses at the same start follows by counting corners in one radius $K M B N_x$ ball. It therefore covers overlapping choices of $U$ at the stated cost. Finally $N_x>0$ implies $N_x\ge d(x,C)/(KMB)$. This gives the sum over starting links and the resulting area dependence.

I tested the remote-read example exactly, checked alternating connected sums for 70 multigraphs and checked 400 dyadic area allowances. These verifications concern the conditional information argument. They do not establish suppression of transmission through an unobserved sequence of collars or a spectral gap.

```python
"""Independent read-vs-incidence and graph cancellation controls."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import log
from random import Random


def remote_reads():
    # The central forced term is present at index 1. If 0 and 2
    # are repaired, a and c enter through their corrected links.
    eps=Q(-1,29)
    t=Q(1,10**60)
    vals=([1,2],[3,4])
    for a,c in product(*vals):
        def term(mask):
            i,j,k=mask
            return t*j*(1+eps*(1-i)*(1-k)*a*c)
        incidence={(i,j,k):sum((-1)**(i+j+k-u-v-w)*term((u,v,w))
             for u,v,w in product(range(i+1),range(j+1),range(k+1)))
             for i,j,k in product((0,1),repeat=3)}
        assert incidence[0,1,0]==t*(1+eps*a*c)>0
        assert sum(incidence.values())==t
        assert sum(abs(x) for x in incidence.values())<3**3*t
    def g(a,c):
        return t*(1+eps*a*c)
    for a,b,c,d in product(*[range(1,5)]*4):
        # The singleton is its own joined cumulant.
        delta=g(a,c)*g(b,d)-g(a,d)*g(b,c)
        assert delta==t*t*eps*(a-b)*(c-d)
        assert bool(delta)==(a!=b and c!=d)
    print("Two possible remote reads matter even for a singleton incidence.")


def edge_test(n,edges):
    def connected(chosen):
        reached={0}
        while True:
            new=reached.union(*(set(e) for e in chosen if set(e)&reached))
            if new==reached:
                return len(reached)==n
            reached=new
    a=b=0
    for m in range(n-1,len(edges)+1):
        for chosen in combinations(edges,m):
            if connected(chosen):
                a+=(-1)**m
                b+=int(m==n-1)
    assert abs(a)<=b
    if any(i==j for i,j in edges):
        assert a==0


def optional():
    rng=Random(241214)
    for n in range(1,6):
        for _ in range(14):
            edges=[(i,i+1) for i in range(n-1)]
            edges.extend((rng.randrange(n),rng.randrange(n)) for _ in range(4))
            edge_test(n,edges)
    print("70 multigraph alternating sums, including loops and parallel edges, pass.")


def dyadic():
    # For dyadic s, test the explicit threshold geometry with fresh counts.
    rng=Random(7811)
    for _ in range(400):
        L=rng.randrange(1,1001)
        D=rng.randrange(1,10**8)
        z=Q(1,32)  # exp(-H0/32)
        count=0
        for s in (1,2,4,8,16,32,64,128,256):
            m=rng.randint(0,int((L//s if s<=L else 0)+z**s*D))
            count+=4*s*s*m
        # Sum over all integers bounds the sum over dyadic s.
        assert count<=8*L*L+4*D*z*(1+z)/(1-z)**3
    print("400 quadratic-area sums obey the geometric bound.")


remote_reads()
optional()
dyadic()

```
