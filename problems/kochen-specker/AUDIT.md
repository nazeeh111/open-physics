# How much of the lower bound has been checked?

**The unrestricted minimum is still open.** The [project tracking the December searches](https://kochen-specker.info/) gives 31 as the smallest known example and labels 29 provisional. Here a complete search through 25 gives an independent [lower bound of 26](LOWER.md). This note records the difference between the two claims and what the extra data actually establish.

A graph in an output list is just a finite set of required perpendicularities. If no realisation exists, we can rule out that row. To prove a lower bound we must also know that *every* smaller real counterexample would have reached such a row or an earlier valid rejection. Counting inputs and checking outputs can both succeed when an internal branch has been skipped.

## 1. What was verified

| Scope | Independent check | Remaining issue |
|---|---|---|
|Up to 25 rays|[Full local proof](LOWER.md) from base generation through final contradictions, including 147 SAT subproblems|The reader and proof code must still be trusted or independently reimplemented|
|26 rays|[Eleven bases](BUDGET26.md) and [at least thirteen bases](DENSE.md) have complete separate exclusions. At twelve bases the [isolated bases](ISOLATED.md), [repeated rays](STARS.md) and [two pentagons](PENTAGONS.md) checks exclude further cases|Other twelve-basis cases|
|Published 25–27 lists|[1,622 exact exclusions](GEOMETRY.md) and a second check with the five-cycle inequalities below|Coverage of the generating searches|
|Published 28 list|[Two certificates per row](ORDER28.md) for 153,991 rows. An independent count recovers all ten rows of the preliminary filter|Internal completion steps and the full obstruction library|
|Other published runs|[Checkpoint and certificate checks](REPLAY.md) for the complex archive, plus 7,061 supplementary rows from the real searches|Some initial screening and the internal search decisions|
|Historical library|[Exact real coordinates](CORRECTIONS.md) for two purported obstructions. Five other valid obstructions still cover all 12,339 archived candidates|Any use of the two bad records as early pruning rules needs its own audit|

These rows overlap. In particular it would be wrong to add their sizes and treat the result as a count of different graphs.

### The historical counterexamples

Rows 622 and 713 of the pinned 933-row file are realisable in $\mathbb Q(\sqrt6)$. Both are colourable. [The check](CHECKS.md#check-history-latest) reconstructs their graphs exactly, tests the archived conditions and verifies the five valid covering maps. Row 713 also occurs inside two published candidates at order 27. The geometric contradictions for those candidates are independent of the disputed record.

The separate [reconstructed catalogue](tools/catalogue.py) contains 4,260 records from seven files. The [geometry reader](tools/lib_check.py) checks the exclusion for each record. The preliminary order-28 count uses only a [specified 60](tools/plan60.py). This does not reconstruct every earlier search library.

## 2. Squared cosines and forced choices

For unit representatives put $c_{ij}=(v_i\cdot v_j)^2$. Each entry lies between zero and one. A basis has three columns whose entries sum to one in every row. A perpendicular pair gives a sum at most one. On a four-ray path $i,a,b,j$ of distinct rays we have the stronger identity

```math
 c_{ij}=(1-c_{ib})(1-c_{aj})>0.
```

Use $a,b$ as two axes to see the equality. A zero factor would identify two rays.

I rechecked [the angle experiments](https://github.com/bwesterb/ks/blob/202fd56b7bfa49387669e0f7de3122014d4f54d4/robot-research/notebook/38-all-angles-at-once.md) with a separate [implementation](tools/allangles.py). For two proposed marks count the smallest number of forced basis steps that leads to a contradiction, up to five. Use the [angle bounds](ANGLES.md) to initialise upper bounds on $c_{ij}$. For two, three, four and five steps the cutoffs used here are $1/9,1/5,3113/10000,49/100$. The last two are rounded upwards. All interval products use integer arithmetic with outward rounding.

| Input group | Rows | Excluded by forward propagation alone | Needed interval splitting |
|---|---:|---:|---:|
|Eleven bases|232|232|0|
|Constructed graphs|19|19|0|
|Order-28 linear survivors|43|39|4|
|Cap test survivors|200|199|1|
|**Total**|**494**|**489**|**5**|

All 494 rows are distinct as labelled graph6 strings. The colouring test rejects each. A [second reader](tools/cosines.cpp) checked all 494 with [explicit subdivisions](cert/round38.json), for 510 leaves in total. Among 50 real controls the forward test rejected none in at most 100 passes. Survival alone proves no realisation. See the [counts](CHECKS.md#check-allangles).

Two diagnostic examples make the limitations concrete.

* The linear solution on 27 rays satisfies the stated basis, edge and two-step constraints. All 74 zero entries at nonedges have a three-edge path between their ends, so the strict inequality above fails.
* In the one-ray example, the smallest sum of three upper bounds against an outside ray is $10/9$ with the cutoffs here. The public experiment quotes a smaller value with its own procedure. Both sums exceed one, so neither version of this single test excludes the graph. The joint calculation does.

### A ray that cannot be marked

The [ten-basis example](https://github.com/bwesterb/ks/blob/202fd56b7bfa49387669e0f7de3122014d4f54d4/robot-research/experiments/forcing-a-zero/ten-on-25.txt) uses 25 rays in the ten bases and a further test ray. The [independent check](tools/tenzero.py) brackets a real root of

```math
 121t^8-30t^6+7t^4-10t^2+1=0
```

by rational numbers with opposite signs of the polynomial. It reduces polynomial dot and cross products and bounds nonzero remainders throughout the interval. No assumption about the precision of a decimal approximation is needed.

There are 26 distinct rays, 52 perpendicular pairs and eleven geometric bases including the one through the test ray. All ten requirements away from it are necessary to prevent its mark. [The results](CHECKS.md#check-tenzero) gives a colouring of the full system and a marking of the test ray after each single requirement is removed. Six of the ten bases meet its perpendicular plane.

Conversely the [eight-context audit](NINE.md) proves that eight bases away from a given ray always permit marking it. The least number of required bases away from a ray that can forbid marking it is therefore **nine or ten**.

## 3. Another certificate for each graph at orders 25–27

The [five-cycle proof files](https://github.com/bwesterb/ks/blob/50dd8b94a062c78266fe6a33fb852d8bea66a52b/robot-research/notebook/39-rings-of-five.md) add one inequality. In a cycle of five distinct rays with successive rays perpendicular, the sum of the five squared cosines on its diagonals is at most two.

To check this, take the first two rays as $e_1,e_2$. The third and fifth have the forms $(a,0,b),(0,c,d)$, with unit lengths. The fourth is their normal. Set $u=a^2,w=c^2$. Then its unnormalised squared length using the cross product is $u+w-uw>0$ by distinctness. Directly adding the five terms gives

```math
             2-\frac{uw(1-u)(1-w)}{u+w-uw}\le2.
```


The [verifier](tools/rings.py) binds every line to the original graph, checks the incidences and forms the indicated integer combinations. Equality rows can take signed weights. Inequalities need nonnegative weights. After substituting zero on edges, every remaining coefficient is nonnegative and the right side is negative.

| Rays | Checked | With a five-cycle term | Without one |
|---:|---:|---:|---:|
|25|31|19|12|
|26|1,067|716|351|
|27|524|413|111|

This proves impossibility on those files by a route independent of the path-product search. It cannot by itself give a universal test. A supplied uncolourable graph on 29 vertices has an assignment satisfying all these weak inequalities. Its 55 five-cycle sums are 54 copies of two and one of one. The assignment fails 23 four-ray tests. The graph itself is excluded by the [shared-ray inequality](FAN.md), since it has eleven bases, 30 extra edges and no pair of shared rays in a basis. A second graph has no proper three-colouring but does admit a Kochen–Specker marking. [Both tests](CHECKS.md#check-rings) are included.

## 4. Newer structural claims and corrections

The following are reports from a later public snapshot. They are **not premises of the local order exclusions**.

* [The twelve-basis claim](https://github.com/bwesterb/ks/blob/5bce2ef46b90c3f070ea9432872775b1942cc033/robot-research/math-model/base-types/056x-twelve-through-thirty.md) concerns all geometric triples present through order 30. It leaves open the possibility of eleven required triples when extra geometric triples are present.
* [The multiplicity summary](https://github.com/bwesterb/ks/blob/5bce2ef46b90c3f070ea9432872775b1942cc033/robot-research/math-model/large-stars/057zl-no-four-at-thirteen.md) would limit each ray to two bases at twelve bases through order 29. The [order-29 count](https://github.com/bwesterb/ks/blob/5bce2ef46b90c3f070ea9432872775b1942cc033/robot-research/math-model/flat-cost/032b-which-slow-cases-survive.md) still retains 44 twelve-basis arrangements under its combined tests.
* [The correction note](https://github.com/bwesterb/ks/blob/5bce2ef46b90c3f070ea9432872775b1942cc033/robot-research/for-math-model/009-three-mistakes-in-the-searches.md) describes three omissions in searches for these structural results. One normal could have additional neighbours, two sides could use different pairs among three, and a partial count could later increase. The authors report corrected reruns with zero unresolved cases. Their revised counts replace the earlier counts for those runs. The correction concerns separate programs from the order-28 candidate audit. I have not independently verified all the corrected runs.

For the pinned input groups and commands see the [reproduction guide](RUN.md).

A [later multiplicity argument](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/base-types/056ay-ten-bases-away-from-every-ray.md) reports that every ray misses at least ten geometric bases through order 30. With twelve bases that would leave only rays used once or twice, even at order 30. The [six-base plane claim](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/azimuth-order/057zh-six-untouched-through-thirty.md) also goes beyond the five-base bound used here.

The [thirteen-plane classification](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/fields/049v-thirteen-planes.md) allows four more planes than the [nine-plane proof](MIRRORS.md). In sorted absolute coordinates $a\le b\le c$, it also permits $a+b=c$. I have not repeated the full computations behind these stronger claims. The quantitative bounds in this project keep their independent proofs.
