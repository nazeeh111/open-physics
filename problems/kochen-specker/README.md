# How few directions force a Kochen–Specker contradiction?

**The minimum in real three-dimensional space is still open.** The independent proofs here give

```math
                  \boxed{26\le N_{\mathbb R}(3)\le31}.
```

The [December search project](https://kochen-specker.info/) reports a **provisional lower bound of 29**. I verified all 153,991 saved graphs from its order-28 run and reproduced its ten input counts. The remaining gap in that audit is the search for extra perpendicular pairs between those stages. See [which inferences the data support](AUDIT.md).

A ray is a line through the origin. Opposite vectors represent the same ray. Mark some rays subject to two rules.

1. Two perpendicular rays cannot both be marked.
2. Every three mutually perpendicular rays must contain a mark.

Such a triple is a **basis**. The first rule applies even when the third perpendicular ray is missing. A Kochen–Specker set is a finite family for which no marking works. Physically, the marking would assign one distinguished outcome in each orthogonal measurement, consistently whenever a direction reappears.

## Start with the 31 rays

[The one-page proof](UPPER.md) gives all coordinates and six short contradictions. The three coordinate axes give three choices. In each case the next basis has just two candidates. From there the rules alone force a contradiction.

![The six choices in the Conway–Kochen proof](guide/choices.svg)

The [offline guide](guide/index.html) follows each choice through the proof. Open the local HTML file after downloading the project. The [data](cert/upper.json) include a marking after **each** single deletion. That proves every ray matters to this example. The possibility of a smaller, differently arranged example is the hard question.

From this folder, with Python 3.10 or newer, run

~~~sh
python3 -B reproduce.py
~~~

This short offline check includes two different searches of the 31 rays and deliberately damaged inputs. For the longer proofs see [how to regenerate and check the calculations](RUN.md).

## Where 31 is already exact

Each row gives a separate sufficient condition. The frame is allowed to depend on the set. A set with fewer than 31 rays would have to evade **every** condition in **every** frame.

| In one orthonormal coordinate frame | Conclusion |
|---|---|
|Every ray has a zero coordinate or two coordinates of equal magnitude|[Minimum 31 on the nine mirror planes](MIRRORS.md), with arbitrary real slopes|
|At most seven rays outside the 49 directions of the integer box from −2 to 2|[Minimum 31 even with seven arbitrary real exceptions](OUTSIDE7.md)|
|For each perpendicular pair with all coordinates nonzero, the magnitudes of the two like-sign products differ by at most ten percent of the smaller|[Minimum 31, unique up to orthogonal transformations](TENTH.md)|
|Each ray is proportional to an integer triple between −4 and 4|[Exactly six minimum subsets](HEIGHT4.md) among 289 directions|

There is also a result for **arbitrary linearly independent axes**. Fix any three vectors $a,b,c$ that span space. Suppose every ray is proportional to $i a+j b+k c$ with integers from −4 to 4. [The tilted-grid proof](TILTED.md) shows that the only uncolourable sets of size at most 31 are congruent to Conway–Kochen's example. It includes [unequal lengths](RECTANGULAR.md) and arbitrary angles between the axes. The key is that [five perpendicular pairs fix the metric](METRIC.md). The proof gives no universal height bound for real configurations.

In the table, the first condition admits all permutations and sign choices of $(0,1,t)$ and $(1,1,s)$, for any number of unrelated real $s,t$. In the third condition a dot product of the form $2-1-1$ has ratio one. The proof allows ratios up to $11/10$, including the endpoint. A different [multiplicative test](MULTIPLICATIVE.md) uses the arithmetic of these ratios.

## How the unrestricted proof works

Start from a counterexample with the fewest rays. Every ray must be in a basis. A ray in no basis could always be restored unmarked. Every ray needs at least three perpendicular neighbours. A ray with just its two partners could be marked precisely when both partners were unmarked.

1. [Ten required bases always admit a marking](TEN.md). This is a spherical probability argument with [exact area estimates](AREAS.md).
2. Record just the bases. The [census](CENSUS.md) tests completeness of the connected lists by two ways of counting labelled extensions. It then takes unordered collections of connected components.
3. [Add the other edges](COVER.md). For example, if the current graph can be marked, every possible counterexample must add an edge between two marks. Splitting on that choice keeps the list of bases fixed.
4. [Replay the cases](LOWER.md), including separate [SAT proofs](CUBES.md) for 147 difficult starting lists. The remaining real geometry uses [integer identities along paths](GEOMETRY.md).

This covers 12,090,597 starting lists through 25 rays with at least eleven bases.

**Any counterexample on 26 rays must have exactly twelve bases.** The [eleven-basis calculation](BUDGET26.md) and [the exclusion from thirteen bases upwards](DENSE.md) leave a single count to settle. The latter checks 61,782,504 starting lists. The 137,353 lists with thirteen bases alone require more than 4.6 billion proof steps.

With twelve bases, a counterexample would have [at most two isolated bases](ISOLATED.md), meaning bases that share no rays with any other basis. It could have [at most one ray in three bases](STARS.md) and none in four. The [two-pentagon arrangement](PENTAGONS.md) with two isolated bases is also excluded.

## A tempting 28-ray construction and its obstruction

Take four distinguished rays. Put three bases through each and try to partition their 24 partners into eight more bases. Subtraction would give three times the number of distinguished marks equal to four. Why does that fail as a construction? The corresponding sum of orthogonal projectors forces the four rays to be cube diagonals, and the remaining angles become impossible.

The [general theorem](MOD3.md) shows that **no list of twenty or fewer real bases** gives a contradiction by reducing the basis equations modulo three. It applies at any number of rays. The argument uses the [private-ray bound](CORE.md) and a short calculation about three perpendiculars.

## What tetrahedral symmetry costs

If the ray set is invariant under all twelve rotations of a regular tetrahedron, [the minimum is 33](TETRAHEDRAL.md). The only equality case up to rotations and reflections is Peres's example. This gives another test for any smaller candidate. For any regular tetrahedron centred at the origin, the union of the rotational images of an uncolourable set of at most 32 rays must contain at least 34 rays, since every proper subset of the 33-ray example is colourable.

## Other constraints on a smaller example

* **Coordinates.** [Ten scalar choices](STARTS.md) suffice to reconstruct a deletion-critical example through order 30 after fixing a basis containing a shared ray. [At least one nonzero polynomial](FREEDOM.md) constrains the choices. Thus at most nine numbers can be algebraically independent. The [quartic argument](QUARTIC.md) gives a field-degree bound in a minimum set with one exception to a linear relation per ray. The [two-path test](TWO.md) handles two exceptions and includes a local example in degree eight.
* **Algebraic degree.** For a deletion-critical set of $n\le31$ rays, [quadratic equations in at most $n+5$ variables](QUADRATIC.md) suffice in a suitable frame. The same graph admits arbitrarily close placements over number fields of degree at most $3^{n+5}$. This bound on field degree also covers singular solutions.
* **Prescribing a mark.** It takes [exactly 20 rays](NEVER.md) to prevent marking a specified ray. The [20-ray case is rigid](TWENTY.md). In the opposite direction it takes [at least 23 and at most 25](ONE.md) to force a mark. The [nine-basis audit](NINE.md) counts requirements instead of rays.
* **Where bases can be.** At least [five bases avoid any given plane](EQUATOR.md) below 31 rays, with stronger results for [a private ray's plane](AZIMUTH.md) and [planes containing no right angle](EMPTYPLANE.md). The smallest collection of bases with [no ray used only once](CORE.md) has 27 rays.
* **Colouring and angles.** [Shared-ray costs](FAN.md) constrain [the eleven-basis arrangements](ELEVEN.md). [Forced steps](ANGLES.md), [the four-step optimum](FOUR.md), [a single split](SPLIT.md) and [two linked pairs](TIED.md) constrain the actual angles between rays.
* **Auditing exclusions.** Two [historical forbidden graphs](CORRECTIONS.md) have real coordinates. The [checkpoint audit](REPLAY.md) and the [order-28 comparison](ORDER28.md) distinguish checked rejections from full coverage.

## What would settle the question?

A smaller example needs distinct nonzero directions, exact proofs of all required perpendicularities, and a contradiction for every marking. To establish its optimality one must exclude every smaller order. A proof that 31 is optimal must close the same gap through order 30. The calculations here provide complete results for the ranges stated above. They make no assumption that a counterexample has integer coordinates, symmetry or a prescribed list of angles unless a restricted theorem explicitly says so.
