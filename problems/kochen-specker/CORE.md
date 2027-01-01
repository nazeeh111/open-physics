# How many rays can keep every basis tied to the others?

Call a ray **private** if it occurs in exactly one of the listed bases. Here we study any nonempty list of distinct triples of mutually perpendicular real rays in dimension three. Count only rays used in the triples. Extra perpendicularities are permitted. This question concerns the geometry before one imposes the Kochen–Specker colouring test.

**Theorem.** The smallest nonempty such family without a private ray has 27 rays. On at most 26 rays, every nonempty subfamily has a private ray. The proof uses a complete finite enumeration with an [independent count](CENSUS.md) and [independently checked geometric certificates](CHECKS.md#check-cores_both).

## Why it matters for colouring

If each nonempty subfamily has a private ray, one can repeatedly choose such a ray and remove its unique remaining basis. Record one chosen ray per removal. No later basis contains that ray. Hence the incidence vectors of the bases are linearly independent over every field. Indeed, in a dependence, the earliest row with a nonzero coefficient has its own pivot.

There is also a geometric consequence. If a Kochen–Specker set is minimal under deletion and has at most 26 rays, its *whole* list of bases must have a private ray. Such a ray has at least one additional perpendicular neighbour. Otherwise one could delete it, colour the rest and assign it the complementary value to its two basis partners. These private rays can still interact through pairs. Peeling the bases alone does not construct a colouring.

## A 27-ray example

Take three points on a circle of horizontal radius one, with angles $0^\circ,100^\circ,220^\circ$, lifted to three positive heights. Write $s=\sin 10^\circ$, $w=\cos 40^\circ$ and take

```math
 z_0^2=2sw,\qquad z_1^2=s/(2w),\qquad z_2^2=w/(2s).
```

Rotate the three points about the vertical axis in steps of $40^\circ$. Use all nine positions of each point as rays from the origin. Thus point $i$ in position $k$ is

```math
 \big(\cos(\theta_i+40^\circ k),\sin(\theta_i+40^\circ k),z_i\big),
 \quad 0\le k<9 .
```

The heights are distinct because $0<s<1/5$ and $1/2<w<1$. Positive heights and the fixed radius give 27 distinct lines. The height products are $s,w,1/2$ for the pairs $01,02,12$, respectively. They cancel exactly the three horizontal dot products in the initial triple.

The nine rotations of this triple are bases. Reflection in the plane through angle zero preserves each circle of nine points, since twice each initial angle is a multiple of $40^\circ$. Reflect the nine bases to get nine more. They differ from the original ones because the angular difference of the first two points has changed sign. Each ray occurs once in each family.

The [exact Gram calculation](tools/core27.py) uses $x=2\cos20^\circ$ with $x^3-3x-1=0$. The cubic is irreducible over the rationals by the rational root test. The recurrence $c_{k+1}=xc_k-c_{k-1}$, starting with $2,x$, gives $2\cos(20^\circ k)$. Thus all the inner products, including those on the same circle, are calculated exactly in a cubic field. The check finds 54 perpendicular pairs and exactly these 18 bases. **Marking the first circle gives a valid colouring.** The construction establishes the upper bound for the private-ray question only.

## Excluding smaller configurations

Take a connected component of a hypothetical smaller family with no private ray. It also has no private ray. Every vertex in its graph of within-basis pairs has degree at least four, and $3T\ge2n$, where $T$ counts bases and $n$ counts rays. Use the [independently counted lists](CENSUS.md). The [extraction check](tools/corelink.cpp) reads their binary records with the same SHA-256 inventory as the mass checker. It scans all buckets with $3T\ge2n$, constructs the adjacency masks, and compares the resulting subsequence in order with two files in graph6 format.

| Number of rays | Selected arrangements | Contradiction by products | By signs | By coordinates |
|---|---:|---:|---:|---:|
| Through 25 | 8,370 | 8,319 | 50 | 1 |
| 26 | 52,588 | 52,586 | 2 | 0 |
| Total | 60,958 | 60,905 | 52 | 1 |

The [second program](tools/cores.py) knows only the graph rows and the proofs. It checks that every row has minimum degree four or more and every edge belongs to exactly one triangle. It checks the [geometric certificates](GEOMETRY.md) for all rows, allowing more edges in a realization. As a third check, basic path signs alone exclude 8,333 of the first 8,370 and 52,549 of the 52,588 at order 26 in the extraction program. The columns in the table record the proofs actually stored. Many graphs admit several proofs.

## A coordinate contradiction by hand

Here is the case that needed coordinates, row 1,822 of [the first file](RUN.md). Denote a ray by its index, starting at zero. The bases are

~~~text
0 1 2       0 3 4        1 5 6        3 7 8         5 7 9
2 10 11     10 12 13     8 12 14      6 13 15       0 16 17
9 16 18     18 19 20     14 19 21     17 21 22      11 22 23
15 20 24    4 23 24
~~~

Rotate and choose representatives so that $v_0,v_2,v_1$ are the three coordinate vectors in that order. Write $i\times j$ for the cross product of representatives already chosen. Representatives may be rescaled individually. Use

```math
\begin{aligned}
 v_{11}&=(1,0,a), &v_{10}&=2\times11=(a,0,-1),\\
 v_{22}&=(-a,b,1), &v_{13}&=(1,c,a).
\end{aligned}
```

These are general. The first missing chart point of $v_{11}$ would be ray 1. The other two missing chart points would both be ray 2. Also $abc\ne0$, since a zero parameter would give $11=0$, $22=10$ or $13=11$ as rays.

Now take cross products in the following order. Each output has to be the common perpendicular of its inputs, whether or not the three are a listed basis.

~~~text
17 = 0 × 22     16 = 0 × 17     23 = 22 × 11      4 = 0 × 23
 3 = 0 × 4      24 = 4 × 23      6 = 1 × 13       5 = 1 × 6
12 = 13 × 10     9 = 5 × 16     15 = 6 × 13       7 = 5 × 3
 8 = 3 × 12
~~~

With $D=1+a^2$, this gives $v_7=(-bc,b,D)$, $v_9=(c,-1,b)$ and

```math
\begin{aligned}
 0=v_7\cdot v_9 &= b(a^2-c^2),\\
 0=v_7\cdot v_8 &=-c(D^2+abcD-a^2b^2),\\
 0=v_{15}\cdot v_{24} &=-a(D^2-abcD-b^2c^2).
\end{aligned}
```

The first equation gives $a^2=c^2$. Subtract the parenthesized terms in the next two equations to obtain $2abcD=0$, impossible for real nonzero $a,b,c$. This proof uses only required perpendicularities and distinctness.

## Replay

After generating the [binary lists and checking their mass](CENSUS.md), run these commands from the project folder. On Linux link the C++ checker with `-lcrypto`. On macOS it uses CommonCrypto.

~~~sh
c++ -O3 -std=c++17 tools/corelink.cpp -o scratch/corelink
scratch/corelink 3 25 scratch/basis26 cert/basis26.sha256 cert/core/through25.g6 >scratch/need25.g6
scratch/corelink 26 26 scratch/basis26 cert/basis26.sha256 cert/core/n26.g6 >scratch/need26.g6
python3 -B tools/cores.py through25 n26
python3 -B tools/core27.py
~~~

The two intermediate files list only the rows that basic path signs cannot exclude. Every row, including those rows, goes through the Python checker.
