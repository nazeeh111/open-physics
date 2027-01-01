# Tetrahedral symmetry needs exactly 33 rays

**Computer-assisted theorem.** Among real Kochen–Specker sets in three dimensions invariant under all the rotations of a regular tetrahedron, the minimum is **33**. At 33 there is a single solution up to orthogonal transformations, [Peres's 1991 set](https://doi.org/10.1088/0305-4470/24/4/003).

This also tests sets **without symmetry**. Complete a proposed set of at most 32 rays under the rotations of any regular tetrahedron centred at the origin. If the original set is uncolourable, its completion needs at least **34** rays. Otherwise the completion would be the 33-ray set, and every proper subset of that set is colourable. Both checks verify every single deletion.

The proof allows arbitrary real coordinates. The restriction concerns the rotations. In the unrestricted problem the [31-ray example](UPPER.md) already beats 33.

## The example, and why it works

Take all signed coordinate permutations of the following four vectors, identifying proportional ones. Write $q=\sqrt2$.

| Representative | Rays |
|---|---:|
| $(1,0,0)$ |3|
| $(1,1,0)$ |6|
| $(1,q,0)$ |12|
| $(1,1,q)$ |12|

There are 72 perpendicular pairs and 16 orthogonal triples. Marking one member of every triple without marking both ends of an edge is impossible.

1. By symmetry mark the third axis. All directions in the first two coordinates are now unmarked.
2. Among $(\pm1,\pm1,q)$ the pairs with both first signs reversed are perpendicular. Each pair completes a basis with a direction in the first two coordinates. Exactly one of each pair must be marked. The two marks therefore differ in the sign of just one coordinate, say the second.
3. Both $(0,q,1)$ and $(0,q,-1)$ are perpendicular to one of these marks. They are unmarked. Their perpendicular partners $(0,1,\pm q)$ must both be marked because the first axis is unmarked.
4. This leaves every ray $(\pm1,q,\pm1)$ unmarked. The two pairs obtained by reversing both outside signs complete to bases with $(1,0,1)$ and $(1,0,-1)$. Both would have to be marked, yet they are perpendicular.

## 1. Only two large orbits can fit

Place the vertices of the tetrahedron at the four sign choices of $(1,1,1)$ with positive product. Its twelve rotations consist of cyclic coordinate permutations and even sign changes. On lines these give **all** sign changes, since simultaneous reversal has no effect.

An orbit consists of all images under those operations. The possibilities are as follows.

| Type | Description | Size |
|---|---|---:|
| Axes | Three coordinate axes |3|
| Diagonals | All coordinates have equal nonzero magnitude |4|
| Plane | Cyclic shifts of $(0,1,\pm t)$ for a fixed $t>0$ |6|
| Large | The four sign choices of a positive triple $X$ and its two cyclic shifts, with the entries of $X$ not all equal |12|

A **block** is the four sign choices of one full magnitude triple, up to simultaneous reversal. A large orbit has three blocks. At most two such orbits fit in 33 rays.

Plane rays in different coordinate planes cannot be perpendicular, since just one coordinate contributes. Within a plane their partners belong to the reciprocal slope $1/t$. If no large orbit occurs, no diagonal belongs to a basis. Mark one axis if the axes occur, leave its perpendicular plane unmarked, and mark one member of each perpendicular pair in the other planes. Without axes one may leave everything unmarked.

## 2. One large orbit

Write $X=(a,b,c)$ with $0<a\le b\le c$, after relabelling coordinates. For two full rays, one of the three positive products of magnitudes must equal the sum of the others. It is the unique largest product. To make the dot product zero, flip its sign relative to the other two. Thus an allowed relation between blocks is a perfect matching of the four sign choices.

There are only two kinds of perpendicularities inside the large orbit.

* **Same block.** They require $c^2=a^2+b^2$. Each block then has two disjoint pairs. Their completing normals are plane rays.
* **Different blocks.** They require $bc=ab+ac$, or $1/a=1/b+1/c$. The matchings between the three blocks then form four disjoint bases. Indeed, going cyclically around the blocks flips each coordinate once, returning to the same line.

### Two equal magnitudes

Scale and cyclically reorder the triple to $(1,1,\rho)$, with $\rho\ne1$. A full ray in a basis needs another full ray there. A pair of perpendicular plane rays would have an axis as its common normal. The two tests above, together with the possibility of a perpendicular diagonal, allow only

```math
\rho=\sqrt2,\qquad \rho=1/2,\qquad \rho=2,
```


respectively. Otherwise the entire large orbit can be left unmarked.

For each of these three values only the plane slopes $1,\rho,1/\rho$ can contact a full ray, including diagonals. These slopes are closed under reciprocation. All remaining plane pairs can be coloured at the end according to the axes, without disturbing any other choice. Test the optional axes, diagonals and three relevant plane orbits in every combination that fits. This gives **90 cases**. Exact arithmetic leaves just the example above. One reader uses signed powers of $\sqrt2$ and the other separates integer coefficients of $1$ and $\sqrt2$.

### Three different magnitudes

A diagonal cannot occur in a basis. A basis with two rays of the large orbit would have its third ray determined by the preceding two tests. A diagonal, a full ray and a plane ray would require two equal magnitudes in that full ray. Leave all diagonals unmarked.

The three possible slopes contacting the large orbit are $b/c,c/a,a/b$. None is one, and none has its reciprocal on this list since their product is one. We can therefore leave every plane ray contacting the large orbit unmarked while still meeting the bases through the axes. When just one of the two tests holds, mark one direction per same-block pair, or one per different-block triple, respectively. If neither holds no further mark is needed.

If both hold, the three slopes are distinct. A repetition would make the magnitudes proportional to $1,r,r^2$ with $r>1$. The tests would say $r^4=1+r^2$ and $r^2=1+r$, which are incompatible.

View the four full bases as four vertices. The two pairs of a single block give a perfect matching of these vertices. The three matchings differ, because sign reversal in each of the three coordinates gives a different pairing of the four signs. To identify each block with the four bases we use the between-block matchings. Each flips a fixed sign, so it commutes with every coordinate sign reversal and preserves the three different pairings. Use the cycle made of two of these matchings, orient it cyclically, and in each full basis mark the ray corresponding to its outgoing edge. This hits every pair from the two chosen blocks exactly once. For the third block mark both completing plane rays if present. They are not perpendicular to each other, and the distinct slopes ensure they have no contact with the marks in the other two blocks.

If the axes occur, choose the marked axis outside the normal direction of that last plane. All other plane pairs can be completed as before, leaving the partners of existing marks unmarked. This settles the one-orbit case.

## 3. Two large orbits and a small alphabet

The two large orbits use 24 rays. There is room for at most one plane orbit. If it occurs, the diagonals cannot occur, and we may include all three axes, bringing the count to 33. This is necessary to test even when $t\ne1$, since the marked axis constrains the plane rays. If there is no plane orbit the axes are independent of the full rays and we may add all diagonals. A colouring of an enlarged family always restricts to the original family.

Write $R(a,b,c)=(c,a,b)$. Permuting the coordinate labels preserves the group of rotations, so we may sort the first triple $X$ and choose the cyclic starting point of the second triple $Y$ with its first coordinate smallest. Use positions $0,1,2$ and read their subscripts modulo three.

A code for two full blocks is zero for no contacts. Otherwise it is 1, 2 or 3 for the first, second or third product being the sum of the others. This determines the matching as above. The **first seven digits** have the following meanings.

| Positions in the word | Two blocks being compared |
|---|---|
|1, 2| $X$ with itself, then with $RX$ |
|3, 4| $Y$ with itself, then with $RY$ |
|5, 6, 7| $X$ with $Y,RY,R^2Y$ |

Cyclic rotation gives all other block pairs. In the case with diagonals, the last two digits compare $X,Y$ with the diagonal block. In the case with a plane orbit the last two digits are masks. For a triple $Z$, bit $i$ is set when

```math
Z_{i+1}/Z_{i+2}=t.
```


This specifies which plane rays it meets, since the signs on the two overlapping coordinates must cancel. A mask of 7 would force all magnitudes equal, and at $t=1$ at most one bit can be set. Thus all geometries have been included without assigning any numerical slopes.

Discard graphs in which two distinct rays have more than one common perpendicular. In each remaining graph, choose a basis not yet hit and branch on **all** its members compatible with the marks already made. An empty choice ends the branch. If every basis is hit, check the resulting marking.

## 4. Why finitely many comparisons suffice

The [Python check](tools/tetrahedron.py) generates possible words from comparisons alone. Subtract the least logarithm in each triple. The first triple of logarithms becomes $(0,a,a+b)$ and the second either $(0,c,c+d)$ or $(0,c+d,c)$, with nonnegative gaps. Only in this section do the letters stand for gaps.

The weak order, including ties, of the seven numbers

```math
0,\ a,\ b,\ a+b,\ c,\ d,\ c+d
```


determines every comparison needed. Comparing products from different orbits compares two signed differences of logarithms. Inside one orbit it compares individual coordinates or their squares, since the products for successive blocks share a factor in pairs. The same signed differences determine equality of the possible plane slopes. An edge code can be zero even when the maximum is unique, so the check tries both possibilities.

Every realisable weak order has a representative with all four gaps integers between 0 and 16. Scale to make the strict differences at least one, and impose ties as equalities. Minimise the sum of the four nonnegative gaps. A minimum exists on a bounded sublevel set, and the minimizing face has a vertex. Four independent tight rows there have coefficients in $\{-1,0,1\}$ and right sides in $\{0,1\}$. By Cramer's rule, multiplication by the absolute determinant makes the four entries nonnegative integers. Each numerator is bounded by $2^4$ by Hadamard's inequality. This scaling preserves the order and ties.

The [C++ check](tools/tetraread.cpp) instead tries every formal word, checks common perpendiculars and searches for a marking. For words with no marking, keep the inequalities requiring the indicated products to be strictly largest and impose all recorded slope equalities. These are linear conditions on the logarithms, including the logarithm of $t$ when needed. Eliminate one variable at a time by combining every lower bound with every upper bound. The new inequality is strict if either input was strict. A contradiction of the form $0>0$ discards the word.

| Family | Python words after the common-perpendicular test | C++ words after that test | C++ without a marking before order tests |
|---|---:|---:|---:|
| Diagonals |723|15,382|324|
| Unequal plane slope and axes |2,780|41,548|1,026|
| Unit plane slope and axes |863|15,436|270|

The enumeration orders differ. The same **ten** words remain after both tests in the two calculations. All have an unequal plane slope.

## 5. The ten algebraic exclusions

### Both triples satisfy both internal tests

The words `332300122` and `332300344` require the third coordinate of $X$ and the second of $Y$ to be the largest, with the first the smallest in both. In either triple let the three magnitudes in increasing order be $u<v<w$. They are strictly ordered by the two internal tests. The reciprocal equation gives $v/u=1+v/w<2$ and $w/u=1+w/v>2$. The first word equates the third-to-first ratios, one on each side of two. The second equates the first-to-second ratios, one on each side of one half. Both programs identify these two words. The strict ratio comparisons here supply their exclusion.

### A geometric progression and one cross relation

The words `033000345` and `300301054` interchange the two roles. Mask 5 gives two equal ratios, so the block satisfying the same-block test has magnitudes $(r^2,r,1)$ with $0<r<1$ and $r^4+r^2=1$. The other triple has mask 4 and satisfies the reciprocal equation, so its magnitudes are proportional to $(r,1,r/(1-r))$. The required cross relation equates

```math
r^3/(1-r)=1+r^2.
```


But $r>3/4$ by the fourth-degree equation, while $2r^3-r^2+r-1$ is already positive at $3/4$ and has positive derivative everywhere.

### A geometric progression and two cross relations

The remaining six words have the same fourth-degree equation. The known triple is $(r^2,r,1)$ for mask 5 and $(r^2,1,r)$ for mask 3. Each of the two nonzero cross digits gives a linear equation on the other triple. Take the cross product of the coefficient rows, using $r^4=1-r^2$. Up to overall sign, put $A=1+r-r^2$, $B=1-r^3$ and $C=2r^2$. The results are

| Words | Other triple, up to scale |
|---|---|
| `032003103` | $(A,B,C)$ |
| `032020103` | $(C,A,B)$ |
| `033001205`, `300303350` | $(A,C,B)$ |
| `033031005`, `300330350` | $(C,B,A)$ |

Here $0<B<1$ while $A,C>1$. The cross product is nonzero, so it specifies the only possible direction. Its first coordinate is never smallest, a contradiction. The Python calculation checks the minors symbolically. The C++ calculation uses the exact bracket $786/1000<r<787/1000$ to compare them by integers.

No two-orbit case survives. Together with the explicit 33-ray obstruction and the one-orbit analysis, this proves the stated minimum and equality case.

## Replay

The checks use the Python standard library and C++17 with assertions enabled. They do not use the unrestricted lower bound, an external catalogue, or a numerical tolerance.

~~~sh
mkdir -p scratch
python3 -B tools/tetrahedron.py
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all tools/tetraread.cpp -o scratch/tetraread
scratch/tetraread
~~~
