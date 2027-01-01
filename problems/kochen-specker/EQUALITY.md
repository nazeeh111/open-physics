# The equality case in the five-label reduction

**Theorem.** Let a real Kochen–Specker system on at most 31 rays have an orthogonality-preserving map to the 133 labels of [the finite reduction](FIVE.md). Then it has exactly 31 rays and is the Conway–Kochen system, up to an orthogonal change of coordinates and relabelling.

The map need only send every perpendicular pair to an edge. It can initially identify nonadjacent vertices and may create new orthogonalities. The theorem includes every system made of signed rational powers of two with coordinate zeros allowed. It also includes systems for which the largest ratio in [the quantitative test](ROBUST.md) is strictly less than $2^{4/73}$ in some frame. The [multiplicative condition](MULTIPLICATIVE.md) provides another sufficient test.

## A finite classification

In the 85 active labels, the [31 directions](UPPER.md) can be placed in six distinct ways by permuting and reversing coordinate axes. The [checker](tools/equality.py) generates these six subsets from the vectors. It verifies by direct comparison that each induces exactly the same 71 edges as the real vectors.

The finite proof now uses a cardinality cap of 31. Add six clauses, each forbidding a selection containing one of the six copies in full. Any other uncolourable selection on at most 31 vertices would contain a minimal uncolourable subset satisfying the six clauses. As in the smaller finite proof, each of [119 independent markings](cert/equality/covers.txt) gives necessary conditions on this subset. The input has 2,551 variables and 6,744 clauses. The [checked derivation](cert/equality/proof.rup.xz) reaches a contradiction in 43,108 reverse unit propagation steps.

If our real system contains rays in no basis, first pass to a minimal uncolourable subset. Its image lies among the 85 active labels and is uncolourable by pullback. It must be one of the six sets. The image has 31 vertices, so the original map was injective and no ray was discarded.

The real graph might still omit some edges of the image. For each of the 71 edges the checker verifies an [explicit colouring](cert/equality/drop-edge.json) of the abstract graph with that edge deleted, recomputing which triangles remain. Any proper subgraph would inherit one of those colourings. Therefore all 71 orthogonalities are necessary.

## Recovering the lines from their graph

Use the numbering of the [six-case proof](UPPER.md). Put 1, 2, 3 on the $z,y,x$ axes respectively. Since the lines are distinct, we can choose representatives for three perpendicular pairs as follows with $a,b,c$ real and nonzero.

| Rays | First representative | Second representative |
|---|---|---|
|4 and 5|$(0,1,-a)$|$(0,a,1)$|
|6 and 9|$(1,-b,0)$|$(b,1,0)$|
|7 and 8|$(1,0,-c)$|$(c,0,1)$|

Ray 13 is perpendicular to 4, 6, 7 and gives $c=ab$. Ray 12 is perpendicular to 5, 6, 8 and gives $a=bc$. Ray 11 is perpendicular to 5, 7, 9 and gives $abc=1$. Hence $a^2=b^2=c^2=1$, and coordinate reflections make all three parameters positive. Rays 10 through 13 are now forced by two known perpendicularities each. Each of 24 through 31 completes a basis with two of the known rays. Finally, each row gives two already determined lines perpendicular to the indicated ray, fixing it uniquely.

| Ray | Perpendicular to | Ray | Perpendicular to |
|---:|:---|---:|:---|
|14|3, 24|19|2, 30|
|15|3, 25|20|1, 30|
|16|3, 26|21|1, 28|
|17|3, 27|22|2, 26|
|18|1, 31|23|1, 24|

This proves the equality claim. The remaining issue for an unrestricted solution is substantial. No argument here requires every small real system to admit a map into this finite graph.

```sh
python3 -B tools/check.py --upper
python3 -B tools/table.py
python3 -B tools/equality.py
```
