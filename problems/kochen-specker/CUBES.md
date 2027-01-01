# How SAT closes a difficult starting arrangement

The [completion proof](COVER.md) branches over possible edges. In a limited trace, the word `H` in the readout means that an entire starting arrangement is deferred. This trace alone returns a failure status. The [combined verifier](tools/cubes.py) checks the remainder, reconstructs the triples of each deferred root and requires a second exclusion for each of them.

The [SAT search](src/sparse.cpp) uses CaDiCaL. It keeps proof steps from which the final contradiction follows. The [checker](tools/sparse.py) has no solver dependency. It reconstructs the clauses from the actual triples, verifies the listed symmetries and checks reverse unit propagation. Any additional graphs it prints require separate geometric proofs.

## The choices

Assume a smallest counterexample with $n\le30$ rays and exactly the listed $T$ bases. Work with all perpendicular pairs. Write $k_i$ for the number of bases through ray $i$, and $B_i$ for its basis partners. Write $p_i$ for the number of bases containing at least one neighbour of $i$, and $p_i^0$ for the initial count using only the within-basis edges.

The Boolean variable $x_{ij}$ denotes an extra edge. There is no choice at distance less than four in the initial graph. A distance of two would form a new basis, and a distance of three would create a four-cycle. A prospective edge also requires

```math
 p_i^0+p_j^0\le T-4,\qquad
 p_i^0+k_j\le T-5,\qquad p_j^0+k_i\le T-5 .
```

The first inequality comes from the [frame argument](COVER.md). The other two use the [five-basis plane theorem](EQUATOR.md), which has no dependence on the census or a lower bound on cardinality.

Assign variable 1 to true. Nonconstant edge variables follow in order of their smaller endpoint and then their larger endpoint. Impose all prohibitions on new triangles and on four-cycles. In the resulting graph

```math
 p_i=p_i^0+\sum_j k_j x_{ij}.
```

Each added neighbour contributes all its bases. If one already touched the previous neighbourhood, two neighbours of $i$ would belong to a common basis. That gives a new triangle with $i$.

## Necessary clauses

**Required neighbours.** A ray in one basis needs an extra neighbour by [the degree argument](COVER.md). This also handles the case of two shared partners. The argument that follows concerns rays in several bases. The same holds for a ray in several bases with at most one shared partner. This is [Theorem M in the December search](https://github.com/bwesterb/ks/blob/17c461f790d28530be974c2177b9ee08725ea8e8/robot-research/notebook/23-sharper-rules.md#2-what-is-proved-in-lean). If there is a shared partner, choose a private partner in that same basis. Otherwise choose any private partner. Delete the chosen partner and colour. If the shared partner is marked, restore the deleted partner unmarked. Otherwise mark $i$ and unmark all its partners. This would work if $i$ had no extra neighbour, since all the partners whose marks are removed are private. In either case there would be no counterexample.

**Plane and frame counts.** Impose $p_i\le T-5$ for every vertex and $p_i+p_j\le T-4+k_i+k_j$ when $x_{ij}=1$. A sequential counter reads incident edge variables in order of their other endpoint, with weights $k_j$. Level $h$ means the prefix sum reaches $h$. A reached level carries forward, and taking an edge of weight $w$ also carries level $h-w$ to level $h$. Nonpositive levels are reached initially. Only forward implications are needed. A genuine graph can assign every level its true value.

**Rule V.** For non-neighbours $i,w$ in the starting graph with $k_w\ge2$, skip the test if a basis through $w$ already touches $B_i$. Once $p_i>T-4-k_w$, require an edge from $i$ to $w$ or one of its basis partners, or from $w$ to a basis partner of $i$. Otherwise all $k_w$ bases are outside the list counted by $p_i$, and the [normal-to-two-rays argument](COVER.md) applies. The counter level is the least additional weight triggering this condition.

**Symmetries.** The proof supplies vertex permutations. The checker verifies that each preserves the triples. Among all relabellings preserving them take the lexicographically largest list of extra-edge bits. Such a graph dominates its images by all supplied permutations. For each comparison a prefix bit may be set once an earlier bit of the graph beats the permuted bit. Until then, the current bit may not be smaller. The proof need not list every automorphism.

**Colourings.** Recursively choose a ray in the earliest missed basis and avoid marked neighbours. This enumerates every possible marking of the initial graph meeting every basis. For each one, some pair within the marks must become an extra edge. Require the disjunction of the corresponding variables. An empty disjunction is already a contradiction.

**Geometric clauses.** A model of the preceding formula is tested geometrically. The search can remove dispensable edges and then require that at least one retained extra edge be absent. For every such clause, the checker reconstructs the graph of basis edges and retained extra edges and applies determinant signs. When these do not already contradict, it prints the graph for an additional exclusion. An exclusion must remain valid when further perpendicularities are present.

## Proof format

The gzip stream consists of signed integers. The absolute value shifted left by one bit and the low sign bit form an unsigned integer. It is stored seven bits at a time, least significant group first. A high bit indicates another group. The first two values give $n,T$, followed by $T$ masks of three rays. They must match the deferred root after the prescribed relabelling. Next come the permutation count and rows of $n$ images, the number of geometric clauses and their length-prefixed lists of edge identifiers, the variable and initial clause counts, and the number of proof steps. Each proof step has two length-prefixed lists, the literals and the reasons.

Assume the negation of each literal of a proposed clause. A negative reason refers to an input clause by its one-based index. A positive reason refers to a strictly earlier derived clause. The reasons must force single literals until they yield a conflict. The negation is therefore impossible. The last derived clause must be empty and the file must end there. Clause deletions and steps unused in this final derivation may be omitted.

The checker matches every record to its input trace, including file digests, root count and part assignments. A verifier invocation for one part does not certify any other part. The receipt summary explicitly checks for remaining obligations.

The ordinary checker assigns zero-based positions to parts. The SAT checker partitions by the remainder of the **one-based** record number. Both systems cover the full range when all parts are present. The 25-ray SAT check uses a single part. Negative permutation or block counts in the SAT reader are interpreted as zero by Python's range function. Once a listed conflict has been checked, subsequent reasons on that step are unused. For the accepted files the [syntax check](tools/syntax.cpp) separately enforces nonnegative lengths and in-range references.

The [combined reader](tools/lower.py) has two modes. Fresh replay recomputes all proofs and the mass test. The optional `--receipts` mode trusts the previous execution records and their file digests, reruns the short deferred trace, and verifies the algebraic leaves directly. A digest authenticates identity relative to the trusted record. It cannot certify the computation on its own.
