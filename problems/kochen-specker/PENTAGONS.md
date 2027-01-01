# Two pentagons and two isolated bases

**Computer-assisted theorem.** Take 26 distinct lines through the origin in real three-dimensional space. Suppose their twelve orthogonal triples have the following form. Draw one vertex for each triple and connect two vertices if their triples share a ray. If the resulting graph consists of **two pentagons and two isolated vertices**, the rays admit a Kochen–Specker marking.

Each pentagon uses ten rays. The five shared rays will be called centres. In cyclic order write them $x_0,\ldots,x_4$. The five bases are

```math
                     \{x_i,x_{i+1},y_i\},\qquad i\bmod 5 .
```

Each $y_i$ is private, meaning that it occurs only once. The two isolated bases contribute six more private rays. Isolation refers to the list of triples only. There can be additional perpendicularities between any two of the four components. We call each pair outside the twelve triples an extra edge.

The case occurs at position 141 in the [twelve-basis enumeration](ISOLATED.md). The theorem can be checked directly without those lists once the [lower bound of 26](LOWER.md) is established.

## Why the search splits into seventeen cases

Assume there is a counterexample. Every ray has at least three perpendicular neighbours by minimum cardinality. The graph has no four-cycle since two distinct rays have a unique common perpendicular. No extra edge is possible within a pentagon. Any two of its rays are at distance at most three, so such an edge would add a thirteenth basis or a four-cycle.

For each ray $v$ let $r_v$ count its bases and $p_v$ count the bases containing a neighbour of $v$. A centre starts with $p_v=4$, a private ray of a pentagon with three, and a ray in an isolated triple with one. Each extra neighbour $w$ contributes exactly $r_w$ further bases. The [private-ray bound](AZIMUTH.md) gives $p_v\le6$ for private rays. The [frame bound](COVER.md#necessary-conditions-on-a-partial-graph) gives

```math
                         (p_v-r_v)+(p_w-r_w)\le8
```

on each extra edge $vw$.

In fact **every centre also has $p_v\le6$**. An extra edge between two centres already reaches equality in the frame bound. Each centre then has exactly this one extra neighbour. Otherwise every extra neighbour of a centre is private. If there were three, each would have $p_w-r_w\le3$. A private ray of a pentagon starts with two in this count and gains two from its neighbour at the centre, so it cannot be one of the three. Each of the two isolated triples supplies at most one neighbour. That leaves no place for a third.

### Seven matchings between centres

Extra edges between centres of the two pentagons form a matching. Adjacent centres of the first cycle cannot be sent to adjacent centres of the second, since this creates a four-cycle. Number both cycles from 0 to 4. Record the second endpoint of the match from each centre of the first cycle, leaving a dash for unmatched centres.

|Case|Representative|Labelled matchings|
|---:|:---|---:|
|10|`0----`|25|
|11|`02---`|100|
|12|`0-2--`|50|
|13|`024--`|100|
|14|`02-3-`|100|
|15|`0241-`|50|
|16|`02413`|10|

The [orbit check](tools/pentagons.py) enumerates every partial injection, filters out adjacent images of adjacent centres and partitions the remaining 435 nonempty matchings by rotating or reflecting either cycle and possibly exchanging the cycles. For these seven cases we fix the indicated matching and forbid further centre-to-centre edges.

### Ten cases when there is no such matching

For a private ray of a pentagon classify its extra neighbours by three letters.

* $P$ means a private ray of the other pentagon.
* $C$ means a centre of the other pentagon.
* $S$ means a ray in one of the isolated triples.

Their weights in the count of $p_v$ are $1,2,1$, respectively. We can spend at most three. The following ordered list gives the cases numbered 0 to 9.

```math
                  S,\ P,\ SS,\ PS,\ PP,\ C,\ PSS,\ PPS,\ CS,\ PC .
```

At most one neighbour can come from each isolated triple. Two private neighbours in the opposite pentagon must be on disjoint sides, since they cannot share a centre. There are at most two such sides. There is at most one centre neighbour, since any two centres are consecutive or have a common neighbour. If it occurs with a private neighbour, it must be the centre opposite that side. Thus each entry describes just one pattern up to symmetry. The orbit check also verifies that every nonempty proper subpattern appears earlier.

Choose a private ray of a pentagon whose entry is **latest** in this list, and relabel it as the first ray of the first pentagon. Fix all its extra edges according to that entry. No private ray of either pentagon may acquire a later entry. This is valid under further edge additions by the subpattern check. Number this first ray 0, the other private rays of its pentagon 1 through 4, then its centres 5 through 9. Add ten to these labels for the second pentagon. Put the isolated triples last. Choosing the first available labels there for contacts with 0 agrees with the [ordering rule](COVER.md#keeping-a-representative-of-every-symmetry-class), since 0 has the earliest possible label.

## The local angular test

The [winner argument](FAN.md) assigns an upper bound to each ray's probability of losing a necessary comparison. The sum must be at least one. Write the prices in millionths, indexed by the number of extra neighbours.

|Ray|0|1|2|3|4|5|
|:---|---:|---:|---:|---:|---:|---:|
|Private|0|15,553|31,105|33,729|36,353|41,000|
|Centre|31,105|53,473|62,210| | | |

Every centre has two shared partners in different triples. These are the corresponding rows of the [local cost calculation](ELEVEN.md#3-what-one-ray-can-contribute). The probability calculation there is local and does not require eleven bases. For the last private entry, the chance that some perpendicular ray outranks the centre of the comparison is at most $1/\sqrt2$, by projection length. The chance of losing to one of the two partners is $2/3$. Thus the difference is below $0.041$.

On a partial graph we bound the further cost in $p_v$ by $6-p_v$, reduced if necessary by the slack in each incident extra-edge inequality. Remove possible edges that individually exceed this allowance at either end. To bound the number of future extra neighbours, maximise the count of available private and shared neighbours of total weight within the allowance. We may ignore their incompatibilities for this upper bound. If the resulting sum of prices is below a million, exclude the branch. If the sum would fall below a million on leaving a given centre with no extra neighbour, it must receive one.

## Independent checking

Both programs apply the [contact reservations](BUDGET26.md#reserving-room-for-future-contacts), the ordering of the isolated triples and their three private members, and the [determinant signs](COVER.md#geometric-leaves). They start separately from the displayed triples and cases. The [producer](src/pentagons.cpp) uses the ordinary search's incremental state. The [reader](tools/pentcheck.cpp) constructs the triples independently, counts occupied bases as sets and maximises the prices by enumeration. It uses the ordinary reader's path identities and binary input routines.

The proof words for a marking, an earlier required neighbour and a sign contradiction have the [ordinary meanings](COVER.md#trace-format-and-acceptance). A type 4 request can also name a centre proved to need a neighbour by the angular test. The additional rejection words `0xfffffffb`, `0xfffffff9` and `0xfffffff8` check reservations, the maximum allowed entry and the angular or six-base limit, respectively. The reader has no success case for an unfinished tree or for a remaining graph.

|Reason for a proof word|Count|
|---|---:|
|Break a current marking|12,095,009|
|Supply or order a neighbour|3,025,694|
|Contradict determinant signs|3,917,009|
|Fail the angular or six-base test|726,312|
|Other capacity or entry rejections|0|
|**Total**|**19,764,024**|

The [manifest](cert/pentagons.json) records each tree's uncompressed digest and breakdown. Five deliberately changed trees must be rejected. After the unrestricted and private-ray prerequisites in the [reproduction guide](RUN.md), run `python3 -B reproduce.py pentagons`.

The arrangement is one of the graphs with exactly two isolated bases. Other arrangements of that kind are outside this proof.
