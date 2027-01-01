# Four uncovered bases can always be finished, unless propagation fails

**Extension theorem.** Let a set of distinct real rays in three dimensions have some rays marked, with no perpendicular pair marked. Declare a ray unavailable if it is perpendicular to a mark. A basis is an orthogonal triple, and an uncovered basis has no mark yet. If at most four bases are uncovered and each has at least two available members, the marking extends to a Kochen–Specker colouring.

The same result holds for a graph with no four-cycle. This proof only uses triples that are triangles. Unavailable rays may also have been expressly forbidden, provided all earlier marks remain independent and admissible.

This gives a test for partial assignments. Whenever at most four bases remain, keep marking the sole available member of a basis. Either this exposes a contradiction or a full colouring is possible. No further choice is needed to **decide** existence. Four is sharp even with just two initial marks and integer coordinates.

## Geometric facts

Two different rays have at most one common perpendicular ray, so the graph has no four-cycle. It follows that two bases meet in at most one ray. If they meet, their nonshared members have no perpendicularity between the bases. Otherwise a new triangle would share an edge with one of the original ones and its two unshared corners would close a four-cycle. If they are disjoint they have at most one perpendicularity between them. Two would give either a repeated triangle edge or a four-cycle.

An extension is just an independent set meeting each of the remaining lists of available members. All other rays can be left unmarked. We can add unrelated artificial triples with no edges to the rest when fewer than four lists are present.

## When a ray is available in two bases

Let $x$ be available in bases $A$ and $B$. Try marking it. At most two bases are left. Each loses at most one member since an outside ray cannot be perpendicular to two members of a basis. If there is just one basis left we succeed. If two bases $C,D$ remain, they can be met unless their new lists consist of a single perpendicular pair $u,v$.

In that last case $C,D$ are disjoint. Each lost a different available member, say $c,d$, upon choosing $x$. Indeed a common member of $C,D$ either could still be chosen for both or would leave $u,v$ nonperpendicular. Now choose $c,d$ in place of $x$. They are compatible because $u,v$ already account for the only possible contact between $C,D$.

For either of $A,B$ the following holds. If it intersects $C$, the common member is $c$, since $x$ is perpendicular to $c$ and cannot be perpendicular to a second member. Otherwise $x,c$ are the sole contact between the two bases. The same argument works with $D$. So any remaining unhit member of the pair $A,B$ can be met by an available member different from $x$. If both need one, those choices are compatible because the bases meet at $x$.

## When no available ray is shared

Choose two available members per basis. Each pair of lists has at most one conflict between the two choices. View the lists as vertices of a graph and the conflicts as edges labelled at each end by the option they forbid.

If some pair of lists, say 3 and 4, has no conflict, there is a solution. Among the four ways to choose from lists 1 and 2, their own conflict excludes at most one. Failure to extend to list 3 excludes at most one more, since each of the two options there would have to be blocked by a different choice. List 4 costs at most one further exclusion. Some choice survives.

Thus assume every pair of lists has a conflict. Any option involved in none could be selected safely, leaving three lists, which are soluble by the previous paragraph after padding. At each list one option $m_i$ occurs in two conflicts and the other $r_i$ in one. Point from list $i$ to the unique other list in the conflict involving $r_i$.

If there is no mutual pair of arrows, choose every $r_i$. Otherwise suppose $1$ and $2$ point to each other. If $3$ and $4$ do too, the four $m_i$ form a four-cycle. In the remaining case choose $r_3,r_4$ and change just one of $r_1,r_2$ to the corresponding $m_i$. For both changes to fail, 3 and 4 must point to different members of the pair 1,2. Say $3$ points to $1$ and $4$ to $2$. But then

```math
                   m_1,\ r_3,\ m_3,\ m_4,\ m_1
```

is a four-cycle. The second edge here is internal to the third list. This proves the theorem.

## Sharpness with two initial marks

The [17 vectors](cert/fiveleft.json) are unnormalized integers. The initial marks are $P=(1,0,1)$ and $Q=(1,-6,1)$. In each row exactly the rightmost ray is blocked by these marks.

| Basis | First available | Second available | Blocked |
|---|---|---|---|
| A | $(0,0,1)$ | $(1,0,0)$ | $(0,1,0)$ |
| B | $(1,2,0)$ | $(4,-2,5)$ | $(2,-1,-2)$ |
| C | $(5,5,-2)$ | $(1,-1,0)$ | $(1,1,5)$ |
| D | $(0,2,1)$ | $(5,-2,4)$ | $(2,1,-2)$ |
| E | $(2,-5,-5)$ | $(0,-1,1)$ | $(5,1,1)$ |

If the first member of A is chosen, it blocks the first member of B and the second of C. The other two choices in those rows are perpendicular. The second member of A produces the same failure in D and E. Hence extension is impossible although there is no forced step at the start. Marking just $P$ or just $Q$ is possible. The 17 rays themselves are colourable.

## Checks and a consequence

The [small checker](tools/extension.py) recomputes the exact witness, tests every assignment and verifies all $5^6$ conflict patterns on four disjoint binary lists. An independent [graph search](src/shortlists.cpp) treats shared members too. It reconstructs active rays from the maximal cliques of the list-intersection graph, just as for [whole bases](CENSUS.md). A triangle of lists with three different shared members would mean those members form a triangle sharing an edge with a given basis, which is impossible. After choosing list sizes it enumerates the patterns of sharing and tries to destroy all independent transversals by adding contact edges. A new contact cannot close a triangle of available rays outside these lists when the list of uncovered bases is complete. Every such triangle would itself be uncovered. In the full-basis problem the 99 arrangements on up to four lists all fail to give an obstruction.

Take two nonperpendicular initial marks $P,Q$ in an uncolourable set with $T$ bases. Write $k_P,k_Q$ for the numbers of bases through the two rays. If $k_P+k_Q\ge T-4$, then the extension theorem forces a contradiction in at most four steps. The [exact threshold](FOUR.md) therefore applies even when the proof tree is unspecified. In particular, for a unit dot product strictly above $0.55787569565520$ in magnitude, $k_P+k_Q\le T-5$.

~~~sh
python3 -B tools/extension.py
c++ -O3 -std=c++17 src/shortlists.cpp -o scratch/shortlists
scratch/shortlists 4
~~~
