# Endpoint groups and four-pair certificates

The [paper](../paper/packets.pdf) studies how roots near the ends of the interval affect the best split. This folder holds the proof trees, rational inputs, allocations and continuous cost bounds. Use CPython 3.12 and its standard library. Run the following commands from the **software** directory next to this folder.

## Check a global optimum

The following problem has 42 different squared distances. The 41 singleton types may each go in either bin. The repeated background fills the remaining slots, leaving $2^{40}$ unordered assignments after exchanging the two bins. Here three point pairs and three continuous norms suffice.

~~~sh
python3 -BO packet_planes_check.py \
  ../packets/prices/2-65536-33-8-33.types.json \
  ../packets/lines/2-65536-33-8-33.json --exact
~~~

The minimum lies in **[9.5003548843, 9.5003548844]**. Cyclic allocation costs about 90.02. The input is a list of triples `[a,b,m]` under `types` together with the number of bins `k`. Each triple gives `m` copies of the squared distance $(x-a)^2+b$. The height is $\sqrt b$. Use integers or quoted rational numbers. Supply each distinct squared distance once.

For the first row of a proof, multiply the indicated counts of the monic factors $x-a-i\sqrt b$. The remaining occurrences form the second row. Divide one factor by the norm of the full monic product $P$ on $[-1,1]$. The response is then exactly $|P|^2/\|P\|^2$. For the cost, divide the product of the two row norms by $\|P\|$. The checker encloses these maxima on the entire interval.

## Find a split

~~~sh
out=$(mktemp -d)
inp=../packets/prices/2-65536-33-8-33.types.json
python3 -BO packet_planes.py "$inp" "$out/choice.json" --exact
python3 -BO packet_planes_check.py "$inp" "$out/choice.json" --exact
python3 -BO packet_split.py "$inp" "$out/candidates.json"
python3 -BO packet_prices.py "$inp" "$out/candidates.json"
~~~

The first command after setting the paths proposes two equal-degree factors. The search uses a representative for each of three groups, followed by sorting within each group and testing at individual bin peaks. The independent reader uses the original input. It tests changes at the same group counts, along a line through the origin, and on two adjacent rays. Its input need not have only three distinct locations. An existing proof is checked without repeating the optimization.

**Use `--exact` for an optimal assignment.** Without that flag the group totals may be proved optimal while the assignment at those counts is suboptimal. In that case `exact_choice` is false, and the interval covers both the minimum and the assigned cost. The short test can fail altogether. The producer needs even total degree, more than half the roots in the central group $|\Re z|\le1/2$, and a nonzero parity class for the other two groups. It can also stop if the probes do not separate a winner. The mathematical test itself allows arbitrary groups. For other inputs consider the [three-site algorithm](../tradeoffs/triangles/README.md), [general integer optimizer](../tradeoffs/prices/README.md) or [coefficient solver](../software/README.md).

The last two commands run the constructive bound and compare it with cyclic and opposite-load assignments. They accept any supported number of bins under the paper's tighter geometric hypotheses. With $N=\sum 1/(1+b)$ over the central roots $|a|\le1/4$, counted with multiplicity, each end group of size $m$ must satisfy
$$
 1024\max(k,m)\le N,\qquad |z-e|\le\max(k,m)/(128N),
$$
where $e$ is that group's end. The recommended row table minimizes the certified upper score among these three suggestions. It need not be globally optimal. A repeat production checks the original proposal against the saved one. The price reader checks capacities, type inventories, the cyclic baseline and the costs of all supplied assignments. It does not infer how arbitrary candidate rows were chosen.

## Reproduce every comparison

~~~sh
python3 -BO packet_check.py ../packets
python3 -BO packet_trees.py ../packets
python3 -BO packet_batch.py ../packets/prices
PYTHONPATH=../tradeoffs/triangles/software \
  python3 -BO packet_reference.py ../packets/reference
PYTHONPATH=../tradeoffs/triangles/software \
  python3 -BO packet_plane_batch.py ../packets
PYTHONPATH=../tradeoffs/prices/software \
  python3 -BO packet_lattice.py ../packets
python3 -BO packet_window.py ../packets
python3 -BO packet_transfer.py ../packets
python3 -BO -m unittest -v test_packets
python3 -BO figures_packets.py > "$out/figures.tex"
~~~

The separate `PYTHONPATH` settings select the appropriate earlier reader. Use the `out` directory created above. The standalone four-pair reader never imports either of the earlier optimizers. All proof checks work with assertions disabled.

| Evidence | What the independent checks establish |
|---|---|
| [Nodes](nodes.json) and five `tree-*.txt` files | A cover of 1,226 leaves. The full tail argument and the reduction to these bounded inequalities are in Section 4 of the paper. |
| [Allocation comparison](prices/certified.csv) | 19 examples with two, three, four or eight bins. Eleven two-bin optima are proved again by count boxes. |
| [Three-site comparison](reference/certified.csv) | 49 exact choices checked by the triangle reader. This includes 14 repeats, 13 Pell cases, 16 transition cases and six logarithmic cases. The rational centers are certified near the equal-height condition. |
| [Four-pair certificates](lines/certified.csv) | 61 exact choices including 46 triangle comparisons, two other cases from the first study and 13 additional inputs. In the last six every root is distinct and nonreal. |
| [Matched certificates](lattice/certified.csv) | Four cases checked again by the general optimizer and its separate integer-programming reader. File sizes include the rational inputs. |
| [Spectral window](window.json) and [shifted center](shifted.json) | Fixed and shifted polynomials, peak orders, two certified optimal assignments, bias and independent trial calculations. The serial comparison uses an analytic Chebyshev tail estimate. |
| [One-root transfers](transfer.csv) | Side maxima enclose each cost for 18 assignments. The continuous critical-point polynomial gives a second enclosure. The two ratios in the last columns compare the left maximum to the right in base-two logs. |

Counts overlap as indicated. The degree in the first table is the response degree $2n$. In the other tables `n` is the amplitude degree. `cap` bounds the per-bin polynomial degree. `K_lo` and `K_hi`, or the corresponding named columns, are outward decimal enclosures. `squared_log` gives integer numerators for $\log_2(K^2)$ in units of $2^{-p}$, with `bits` equal to $p$. Norm scores have fixed positive per-type scalings including the grid denominator, which cancel in the cost. Counts of subdivisions or derivative tests are diagnostic.

## Regenerate independently of the saved allocation choices

Use a fresh directory. Resume an interrupted suite by running the corresponding command again. Existing proofs are checked. The general integer solver saves the remaining branches in its checkpoint, with a default of 100 steps per call. Repeat its `--build` command if it reports pending branches. The other suites resume at the level of completed cases, with a count-box frontier in the first suite.

~~~sh
out=$(mktemp -d)
cp ../packets/nodes.json "$out/"
python3 -BO packet_trees.py "$out" --write
python3 -BO packet_check.py "$out"
python3 -BO packet_batch.py "$out/prices" --build
PYTHONPATH=../tradeoffs/triangles/software \
  python3 -BO packet_reference.py "$out/reference" --build
PYTHONPATH=../tradeoffs/triangles/software \
  python3 -BO packet_plane_batch.py "$out" --build
PYTHONPATH=../tradeoffs/prices/software \
  python3 -BO packet_lattice.py "$out" --build --steps 300
python3 -BO packet_window.py "$out" --build
python3 -BO packet_transfer.py "$out" --build
~~~

The tree producer takes its proposed interpolation nodes from the project. The independent tree reader takes them from the folder being checked and validates them. The fixed cases are generated by [packet_batch.py](../software/packet_batch.py), [packet_reference.py](../software/packet_reference.py) and [packet_examples.py](../software/packet_examples.py). The last program's `MIXED` list is numbered from one in the `cloud-` filenames.

These are ideal normalization and polynomial-access calculations. For a direct score of magnitude at most $K^2$, the tables enclose $\lceil73780 K^4\rceil$ sufficient independent observations at sampling error 0.01 and failure probability at most 0.05. A lower endpoint bounds that formula. It does not give a minimum sample count. Any approximation bias is separate. No phase synthesis, error-corrected resource costing, wall-clock speedup or device performance is certified.
