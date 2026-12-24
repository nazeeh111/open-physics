# Formal statements for direct parallel factorization

The formalization uses Lean 4.19.0 and [mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The toolchain, package definition and dependency revisions are checked in. From this directory, in a Lean installation with Lake, run

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Acceptance.lean
~~~

The first line is an optional download of precompiled mathlib files. The other two build the library and report the theorem types and axioms. The public interface is [PQSP.lean](PQSP.lean). The dependency check is [Acceptance.lean](Acceptance.lean). All seven reported declarations use only `propext`, `Classical.choice` and `Quot.sound` in the kernel axiom report.

## Reading the statements

The real polynomial has natural degree $2D$. It is nonnegative at **all** real arguments and bounded by one on the interval. The upper theorems include inputs with norm less than one, and produce complex polynomials with the exact real-axis identity. A product bound holds at independently chosen points of the interval, one per thread. Taking a maximizing point on each thread gives the product of sup norms. For the lower bounds, the proof constructs a normalized real input and chooses endpoints after seeing the proposed factorization.

| Declaration in `PQSP` | Scope |
| --- | --- |
| `quadratic_upper` | All positive $D$. Both degrees at most $M=\lceil D/2\rceil$, product at most $400 M^2$. |
| `two_thread_lower` | Every $D=r+1$ with positive $r$. All legal complex factorizations cost at least $\sqrt D$ on the constructed input. |
| `uniform_upper` | Positive $D,k$. Set $M=\lceil D/k\rceil$ and $u=\min(k,D)$. Product at most $[e^2(40M)^{122472}]^{u-1}$. |
| `uniform_lower` | $D,k\ge2$. The constructed input forces the 32nd power of the product to be at least $(1+D/u)^u$. |
| `two_thread_upper` | Separate two-thread proof using the moment construction, also covering constants. |
| `serial_notch_lower` | For every finite exact single-copy expansion of the notch family, even allowing degree twice the charged depth, weighted amplitude exceeds $347/200$. |
| `sum_free_mass` | The probability bound for a sum-free set of positive differences used in the unlimited-degree signed comparison. |

For $D \ge k$ the two uniform statements give the same order in the logarithm. For $D<k$ use $D/2\le k\log(1+D/k)\le D$ and $M=1$. The numerical exponent in the formal uniform upper bound is deliberately loose.

## Proof map

- [Peel](PQSP/Peel.lean) and [Bridge](PQSP/Bridge.lean) reduce whole-line nonnegativity to quadratics by the fundamental theorem of algebra. The helper hypothesis `HasRoots` is discharged by `Complex.exists_root` at the public entry point.
- [Volume](PQSP/Volume.lean), [Fractions](PQSP/Fractions.lean) and [Cross](PQSP/Cross.lean) bound the interaction between two bins in an exact maximum of the product of within-bin distances. [Inflate](PQSP/Inflate.lean), [Enlarge](PQSP/Enlarge.lean), [Ranks](PQSP/Ranks.lean) and [Omit](PQSP/Omit.lean) control products omitting one root. [PeakBound](PQSP/PeakBound.lean), [Closure](PQSP/Closure.lean), [Pad](PQSP/Pad.lean) and [Quadratic](PQSP/Quadratic.lean) combine the estimates, remove separation hypotheses and treat odd degree.
- [Pivot](PQSP/Pivot.lean), [Tree](PQSP/Tree.lean), [Discrepancy](PQSP/Discrepancy.lean) and [Partition](PQSP/Partition.lean) round a prescribed split on a tree after lifting to the disk. [Balanced](PQSP/Balanced.lean) and [General](PQSP/General.lean) iterate the construction.
- [Family](PQSP/Family.lean), [Multiplicity](PQSP/Multiplicity.lean), [Obstruction](PQSP/Obstruction.lean) and [UniformLower](PQSP/UniformLower.lean) build the obstruction for all legal factorizations. In particular, they do not assume the competitor uses our proposed root grouping.
- [Moments](PQSP/Moments.lean), [Serial](PQSP/Serial.lean) and [Notch](PQSP/Notch.lean) check the rational odd-moment functional and the lower bound on any finite expansion with a free constant. The finite mixture may use arbitrary real contractions of degree at most twice the query charge.
- [SumFree](PQSP/SumFree.lean) proves the auxiliary graph inequality.

The formal proofs are independent of the benchmark files. They do not certify the bit complexity of the algorithms, the general $k$ exchange constant, the sharp two-type equivalent, the full signed dictionary analysis, the numerical certificates or the circuit and resource model. See the [paper](../paper/direct.pdf) and the [executable checks](../software/README.md) for those arguments.
