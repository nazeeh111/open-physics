# Balanced worst-case cost in Lean

[Balanced.lean](Balanced.lean), [Cost.lean](Cost.lean) and [ExchangeLimit.lean](ExchangeLimit.lean) join the [local proofs](../lean/README.md) to the [direct factorization library at 255b6a2](https://github.com/nazeeh111/open-physics/tree/255b6a2be2c5270238b972653396d82a7b981eaf/problems/parallel-qsp/lean). The [manifest](companion.sha256) pins the external sources by content. They are a separate development.

For $k\ge2$, $q\ge1$ and $b=\lfloor k/2\rfloor$, `Tradeoffs.worst_case`, `Tradeoffs.worst_upper` and `Tradeoffs.worst_peak` give two explicit bounds. The first is

$$
(2q)^{2k/9}\le (2q)^{b(k-b)/k}\le W(k,q)\le(12288q^2)^{k-1}.
$$

For $e_k=k-1+2\lfloor(k+1)^2/8\rfloor/k$, the second is

$$
 W(k,q)\le (16\mathrm e)^k\,[192(1+\log(1+q))]^{k-1}\,q^{e_k}.
$$

`combined_upper` constructs feasibility at the minimum of the two upper bounds. The proof allows arbitrary complex factors and repeated roots.

`Normalized` specifies exact degree $2kq$, nonnegativity on the real line, a uniform upper bound and attainment of one on the closed interval. `feasible` is the set of real upper bounds from all exact factorizations with the required degrees. It tests the product at independently chosen interval arguments. Each factor is continuous and the interval is compact, so this gives the same infimum as taking the product of the maxima. `W` takes the real supremum over the resulting infima.

- `balanced_supported` constructs the lower example with all linear factors in the interval. `balanced_lower` drops the support statement. The parameter uses a binomial coefficient as in the companion formalization. It differs from the simpler power choice in the paper.
- `balanced_upper` specializes the imported moment construction. `uniform_obstruction` and `uniform_construction` put the bounds in integer-power form. The standalone conclusion of `worst_case` uses the weaker explicit upper bound $(2q)^{734836k}$.
- `balanced_relative` gives a single normalized witness forcing cost at least $\sqrt{1-\epsilon}(2q)^{b(k-b)/k}$ for every $0\le\epsilon<1$ at saturation. It uses `relative_transfer` from the local library.

The [assignment](Assignment.lean) maximizes a product of within-bin squared Vandermonde determinants on distinct objects. Each two-bin exchange satisfies the companion cross inequality. The [matrix argument](Matrix.lean) multiplies the pair inequalities and pays for the reciprocal sums using a common enlargement of all distances.

The [finite enlargement proof](Inflation.lean) uses the rank $r_i$ of each of $n$ distances $d_i$, counting ties by the final index. The product with each $d_i$ increased to $\max(d_i,r_i^2/(24n^2))$ stays below the original uniform norm. A factorial inequality then gives a bound of $16^m$ times that norm when instead adding $m^2/(96n^2)$ to every distance. [ManyBins](ManyBins.lean) uses $n=kq$, $m=k-1$. [ExchangeLimit](ExchangeLimit.lean) removes separation hypotheses by closedness and recovers the actual polynomials. Its `exchange_upper` gives feasibility for every admissible input, and `worst_upper` passes to the supremum. The constants here come from a finite product argument. The sharper constant in the first analytic bound uses a potential integral outside the formalization.

For the second bound, [Cancellation](Cancellation.lean) proves the signed interpolation identities before taking absolute values. [LocalPayment](LocalPayment.lean) charges each reciprocal sum to the distance between the evaluation points. [Interior](Interior.lean) and [Harmonic](Harmonic.lean) give the linear radius and logarithmic loss used in [Angular](Angular.lean). [Position](Position.lean) sums the dependence on the distances to the two endpoints, retaining the integer floor. [Charge](Charge.lean) and [PeakRate](PeakRate.lean) combine these inequalities before the limit argument. The logarithmic loss is present here. The sharp cyclic power for real roots and the two subquadratic bounds for real and unrestricted roots are analytic proofs. The uniform growing-width bound uses a separate analytic argument with its feedback step checked in [Transfers](../lean/Tradeoffs/Transfers.lean).

Use the companion at the specified revision. Its current development has additional modules, and the immutable snapshot makes the dependency unambiguous. From the tradeoffs project inside an open-physics clone with that commit available, run

~~~sh
cd lean
lake exe cache get
cd ..
snapshot=$(mktemp -d)
pin=255b6a2be2c5270238b972653396d82a7b981eaf
git archive "$pin:problems/parallel-qsp/lean" | tar -x -C "$snapshot"
python3 -BSOu bridge/audit.py --companion "$snapshot"
~~~

In the extracted archive use `anc` as the working directory. Run the same Lake preparation, then point `--companion` at `problems/parallel-qsp/lean` from a checkout of the pinned revision. Use `--ambient` with a prepared Lean 4.19.0 installation and matching mathlib on `LEAN_PATH`. This substitutes the provided dependency environment for the Lake lookup. The script rebuilds 38 external modules, seventeen local modules and fifteen bridge modules in a fresh directory. Eleven axiom reports for the bridge allow only `propext`, `Classical.choice` and `Quot.sound`. See the local audit for the separate reports on the seventeen local modules.

These declarations establish the balanced log order. They do not identify the unrestricted leading power or formalize all of the subsequent analytic tradeoffs.
