# Exact costs for two root locations

The Lean proof uses the existing `Tradeoffs.Normalized`, `Tradeoffs.feasible` and `Tradeoffs.W` definitions. Independent interval arguments give the product of the individual sup norms. All polynomial identities hold on the entire real line.

Write $r,s>0$ for the two multiplicities, $n=r+s$, $k$ for the number of slots and $q$ for their common degree cap. The real polynomial has degree $2n$. Assume $n\le kq$. The class allows arbitrary complex locations, including coincidence, and arbitrary complex factors up to the cap.

The tuning parameter is the unique solution $0<z<1$ of

$$
n^n z^{rs}(1+z^r)^r(1+z^s)^s
 = r^r s^s (1-z^n)^n .
$$

For row counts $(u_i,v_i)$ with column sums $r,s$ and $u_i+v_i\le q$, the integer cost is
$D=\sum_i \max(0,su_i-rv_i)$. The sharp worst optimum over both locations equals $z^{-\min D}$. One real pair attains this for all allocations at once. This construction and its discrete objective originate in N. Abdul-Hadi, *Direct factorization costs in parallel quantum signal processing*, section on two root types. The normalized distance argument extends the six-root special cases in `PQSP.Six`.

## Main declarations in `TwoSites.lean`

Names below are in `ExactPair`.

| Declaration | Scope |
|---|---|
| `shape_exists`, `shape_unique`, `test_bracket`, `cost_bracket` | Existence, uniqueness and the two polynomial signs used by rational bisection |
| `table_exact` | The integer dynamic program returns the minimum for every feasible cap |
| `saturated_loss`, `small_loss` | Closed formulas at $n=kq$, and for $r\le k$ with $rq\le n$ |
| `profile_upper`, `any_factor_lower` | Explicit complex factors for each prescribed allocation and an endpoint certificate against every legal factorization of the real witness |
| `cost_spectrum` | All attainable products for that witness are exactly the values $z^{-D}$ |
| `two_site_exact`, `two_site_worst`, `certified_value` | An attained minimum and attained worst input for fixed counts, with a rigorous enclosure |
| `exact_relative` | At saturation the same input forces at least $\sqrt{1-\varepsilon}$ times the exact optimum under pointwise relative error |
| `logarithmic_window`, `corrected_worst_case` | Two-sided finite correction and a strict lower bound on the original $W(k,q)$ |
| `shape_mono`, `all_saturated_pairs` | Strict decrease of the log scale with minority share and the complete saturated maximum over all two-site multiplicities |
| `first_exact` | The unrestricted equality $W(2,1)=3+2\sqrt 2$ |

For $x=r/n\le1/2$ put $L=-\log(z^n)$, $L_0=\log(2/(\omega x))$, $L_*=(2L_0-x)/(2-x)$, where $\omega>0$ solves $\log\omega+\omega=-1$. The finite result is

$$
 L_*<L\le L_*+\tfrac32(xL_0)^2 .
$$

At $n=kq$ every $1\le r<k$ with $2r\le kq$ gives $W(k,q)>\exp(r(k-r)L_*/k)$. The exact two-site optimum over all multiplicities is the maximum of $\exp(r(k-r)L/k)$ over the integers $1\le r\le\lfloor k/2\rfloor$.

The file `CountSelection.lean` proves the finite quadratic estimate with its explicit cubic corrections, together with the count-elimination rule in `grid_enclosure`, `selection` and `select_maximizer`. The limiting selection regimes, strict concavity argument and the compressed search are outside the formal coverage.

For arbitrary slack the formal theorem fixes the two counts. The all-count reduction is formalized at saturation. The lower bound on $W$ gives no matching upper bound for more than two sites. These are factorization costs. They imply no model-independent statement about measurement or quantum copy complexity.

## Replay

The Python checks require only Python 3.10 or newer and the standard library.

~~~sh
python3 -BSO examples.py --check examples.json
~~~

The report compares every ordered allocation for $2\le k\le4$, $1\le q\le4$ against the dynamic program. This covers 66,990 row tuples and 390 positive-count instances. The verifier checks the displayed cost intervals by substituting exact fractions in the original tuning equation. It also rejects four altered examples. At $(k,q)=(10,4)$ the winning minority count is four. Its cost lies in $[45346.4084091548,45346.4084091550]$. The balanced count five gives a smaller interval $[44850.2843903236,44850.2843903238]$.

The Lean development needs Lean 4.19.0 and mathlib v4.19.0. It imports the bridge `Cost` and uses the same [pinned companion](https://github.com/nazeeh111/open-physics/tree/255b6a2be2c5270238b972653396d82a7b981eaf/problems/parallel-qsp/lean) as that bridge. The checker pins the source map of its 45 project dependencies to open-physics revision `85c68fbc2eeebde7daf4cd489acc358084612381`. Use a clone containing both Git objects. Run these commands from its root with `proof` set to the absolute path of this directory, including when using `anc/lean` from the paper source archive.

~~~sh
proof="$PWD/problems/parallel-qsp/tradeoffs/twosites/lean"
project=$(mktemp -d)
snapshot=$(mktemp -d)
base=85c68fbc2eeebde7daf4cd489acc358084612381
pin=255b6a2be2c5270238b972653396d82a7b981eaf
git archive "$base:problems/parallel-qsp/tradeoffs" lean bridge | tar -x -C "$project"
git archive "$pin:problems/parallel-qsp/lean" | tar -x -C "$snapshot"
(cd "$project/lean" && lake exe cache get)
python3 -BSOu "$proof/audit.py" --bridge "$project/bridge" --companion "$snapshot"
~~~

Add `--ambient` when Lean and mathlib are already on `PATH` and `LEAN_PATH`. The default audit rebuilds the 45 required project modules in dependency order in a temporary directory. The optional `--receipts` mode trusts a previous dependency build after checking its source and object digests. Both modes rebuild the proof and independent statement checks with warnings promoted to errors.

There are 213 theorem declarations in `TwoSites.lean`, 16 in `CountSelection.lean` and seven independent checks in `Acceptance.lean`. Including definitions and structures, 296 named declarations are checked. The checker runs `#print axioms` on every named theorem, definition and structure, allowing only `propext`, `Classical.choice` and `Quot.sound`. It also requires a false nearby value of $W(2,1)$ to fail at the expected type. Add `--listing` to print the individual reports. The accepted Lean theorems establish the mathematical recurrence and sign implications. The Python implementation and the example files are checked separately.
