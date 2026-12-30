# Which multiplicities make two-site polynomial factorization hardest?

[Read the paper](twosites.pdf) · [Source and data archive](arxiv/twosites.tar.gz) · [Lean proofs](lean/README.md)

Give each of $k$ slots at most $q$ roots of a polynomial $P$ of degree $n$. A factor is expensive if it peaks far from the other factors. Minimize the product of the factor norms on $[-1,1]$ divided by the norm of $P$. Suppose there are only two distinct roots. **Which multiplicities and locations make even this minimum as large as possible?**

With ten slots and four roots per slot, one might expect the hardest case to put the minority root in half the slots. The exact winner is **four copies of one root and 36 of the other**. Figure 1 compares the two effects. Moving from five minority copies to four reduces the integer rounding loss, but the changed locations increase the cost by more.

| Minority count | Integer loss | Worst optimized amplitude cost, rounded |
|---:|---:|---:|
| 1 | 36 | 172.35 |
| 2 | 64 | 3,366.36 |
| 3 | 84 | 19,915.49 |
| **4** | **96** | **45,346.41** |
| 5 | 100 | 44,850.28 |

The cost here is a ratio of amplitudes. Its square is the normalization multiplier for one direct product of probabilities. This alone gives no necessary number of trials and no bound on the cost of an arbitrary quantum algorithm.

## A short certificate

Use Python 3.10 or newer with only the standard library. Run these commands from this folder, or from `anc/` of the extracted archive. The arguments are amplitude degree, number of slots and maximum degree in a slot.

~~~sh
python3 -BSO software/envelope_read.py 40 10 4 cases/ten.json
python3 -BSO software/envelope.py 40 10 4 new.json --bisection
python3 -BSO software/envelope_read.py 40 10 4 new.json
~~~

The first reader checks the saved three brackets for counts 3, 4 and 5. Once count 4 beats both neighbors, strict concavity eliminates every other count. The generator only creates a new file. Without `--bisection` it tries decimal Newton iteration to suggest brackets. Both routes verify all signs by directed integer arithmetic. The certificate reader does no root search.

The general procedure supplies at most four scalar brackets. It returns one count if the winner is resolved. Otherwise it returns two consecutive counts containing all winners in the reduced range. Returning two means the enclosures overlap and does not certify an exact tie.

- `amplitude_cost_lower` and `amplitude_cost_upper` use binary pairs $[a,e]$ for $a2^e$. The log cost can itself be huge. The reader never expands $2^e$ to that many digits.
- Each certificate stores the requested parameters, the first and last proposed counts and the scalar brackets for these and their immediate outside neighbors when present, in increasing order. Divide each bracket numerator by two raised to `root_denominator_power` to recover the scalar interval.
- The relative width is at most $2^{-p}$ for `--bits` $p$, default 48. Use the same requested precision in both commands.
- The example programs require positive integers $q<n\le kq$ of at most 256 bits, $k\ge2$, $1\le p\le256$ and a certificate at most 32 KiB. The theorem permits arbitrary finite parameters. When $n\le q$ the exact cost is one.

## Large counts

~~~sh
python3 -BSO software/envelope_read.py 72 10 9 cases/spare.json
python3 -BSO software/envelope_read.py 4398046511104 1099511627776 4 cases/binary.json
python3 -BSO software/envelope_read.py 1000000000000000000000000 1000000000000000000 1000000 cases/large.json
~~~

The last input has amplitude degree $10^{24}$. The winning minority count is 484,386,764,246,457,792. Its worst optimized amplitude cost lies between 5845807494197788 and 5845807494197789, both multiplied by $2^{5949637164771434558}$.

## What changed

[Direct factorization costs, Section 4](https://github.com/nazeeh111/open-physics/blob/85c68fbc2eeebde7daf4cd489acc358084612381/problems/parallel-qsp/paper/direct.pdf) gives the real extremal pair at any fixed multiplicities and the leading asymptotic at fixed width. [Optimal polynomial factorization at two sites, Section 3](https://github.com/nazeeh111/open-physics/blob/85c68fbc2eeebde7daf4cd489acc358084612381/problems/parallel-qsp/tradeoffs/near/near.pdf) gives the exact maximum over a reduced list of integer counts for any feasible cap.

The present paper sharpens the scalar scale by an explicit two-sided correction and proves strict concavity on the reduced range. This both locates the optimum and gives the short verification procedure. At saturation $n=kq$ it also identifies when the winner moves away from the most balanced count and how width parity affects the transition.

The search certifies an extremal value and a maximizing count over the two-site family. For a split of one **given** input use the [earlier universal allocation algorithm](https://github.com/nazeeh111/open-physics/tree/85c68fbc2eeebde7daf4cd489acc358084612381/problems/parallel-qsp/tradeoffs/near). The two-site value at saturation is a lower bound on the full $W(k,q)$, where no limit on root locations is imposed.

## Replay

~~~sh
python3 -BSO software/check.py
python3 -BSO lean/examples.py --check lean/examples.json
python3 -BSO software/figures.py
~~~

The first program verifies all four saved certificates and compares the search with rational arithmetic on 435 cap choices, 843 count values and 273 curvature inequalities for $n\le30$. It also exercises the two-candidate reader, the bisection fallback and 16 rejected mutations. The second program verifies a separate fixed-count dynamic program, the numerical table and the original scalar sign tests. The third program compares the data in Figure 1 and checks the printed cost ranges.

See the [Lean replay guide](lean/README.md) for the pinned dependencies, exact theorem scope and axiom checks. The concavity proof and the compressed search algorithm are mathematical and computational results outside the Lean development.

## Build

Run pdfLaTeX on `twosites.tex` three times at the archive root, without shell escape. The figures use bundled TikZ inputs. In the checkout, `python3 -BSO build.py --write` rebuilds the archive and requires byte-identical clean builds with and without the ancillary files. `python3 -BSO build.py --match` verifies the archive and PDF on the same TeX distribution. Python verification of the numerical results does not require TeX.
