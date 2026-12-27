# Shifted Gram squares for two-copy quantum cloning

For the bound below $0.57488973659604$, finish with the [accepted inputs](../increments/README.md). For the preceding bound below $0.57488973830424$, apply the [rounding and growth calculation](../README.md#rounding-and-growth) to the transcripts from this directory. The [earlier signed estimate](../README.md#signed-estimate-below-the-trial-score) uses the same files. The following comparison retains the original trial score for reproducibility.

The comparison is strict for the supremum over all finite local dimensions.

$$
\frac{\tau}{16}\le \omega_2 < \frac{718612173}{1250000000}=0.5748897384,
\qquad
\tau^3-14\tau^2+47\tau-26=0,\quad 9<\tau<10.
$$

Both players receive the two bits. Their channels may couple the positions and the referee marginal may be arbitrary. The proof uses accepted vectors at a maximizing sequence, the [three-question estimate](../../paper/faces.pdf), and variations of the kind used in the [earlier bound](../../paper/variational.pdf). The [lower example](../../checks/strategies.py) is the three-cycle construction attributed to skippyssk by Liuning Peng.

## Reproduction

Use the full repository tree and run these commands from this directory. Use Python 3.10 or later, Clang++ with C++17 and signed 128-bit integers, and a writable temporary directory. The Python programs use the standard library. The larger computations can take hours. Keep the logs outside the checkout if desired.

```sh
set -e
python3 -IBu bound.py --reverse > primary.log
python3 -IBu direct.py > direct.log
python3 -IBu debits.py --reverse > pivots.log
python3 -IBu finite.py > finite.log
python3 -IBu tables.py --logs primary.log finite.log
python3 -IBu ../../checks/signed_trial.py --logs primary.log finite.log
python3 -IBu ../../checks/commutators.py --logs primary.log finite.log
```

[The first program](bound.py) reads the [integer factors](factors.json.gz), regenerates the signed list, compares the supplied [ledger](ledger.txt.gz) byte for byte, tests the [six diagonal corrections](debits.json.gz) in both orders and adds the [translated terms](projection.json.gz). Differentiated rotations give 278,392 pivots. It verifies the total cost and slope by integer and rational comparisons.

[The second expansion](direct.py) uses physical products in their original order and the same integer inputs. Check its successful exit before using the supplied list. [The pivot test](debits.py) checks both orders independently of the ordinary coefficient expansion. [The last calculation](finite.py) uses the verified list and assumes those six positivity comparisons. It multiplies one column at a time, uses the product formula for the signed diagonal, and imposes 1,743,719 finite rotation equations, giving 321,757 pivots. The final class sums from the two methods can differ. Both calculations must give the strict bound above.

[The table check](tables.py) recomputes the comparisons using just the printed coefficients. With the indicated option it also compares those numbers with the two transcripts. It cannot certify a transcript's provenance. The row count before rotation elimination is 640,017 and the decompressed ledger with its final newline has SHA-256 digest

```text
8c7f77c45ac833b1625d448d682640ba2d20ded112a45e1aecfaa52a82be6e7e
```

The [manifest](SHA256SUMS) covers all four compressed files. Check with `shasum -a 256 -c SHA256SUMS`. The flags `--from-ledger` and `--assume-pivots` on the first program each skip a separate verification. The flag `--python-squares` selects Python integers for the ordinary square accumulation.

## Smaller checks

```sh
python3 -IBu test_projection.py
python3 -IBu tables.py
python3 -IBu fixture.py
node example.mjs
```

The first program checks matrix operations, orientation and rejection of incorrect comparisons. The last two programs adapt checks from separate Codex reviews. The [fixture](fixture.py) compares the expansions on a smaller synthetic example, exercises shifted squares and tests orientation signs on the lower example. The [Node.js program](example.mjs) tests the cubic strategy in exact arithmetic and samples both kinds of rotation identity. These checks supplement the two full calculations.
