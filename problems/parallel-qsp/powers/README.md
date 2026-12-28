# Splitting a Chebyshev power between two threads

For the filter $R=T_m^{2p}$, each of the $m$ roots of $T_m$ occurs $p$ times in the amplitude $T_m^p$. Which copies should each thread get? This folder contains **53 optimal direct splits** and **27 exact signed linear programs**. All orders $m$ are even. Powers $p$ are positive integers.

Start with the [four-root example](t4-3.json), then compare [power 15](t4-15.proof.json) with [power 17](t4-17.proof.json). The full numerical results are in [direct splits](certified.csv) and [signed sums](pricing/certified.csv).

## How to read a split

List the roots from right to left. Each entry of `best` is a difference in multiplicity. For instance, at power 17 the list `[1,-3,3,-1]` puts $(9,7,10,8)$ copies in the first factor and $(8,10,7,9)$ in the second. Each factor has degree 34. For $t_i=\cos((i+1/2)\pi/m)$ use

$$
 F(x)=2^{(m-1)p/2}\prod_{i=0}^{m-1}(x-t_i)^{(p+s_i)/2},
 \qquad
 G(x)=2^{(m-1)p/2}\prod_{i=0}^{m-1}(x-t_i)^{(p-s_i)/2}.
$$

The two norms are maximized independently on $[-1,1]$. The product $K$ of the norms governs the rescaling cost. Each row below uses the same two candidate rules at four roots. The balanced rule gives $(1,-1,-1,1)$.

| Power $p$ | Balanced $K$ | Triangular $K$ | Better split on the interval |
| ---: | ---: | ---: | --- |
| 3 | 5.828427 | 16.259224 | Balanced |
| 15 | 5.828427 | 5.855315 | Balanced |
| 17 | 5.828427 | 5.747825 | Triangular |

Checking only the five extrema of $T_4$ gives 5.037868 for the triangular list in every row. The large missed peak at power three is near $x=0.458$. At fixed differences, moving to the next odd power multiplies each factor by $T_4$. This makes the cost nonincreasing. The [independent rational calculation](../checks/powers/check.py) and the proof in the article settle the switch for all odd powers.

## Try one input

The commands are relative to `problems/parallel-qsp/software`. They use Python 3.11 or newer and its standard library. Use the two filenames in the order shown. The reader checks the input separately from the certificate.

~~~sh
python3 -BO cheb_power_check.py ../powers/t4-17.json ../powers/t4-17.proof.json
python3 -BO ../checks/powers/replay.py
python3 -BO -m unittest -v test_cheb_power test_power_words
~~~

To start and resume a computation, choose a fresh output path. The first command saves an initial checked split. The second proves optimality and atomically replaces the checkpoint. The last invokes the reader alone.

~~~sh
scratch=$(mktemp -d)
python3 -BO cheb_power.py ../powers/t4-15.json "$scratch/split.json" --pause
python3 -BO cheb_power.py ../powers/t4-15.json "$scratch/split.json" --resume
python3 -BO cheb_power_check.py ../powers/t4-15.json "$scratch/split.json"
~~~

An interruption during enumeration preserves the initial split. Resumption restarts the unfinished enumeration. A completed certificate is rechecked. A standalone reader rejects the initial `seed` stage as an optimality claim.

## Replay or regenerate the study

~~~sh
python3 -BO cheb_power_batch.py ../powers
python3 -BO power_words.py ../powers/pricing
python3 -BO power_exact.py
python3 -BO power_exact_check.py
python3 -BO power_exact.py --show 4 7
~~~

Each output line of the last command gives a signed coefficient followed by the tuples of Chebyshev indices assigned to the two threads. The full coefficient checker can take time. For a short run use `python3 -BO power_exact_check.py 7 15`. The constructor works with exact arithmetic and may use a large amount of memory for very high powers. Use the closed formula for the price alone.

To regenerate, run either batch command against a new folder with `--build`. For example,

~~~sh
python3 -BO cheb_power_batch.py "$scratch/direct" --build
python3 -BO power_words.py "$scratch/words" --build
~~~

The linear programs are the more expensive part. Both drivers check any existing results before using them. They leave the completed files available after interruption. The second driver can restart a missing linear program but cannot resume a simplex pivot sequence. Checks on supplied data are much cheaper than full regeneration.

## What the proofs cover

- **Direct factorization.** The producer and reader enumerate in opposite directions. The reader validates disjoint root brackets by the Chebyshev recurrence. Each gap between consecutive active roots uses an upper bound from log concavity and a lower sample. Outer gaps use the endpoints. A missing root in one factor is removed before the gaps are formed. The bounds in `K_lo` and `K_hi` round outward. The product identity is exact for the algebraic roots.
- **Full coverage.** For even $p$ an equal split wins. For odd $p\ge36m^4$ the triangular formula wins by the theorem. Otherwise the inverse Laplacian restriction gives at most $3^{m-2}$ candidate lists up to exchange. The code also removes reflected duplicates. `tested` counts these representatives and `extra` counts additional pairs of comparison points. The implementation limits this branch to $m\le30$ and a default budget of five million nodes. It may stop without a proof when comparisons are too close. Raise `--accuracy` on a fresh computation if necessary.
- **Signed comparisons.** Each LP uses the full word dictionary at cap $mp/2$. Its primal terms are multiplied in ordinary power coordinates. Its dual is checked by integer convolution on every legal word. There are 620,143 words in the order-two, power-23 case. `optimal_mass` is the minimum sum of absolute coefficients. The expected query count belongs to the displayed optimal mixture under probability proportional to absolute coefficient. Other optimal mixtures need not have the same expected cost.
- **Formula and exceptional cases.** For odd $p\ge7$ the exact signed price is independent of even order. The verifier checks every coefficient and packing in the 197 initial expansions and in two instances of the general reduction at powers 401 and 403. It checks the fixed terminal identity at 102 distinct arguments. Its separate power-five calculation covers 2,361 half-unit words. At power three the value $33/13$ is proved here for the five tested orders through ten. Dilation gives that upper bound in all even orders.

## Three signed comparisons

The simple identity splits off $T_m^2=4T_{m/2}^4-4T_{m/2}^2+1$, with signed amplitude nine. The `stopped` columns give an intermediate, explicit construction. The `optimal` columns use the complete signed programs.

For the intermediate construction set $y=T_{2m}$ and $z=T_m^2=(1+y)/2$. Expand $z^p$ using strings of $p$ choices between $1$ and $y$. Stop as soon as a $1$ has appeared and the number of $y$ choices is even. Each prefix of length $n$ with $2j$ copies of $y$ then gives $2^{-n}y^{2j}z^{p-n}$. A prefix first stops on a $1$ following $2j$ initial copies of $y$, or on a $y$ after $2j-1$ initial copies of $y$ followed by one or more copies of $1$. The strings that never stop contribute $2^{-p}\sum_{j=0}^q y^{2j+1}$ for $p=2q+1$. For $1\le j<q$, pair each odd term with the second stopping case at $n=p$ to get a multiple of $y^{2j}z$. Set aside both terms with $j=q$. The remaining conversion is $2^{-p}(y+2y^{p-1}+y^p)$. Use $y=2z-1$, expand the powers by the cosine product formula and use $T_{2rm}=8T_{rm/2}^4-8T_{rm/2}^2+1$. This fits the cap and gives amplitude at most $1+50/2^p$. At $p=1$ use the simple identity. The verifier checks every materialized expansion from its coefficients.

## Ideal resources

All methods estimate $\operatorname{tr}(\rho^2 R(\rho))$ with a joint swap test. An unsuccessful filtering step counts as a trial and returns zero. Independent outcomes have absolute bound $A=K^2$ for a direct split, or $A$ equal to signed amplitude for the mixture. The rule $N=\lceil73780 A^2\rceil$ suffices for sampling error $0.01$ at failure probability at most $0.05$. Its optimum for signed words under the same cap is exactly 73,781 at every odd $p\ge15$. Each parallel trial uses two state copies.

`direct_depth` charges a definite-parity polynomial its degree and a mixed-parity one twice its degree under the controlled-walk convention. `word_same_cap_query_bound` bounds total queries by $mp$ times the upper trial count. The `word_relaxed` columns allow depth $m\lceil p/2\rceil$ and take $p$ identical letters of size $m$. This costs 73,780 trials at every power.

`approx_runs` is a different task. The displayed approximation has exactly the same degree and cost one, with uniform and trace error at most `approx_bias_hi`. Its sampling error adds to the possible bias. None of these counts includes state preparation, compiled gate synthesis, noise or device measurements. The 61-digit power tests compact certificates. Its query depth is prohibitive.
