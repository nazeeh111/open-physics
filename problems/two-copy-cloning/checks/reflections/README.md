# Which Hermitian control is optimal?

Give each endpoint (00 and 11) probability $p$, and each mixed question (01 and 10) probability $1/2-p$. With one command, enclose the **best score over common Hermitian controls and all initial states** in the family of [Changes of optimal decoder in weighted two-copy quantum cloning](../../paper/reflections.pdf). Theorem 1.1 shows a real rank-one reflection always suffices. The program returns such a direction beating the lower endpoint. It can also construct the actual state and play it through the channels.

The [unrestricted uniform game](../../README.md) remains open. The bounds for this family have two different uses. The lower endpoint gives an achievable score in the unrestricted game at these weights. The upper endpoint rules out a better score **within the stated family**.

## Try a new distribution

Run these commands in the [problem directory](../../) with Python 3.10 or newer. The programs need only the standard library. They write to standard output.

```sh
python3 -IB checks/reflections paired 1/6 --digits 11
python3 -IB checks/reflections paired 1/6 --digits 11 --state --json |
    python3 -IB checks/reflections verify -
```

At $p=1/6$ the two mixed questions each have probability $1/3$. The optimum over this family lies in $(0.609142489516,0.609142489521]$. One direction that beats the lower endpoint is proportional to $(14688911360,-8599124127,-6108166303,0)$. You can verify the score of that particular direction separately.

```sh
python3 -IB checks/reflections solve 14688911360 -8599124127 -6108166303 --weights 1 2 2 1
```

The two lookups answer different questions.

| Command | What varies | How to interpret the upper endpoint |
| --- | --- | --- |
| `paired` | Common Hermitian control and state | No allowed Hermitian unitary on the four slots does better |
| `solve` | State only | The specified control cannot do better at the supplied weights |
| [`checks/strategy solve`](../strategy/README.md) | State for general supplied channels | The specified channels cannot do better at uniform weights |

A quoted interval $(l,u]$ means a witness beats $l$ strictly, and $u$ is an upper bound. To test an exact threshold between the endpoints, request more digits or leave the comparison undecided. At equal weights, for instance, the cycle has exact score $(4+s)/16$, where $s$ is the root of $s^3-2s^2-17s+2=0$ between 5 and 6.

## How to play the direction

Each player has an eight-dimensional input written as one bit $g$ and one four-valued slot $k$. Write $k=2x+y$ with $x,y$ bits. At the corresponding endpoint Alice returns $(g\oplus x,g\oplus y)$, retaining $g\oplus x\oplus y$. Bob interchanges the two returned bits. The symbol $\oplus$ denotes addition modulo two.

For the mixed questions choose a nonzero complex column $n$ and set

$$
U=I-2nn^*/(n^*n).
$$

This reverses the direction $n$ and fixes its orthogonal complement. The negative eigenspace has dimension one. Let $H$ exchange slots 1 and 2, numbering from zero.

| Question | Alice sends $g$ on | Bob sends $g$ on | Slot gate if $g=1$ |
| --- | --- | --- | --- |
| 01 | wire 1 | wire 2 | $U$ |
| 10 | wire 2 | wire 1 | $HUH$ |

Apply the gate **coherently** before discarding the slot. At $g=0$ the slot gate is the identity. Any untested output may be filled with zero. In particular, measuring $g$ first can change the channel.

The cycle uses $(1,-1,0,0)$. The reuse gate uses $(1,-1,-1,0)$. There are exactly two changes of maximizing projective direction at positive paired weights.

| Probability on each endpoint | Best rank-one gate |
| --- | --- |
| $0<p<p_{\mathrm L}$ | First varying direction |
| $p_{\mathrm L}<p<p_{\mathrm H}$ | Second varying direction |
| $p_{\mathrm H}<p<1/2$ | Cycle |

The two adjacent directions tie at each threshold. The bracket for $p_{\mathrm L}$ is $(0.18239974566950679701,0.18239974566950679702)$, and that for $p_{\mathrm H}$ is $(0.23120406541547,0.23120406541548)$. In particular, one quarter is on the cycle side. Section 9 proves the count by covering the entire parameter region.

## Four unrelated weights or a complex gate

The order of `--weights` is always **00, 01, 10, 11**. Supply nonnegative weights with positive sum. They are normalized automatically. Enter three or four coordinates, each as a real number or as `real,imaginary`. A missing last coordinate is zero. Put options first and use `--` before coordinates containing minus signs and commas or fractions.

```sh
python3 -IB checks/reflections solve 4 -6 -1 --weights 3 9 7 5
python3 -IB checks/reflections solve --weights 7 1 4 5 --digits 8 -- 2 1,-1 -2,1 3
python3 -IB checks/reflections solve 1 -1 0 --digits 20 --json |
    python3 -IB checks/reflections verify -
```

The first interval is $(0.61448303184707,0.61448303184708]$. Compare this with the [cycle and reuse scores](../decoders/README.md) at the same weights. The complex example gives $(0.57110229,0.57110230]$.

Use integers, decimals or fractions without exponents, at most 72 characters per real number. After clearing denominators and removing common integer factors, the normal components may have at most 160 bits and the four relative weights at most 48 bits. These are limits on entered data for fixed gates. The paired solver takes a single probability strictly between 0 and $1/2$. For zero weights use `solve` to evaluate a specified gate. The paired precision range is 1 to 32, and the fixed precision range is 1 to 36.

## Supply an entire negative eigenspace

Every Hermitian unitary is determined by its negative eigenspace. Supply `--span` in place of the normal to try a gate in any of the five possible dimensions. Each entry of the JSON array is one vector. They need to be linearly independent, but they may overlap. A real coordinate is an integer or a quoted decimal or fraction. A nonreal coordinate is a quoted pair such as `"0,1"` for $i$.

```sh
python3 -IB checks/reflections solve --span '[[1,"0,1",1,0],[0,1,1,1]]' \
    --weights 7 1 4 5 --digits 9 --json | python3 -IB checks/reflections verify -
```

This gate has two negative eigenvalues. Its optimum at these weights is in $(0.559179620,0.559179621]$. The verifier uses integer Gram–Schmidt and checks that the resulting matrix is Hermitian, squares to the identity, negates every supplied vector and has trace $4-2r$ for $r$ vectors. The trace fixes the multiplicity exactly. Use `--span '[]'` for the identity. The `channels` command accepts the same option.

To see all four optimal controls for uniform questions, start with `[[1,-1,0]]` and optionally include either or both of `[0,0,1]` and `[0,0,0,1]`. They all score $(4+s)/16$. At general paired weights the maximizing controls follow from the rank-one optimizer in Theorem 1.1. The rational direction in a numerical bracket is a witness and may differ from an exact optimizer.

## What the verifier actually checks

Both report types are JSON. Use `verify -` to read standard input, or supply a saved file. Check the printed weights against the intended instance. The verifier evaluates the instance recorded in the report.

- `paired-1` gives the endpoint fraction, requested precision $k$, integers $L,U$ in units of $10^{-(k+1)}$, and a real direction with last coordinate zero. The width is at most five such units. The lower test evaluates the even sector at that direction. The upper test reconstructs a cover of the compact square using exact polynomial coefficients. The reduction to this square, including all negative multiplicities and complex directions, is proved in the paper. Use `--state` to include an input vector in the JSON and check it separately by the forward channel calculation.
- `reflection-1` and `subspace-1` give the normal or a basis for the negative eigenspace, the weights, the precision $k$, consecutive integers $L,U$ in units of $10^{-k}$ and a physical input. The upper test eliminates the Hermitian matrix for the Bell insertions using integer arithmetic. The lower test acts with the two players’ channels on every coordinate of the input and sums the probabilities. A decimal calculation can suggest a short state. It supplies no proof. If necessary the search uses exact bisection and back substitution.

The `state` field contains one vector in the [standard format](../strategy/README.md#enter-a-state). Each row gives the referee address, Alice's input index, Bob's input index and the real and imaginary parts of the coefficient. An input index is $4g+k$. Divide the vector by its Euclidean norm. The `channels` command exports the forward routes and Kraus operators for a fixed normal. To play a uniform example through the independent implementation in Bash or Zsh without writing any files, use

```sh
python3 -IB checks/strategy score \
    <(python3 -IB checks/reflections channels 1 -1 0) \
    <(python3 -IB checks/reflections solve 1 -1 0 --json) --digits 14
```

The independent player scores the returned state at **uniform** weights. A state optimized at other weights can have a different uniform score.

## Reproduce the proofs

```sh
python3 -IB checks/reflections/test.py
```

The tests include a forced fallback to exact elimination, singular pivots, unequal weights, an imaginary coordinate, the fourth slot, tiny endpoint probabilities, a 32-digit certificate, forward-channel comparisons and corrupted reports. To replay the finite proofs from the problem directory, run

```sh
for proof in physical transition independent lower_sectors crossing derivatives branches \
             odd moments curvature gradients interpolate variance phases \
             hermitian check_complex lower_hermitian check_lower
do
    python3 -IB "checks/reflections/$proof.py" || exit 1
done
```

| Program | Check |
| --- | --- |
| `physical.py` | All three rows of the comparison table using full Bell insertions |
| `transition.py`, `independent.py` | High transition and two independent covers of directions |
| `lower_sectors.py` | Lower range of the other sign sectors |
| `crossing.py`, `derivatives.py` | Two simultaneous contacts by expanded polynomials and by direct interval differentiation |
| `branches.py` | Strict convexity and exclusion of extra switches, including the singular limit |
| `hermitian.py`, `check_complex.py` | Two negative eigenvalues near the upper switch, and independent complex tensor tests |
| `lower_hermitian.py`, `check_lower.py` | The two sharper denominator tests near the lower switch and checks of the clearing factors |
| `odd.py` | A separate proof for the remaining odd and negative sectors over the full lower range |
| `moments.py` | Projection, first and second derivatives, and 25 exact tensor comparisons |
| `curvature.py`, `interpolate.py` | Curvature signs by expansion and independent interpolation |
| `gradients.py`, `variance.py` | Two interval checks excluding two large slopes at once |
| `phases.py` | 1,024 physical phase tests, including 256 attaining examples |

The last four scripts in the command give supplemental local comparisons near the two transitions. The proof over the whole range uses the compression argument of Section 11. The independent interval checks take longer than one score calculation.

Only the input convention in `physical.py` differs internally. Its printed tuples group the endpoints first, in the order 00, 11, 01, 10. The commands at the top of this page always use 00, 01, 10, 11.
