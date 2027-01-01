# The first positive block near complete dephasing

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](exact.py) · [Numerical checks](numerical.py)

**The first positive coherent information can take order $1/q$ uses even when the only Pauli errors are $X$ and $Z$.** Here $q$ is the probability of a bit flip. The lower bound covers arbitrary inputs, including entanglement across the entire block. Two repeated words suffice for the upper bound.

## Which channels does this cover?

In the order $I,X,Y,Z$ the probabilities are

$$
\frac12(1-q+b,\ q+c,\ q-c,\ 1-q-b),
\qquad 0<q<1/2,\quad |b|\le 1-q,\quad |c|\le q .
$$

Thus $b$ is the difference between the probabilities of no error and of a pure phase flip. Varying $c$ splits the bit flips between $X$ and $Y$. The case $c=q$ omits $Y$ entirely.

| Question | Answer |
| --- | --- |
| Can an arbitrary block with few expected flips have positive coherent information? | For each fixed $K$ there is a constant $h_K>0$. If $b_a^2\le Kq_a$ at every site and $\sum_a q_a\le h_K$, every mixed input gives strictly negative coherent information. The sites may have different parameters. |
| How long can the first positive test take? | For identical sites with $b=\sqrt{Kq}$ and fixed $K\ge 37/5$, it takes more than $h_K/q$ uses and at most $\lceil 1/q\rceil$ for all sufficiently small $q$. The bounds are uniform in $c$ and apply also to normalized rank-two projections. |
| What about a fixed channel just outside antidegradability? | At $c=q$ the boundary is $b^2=2q-3q^2$. The lower bound applies to $b^2=2q$, but the sign at unrestricted lengths remains open here. |

The expected number of flips is the sum of the bit-flip probabilities. For identical channels this is $nq$. The proof gives the asymptotic order of the first positive block in the indicated family. It does not specify the leading constant or a practical value for $h_K$.

## Why the missing error matters

The [earlier dephasing argument](../paper/dephasing.tex) treats $c=0$. At $c=q$, every mixed input gives a singular joint state of the receiver and a purifying reference. Every allowed error matrix is symmetric, and swapping two purification columns with a minus sign gives a vector orthogonal to all the error images. A method that requires an invertible joint state therefore encounters an exact zero eigenvalue.

The new argument bounds the inverse of the **receiver alone** using products of multiaffine polynomials. It then splits an integral for conditional entropy so the contribution from small reference eigenvalues retains its full coefficient. Theorem 3.1 gives a quantitative bound relative to a truncated entropy computed from the classical output words. Its leading coefficient is sharp.

## A positive example at one expected flip

One fair bit selects either the positive or the negative $X$ eigenstate, repeated at every site. With $b^2=7.4q$ and $n=\lceil1/q\rceil$, the limiting coherent information of this pair as $q$ decreases to zero is about **0.000023276 nats per block**. Proposition 2.1 certifies a lower bound of 0.000016 nats for the limit using rational arithmetic. Figure 1 shows how the limit varies with the expected number of flips. A negative point on that curve applies only to these two words.

The [product-word paper](../words/README.md) proves a finite interval for a related example at $b^2=7.5q$. The [main study](../README.md) explains how an all-length zero-capacity result outside antidegradability would bear on joint transmission by two qubit channels. Here the channel changes with $q$. Excluding every fixed length as $q$ tends to zero still permits a positive answer at a growing length.

## Reproduce the checks

From this directory, run Python 3.11 or newer with assertions enabled. The exact checker requires only the standard library. The numerical checker also requires NumPy. The reference run used Python 3.14 for the first and Python 3.13 with NumPy 2.5.2 for the second.

~~~sh
python3 -B exact.py
python3.13 -B numerical.py
~~~

The exact checker evaluates all 8,192 upper rectangles for the receiver integral using integers. The upper sum before division is `3754280963434110541117`. The script also checks scalar identities and the mask counting and allocation inequalities on rational samples through six sites. Look for `All exact checks passed.`

The numerical checker reconstructs the physical channel from the Pauli strings in 96 cases on one to four qubits, with 384 evaluations of the resolvent. It checks the singular vector, the weighted receiver bound, the flip decomposition and the estimates for the two reference directions. It also checks all 37 points plotted in the paper and the following finite repetition examples with $c=q$ and $q=1/n$.

| Uses | Coherent information in nats |
| ---: | ---: |
| 1,000 | 0.00097645838 |
| 10,000 | 0.00030526595 |
| 100,000 | 0.00011026565 |

Look for `All numerical checks passed.` The numerical tests are diagnostics. The uniform claims rely on the proof.

## Rebuild the paper

The source includes the figure coordinates and bibliography. It uses pdfLaTeX, AMS classes, Latin Modern, geometry, microtype, TikZ, hyperref and bookmark. For the TeX Live 2026 reference build run

~~~sh
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
    pdflatex -halt-on-error -no-shell-escape main.tex
done
~~~

Open Physics · Research draft · 1 January 2027
