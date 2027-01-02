# What does parallel QSP factorization cost?

[Short proof](PROOF.md) · [Worked examples](START.md) · [Original tradeoffs paper](paper/tradeoffs.pdf) · [Sharp bounds from endpoint data](alignment/alignment.pdf) · [Software](alignment/algorithm/README.md) · [Prior work](PRIOR.md)

## The answer for exact products

Take a globally nonnegative real polynomial of degree $2kq$ whose maximum on $[-1,1]$ is one. Write it as the squared modulus of a degree-$kq$ amplitude. An allocation divides its roots into $k$ packets of $q$ roots. Each packet defines one factor. Multiplying their individual uniform norms and dividing by the norm of the full amplitude gives the cost $K$. First minimize that cost on an input. Then take the supremum over inputs to obtain $W(k,q)$.

**The order is known.** The [starting note and earlier proofs](PRIOR.md) give $W(k,q)=(2q)^{\Theta(k)}$. The [two-location construction](PROOF.md) and [power saving](saving/saving.pdf) give universal $a,C>0$ with

$$
 (2q)^{\lfloor k^2/4\rfloor/k}\le W(k,q)\le (Cq^{1-a})^{k-1}.
$$

With [two factors](../paper/circles.pdf) the sharp power of $q$ is $1/2$. When both $k$ and $q$ grow the [general bounds](frontier/frontier.pdf) put $\log W/(k\log q)$ between $1/4-o(1)$ and $1/3+o(1)$. The unrestricted sharp coefficient is open.

## An exact answer using the initial loss

Let $L$ be the logarithm of the cost of assigning every linear factor to its own packet. This compares the product of the individual maxima with the maximum of their product. In the first range, $0\le\Lambda\le\log(1+q)$, restrict the inputs to $L\le\Lambda$. The [endpoint paper](alignment/alignment.pdf) proves

$$
 \sup_{L\le\Lambda}\log K_{\rm opt}
 =\frac{(k-1)q}{kq-1}\Lambda+E,
 \qquad 0\le E\le C\frac{\Lambda}{kq}.
$$

A single exceptional root with all other roots equal gives the displayed main term. The remainder vanishes throughout the first range once both $k$ and $q$ are sufficiently large. At **every** degree it vanishes if $(q-1)\Lambda/(kq-1)\le7/20$. A [rational allocation rule](alignment/algorithm/guide.md) attains this last guarantee without evaluating a norm.

For each sufficiently large $q$, the largest initial interval common to all widths ends at $\Lambda/k=t_q$, the positive solution of

$$
 1-e^{-2t_q}=(q-1)(e^{2t_q/(2q-1)}-1).
$$

It tends to $0.796812\ldots$. Three real sites already give strict failure arbitrarily close above the boundary at $k=2$. The paper also treats unequal balanced degrees, root distances and higher losses. The asymptotic cutoffs are not numerical prescriptions for an individual input.

## Which results apply to my problem?

| Situation | What changes |
| --- | --- |
| Degree $2D$ with $q<D\le kq$ | The [worst log cost](paper/tradeoffs.pdf) has order $(D/q)\log(2q)$. One slot suffices when $q\ge D$. |
| Fixed small error at full capacity | [Additive error](scales/scales.pdf) reduces the worst log cost to order $k$. [Relative accuracy](paper/tradeoffs.pdf) retains the order $k\log(2q)$. |
| A fixed number of root locations | [Finitely many sites](finite/finite.pdf) gives a strict leading improvement over $1/3$. At three sites it resolves the effect of a minimum distance to both endpoints. |
| Most roots coincide | [Ordered endpoint ratios](weighted/weighted.pdf) yield an exact optimum over a specified class. Removing the order can change the answer. |
| A candidate worst family for the upper coefficient | [Endpoint conditions](terminal/terminal.pdf) force sparse intermediate distance bands and a specific limiting residue. Whether any family reaches $1/3$ is unknown. |
| Packets may be merged later | [Regrouping](orders/orders.pdf) gives a sharp leading two-group law, with [distant-root refinements](reuse/reuse.pdf) and [exact algorithms](regroup/README.md). Each group is normalized afresh. |
| Other measurements or representations | [Scoring all outcomes](paper/tradeoffs.pdf), [signed products of linear squares](signedcost/signedcost.pdf) and [spare linear slots](spares/spares.pdf) change the optimization. Their costs have different meanings. |

## Run a checked split

From this directory, using standard Python 3.12, run

```sh
out=$(mktemp -d)
python3 -BSO alignment/algorithm/cases.py graded14 > "$out/input.json"
python3 -BSO alignment/algorithm/solve.py "$out/input.json" "$out/plan.json" --extra
python3 -BSO alignment/algorithm/confirm.py "$out/input.json" "$out/plan.json"
python3 -BSO alignment/algorithm/saving.py check alignment/examples/marker.json alignment/examples/marker.proof.json --bits 36
```

The [selector](alignment/algorithm/README.md) certifies 60 of 60 small optima. The [larger test](alignment/comparison/README.md) uses 14 filters with independently certified optima. The selected split is strictly above the optimum in all 14, by less than two parts in ten million in relative amplitude cost. For coefficient input use the [full factorizer](factor/README.md).

## What the experiment pays

In the direct normalized product estimator, multiplying an observed mean by $K^2$ restores the target. At fixed confidence, independent bounded trials give a sufficient count of order $K^4/\varepsilon^2$ for sampling tolerance $\varepsilon$. Include any prefactors, approximation bias and other costs of the specific protocol. For example, the [windowed purity calculation](factor/purity/README.md) separates a better factorization from an additional correction to the response.

A large value of $W$ alone gives no general sampling, runtime or quantum query lower bound. See the [measurement models](readout/readout.pdf), the [proof audit](AUDIT.md) and the [Lean scope](alignment/lean/README.md). These are unrefereed research results.
