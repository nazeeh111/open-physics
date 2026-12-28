# A direct gap bound at a fair qubit readout

[Paper](../paper/axis.pdf) · [LaTeX](../paper/axis.tex) · [Source and verification scripts](../paper/arxiv/axis.tar.gz) · [Lean dependencies](fair-stability-axioms.txt)

Suppose the qubit measurement $X$ gives two equally likely outcomes.
Write $z$ for the signed mean of the other qubit measurement $Z$.
Let $a^2$ be the variance of the conditional mean of $X$ when Bob
reports the outcome paired with $X$. Both scores use $+1,-1$.
If $G_2$ is quantum mutual information minus the sum of the two
classical mutual informations, in bits, the paper proves

$$
  (\ln 2)G_2\ \ge\ \frac{z^2 a^2}{72\,000\,000}.
$$

This estimate explains the stability of the fair case. When $|z|$
is bounded away from zero, a small gap forces the conditional means
of $X$ to be small in mean square. It applies to mixed and singular
states. Empty outcomes contribute zero.

[Zhang and Qian, Theorem VI.1](https://arxiv.org/html/2608.14806v4)
prove the nonnegative sign when either binary readout is fair,
allowing a more general second system. Here the argument uses the
qutrit and both mutually unbiased pairs to obtain an explicit
variance bound. It uses no subdivision of the qubit means. For two
biased measurements the same argument gives two lower bounds that
can be negative. The [unrestricted sign proof](../paper/cover.pdf)
uses a separate calculation.

## How the estimate works

The proof keeps the losses in two binary information comparisons.
A linear test of the second loss bounds a symmetrized product of
the qutrit scores. A second test detects the failure of a score
to commute with the square root of Bob's state. Its polynomial
weight cancels the unobserved qubit coordinate. The third step uses
the fact that a qutrit observable diagonal in one basis has three
off-diagonal entries of equal modulus above the diagonal in an
unbiased basis. The estimates extend to every rank by continuity.

Section 8 gives a family where three measured tables are exactly the
same for a separable state and entangled states of ranks five and
six. The gap exceeds $6.5\cdot 10^{-11}$ in natural units throughout
the indicated family. Both original measured mutual informations
are positive, including at the singular endpoint.

## Formal coverage

* [FairBudget](CQC/FairBudget.lean) proves the real inequalities
  combining the two alternatives in the qutrit estimate, the two
  square-root costs, the estimates with and without the extra
  covariance and the final coefficient at a fair readout.
  These statements take numerical inequalities from the operator
  argument as hypotheses.
* [FairPencil](CQC/FairPencil.lean) encodes a number $a+b\sqrt{-3}$
  by its integer pair. Lean proves the determinant recurrence equals
  the ordinary complex determinant. It then checks all 13 reported
  intervals for the scaled leading determinants in Section 8 by
  kernel reduction. The scaling factor on an order-$n$ determinant is
  $6000^n$.

The [13 declarations](fair-stability-axioms.txt) cover these parts.
The binary loss identities, operator estimates, passage to singular
states and the interpretation of the determinant signs for this
particular proof are justified in the paper. The status of the
separate all-state formalization is on the [proof map](Cover.md)
and the [finite test page](Table.md).

## Reproduction

Run from the pinned Lean 4.19 project with Python 3.10 or later.

~~~sh
lake build CQC.FairBudget CQC.FairPencil
work=$(mktemp -d)
for f in FairBudget FairPencil
do
  lake env lean -DwarningAsError=true "CQC/$f.lean" >> "$work/report"
done
cmp "$work/report" fair-stability-axioms.txt
tar -xzf ../paper/arxiv/axis.tar.gz -C "$work"
cmp "$work/axis.tex" ../paper/axis.tex
python3 -IB "$work/anc/verify.py"
~~~

The standard-library script uses a permutation sum independent of the
Lean Laplace expansion. It also checks the rational relaxations and the
strict bound for the example. With NumPy installed,
`python3 -IB "$work/anc/diagnostics.py"` tests 1,310 instances of the
geometry and 864 density matrices, split evenly among ranks one to
six. These numerical checks illustrate and test the formulas.

Nazeeh Abdul-Hadi directed the project. OpenAI Codex developed the
analytic argument, matrix examples, verification code and manuscript.
