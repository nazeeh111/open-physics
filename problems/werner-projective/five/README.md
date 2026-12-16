# The sharp real Grothendieck inequality for five columns

The constant is $\sqrt{2}$ for every real dimension at least two, with any finite number of rows. For fixed unit column vectors, the maximum ratio is $\sqrt{2}$ exactly when there is an orthogonal pair and at least two rows are allowed. The equality theorem in the paper describes how weighted CHSH rows can be grouped. No bound at the target visibility $173/250$ for arbitrary menu sizes follows from this restricted result.

## Verification

From the certificate directory, or `anc` in the source archive, run

```sh
python3 verify.py
```

Use Python 3.11 or later with assertions enabled. No external packages, compiler, network, optimization software or random seeds are needed. The driver checks the SHA-256 digest and invokes both programs. They can also be run separately.

* `pentagon.py` enumerates positive dependences by projection and maximal minors. It constructs the inequalities directly, checks integer matrices by fraction-free elimination and takes separate outward ceilings.
* `polar.py` reconstructs the 140 row rays, computes sign characters by summation, and obtains the dependence cone one equation at a time. It evaluates the determinants by subset expansion, checks quadratic pieces with rational endpoints and takes one final ceiling per leaf.

The programs share `pentagon.json` and the label conventions documented in the paper. The nine relation classes have 1, 85, 137, 15, 526, 1,937, 65, 1,506 and 571 choices of right sides after symmetry. Two of the 4,843 cases admit direct pair decompositions. The remaining 4,841 trees contain 5,044 leaves and reach depth 10. In units of $2^{-31}$ the largest upper bounds are $-184286$ and $-184288$ after their respective rounding procedures.

The data specify positive tangent prices, symmetric matrices via the lower triangle, and bisections of the ten Gram entries. The checks cover the continuous correlation matrices in each box. They do not assume that the numerical optimization found a global maximum. The paper proves the passage from these scalar comparisons to the sign law, the sharp ratio and its equality cases.

This proof uses the absolute-value reduction of [Marseille Team Maths, Section 13](https://hexagonmath.org/2612.01243v2) and the [CHSH example](https://doi.org/10.1103/PhysRevLett.23.880). The sign law, dependence calculation and certificates are described in the accompanying paper.
