# Replaying the proofs

From this directory run `python3 -I -B run.py`. The five transition inequalities and five closed intervals use Python 3.11 or newer and the standard library. No optimizer, network connection or supplementary files are needed. All comparisons determining acceptance use integers or exact fractions.

`python3 -I -B negative.py` checks that altered certificates are rejected, including a change of one unit in each claimed constant. For a slower reconstruction of the weights in the first four covering certificates from their directions, run `python3 -I -B run.py --recover`. The default replay already verifies the full identities by exact elimination.

## Covering

In `cover.py` label 0 denotes the normalized rank-three code projector. Label 1 denotes the normalized projector of a test space U of dimension k in the orthogonal complement. Write a for the sum of the 210 squared Pauli means of the normalized code projector. With any orthonormal code basis $v_1,v_2,v_3$, the only divisor in q is the test rank k.

$$
q=\frac1k\sum_{b=1}^3\sum_{1\le\mathrm{wt}(E)\le2}\|P_U E v_b\|^2.
$$

| File | Test rank | Extra condition | Strict lower bound |
| --- | --- | --- | --- |
| six.json | 6 | None | q > 1/12 |
| one.json | 1 | None | q + a > 17/2500 |
| ten.json | 1 | None | q + 10a > 339/5000 |
| pure.json | 1 | a = 0 | q > 1099/2500 |

The objective includes the factor 128. Each file contains a positive integer scale, a constant, and pairs of a positive weight and a probe. The identity is scale times objective minus constant times the empty-support coordinate minus the sum of weighted probes. It must reduce to zero on the equations. The strict bound follows by comparing the constant with 128 times the scale times the stated threshold.

For scalar probes the fields are the type, the two labels and the weight. Types B and S are the ordinary and spin-reversed transition sums multiplied by 128. Type D subtracts 128 times the squared means from the rank times B. A scalar A uses the squared means. For a matrix probe the fields are a key and an integer direction. A key of type A gives the Gram matrix at the weight in the third field. For the remaining probes the key gives the type, slot labels, number of active sites and number of alternating pairs. The probe uses the integral one-site vectors and determinant convention of the paper.

| Type | Operation |
| --- | --- |
| m | Product of the three states |
| q | Spin transpose in the first slot |
| c | Two stacked directions with a common last label |
| b, d | Transposed swap subtracted from a multiple of the identity for first labels 0, 1 respectively |
| t, u | The two-swap test with three equal labels 0, 1 respectively |

## Retaining the single-error space

The five-plane calculation in `support.py` uses `support.json`. Label 2 denotes the normalized projector onto the single-error space. The unnormalized projectors P, X and Q have ranks 3, 5 and 66. The other two labels are S = Q − P and T = I − Q − X. The five-plane is orthogonal to the range of Q. Weight-two transitions from P to X and weight-one transitions from Q to X contribute to the objective. They are never set to zero in the certificate.

* Each entry under `equations` contains three projector letters, a sorted seven-digit word and a signed integer. The word indexes the swap equations in the paper. The first slot weight is the number of digits 1, 2 and 4.
* Each entry under `positive` contains the probe name, number of active sites, number of alternating pairs, integer direction and positive multiplier. The names start with m, q, c, b or t as above. For m use the following three projectors. For q, repeat the last projector if only two are listed. For c, the suffix gives the last slot and the three input directions are in P, X, Q order. For b the two letters are the repeated projector and the last one. For t the single letter denotes the projector in all three slots.
* Before summation divide each nonzero equation or positive row by the positive gcd of its integer coefficients. Subtract `scale` times the objective, which includes the factor 128. The two terms of the energy have coefficients `[1,1]`. Compare the resulting constant with `value` and the sum of absolute nonconstant coefficients with `radius`. The strict comparisons use the worst permissible signs of all coordinates.

The complete repository also includes `crosscheck/support_rows.py`. It expands all 305 equations and 1,025 probes a second way with Pauli products and direct tensor amplitudes, then compares the signed result and its margin.

## Omitted test

In `gap.json`, an interval [l,h,d] means l/d through h/d inclusive. The 99 probes on each interval are given without multipliers. Elimination in `linear.py` solves for positive integers and separately checks the resulting homogeneous identity. The spacing variables start at index zero. The checker requires all adjacent endpoints to agree.

| Label | Probe in `gap.py` |
| --- | --- |
| gij | Product of spacings i and j |
| bi | Spacing i times the sum of the two middle eigenvalues |
| li, hi | Spacing i times the lower or upper linear slack |
| quad, var | Product of slacks or difference of squares |
| g with a direction | Spacing Gram matrix |
| Aw, Xw | Joint I,Z Gram matrix or transverse Gram matrix at rest weight w |
| Bwij, Uwij | Two-by-two I,Z ordinary or reversed transition matrix |
| Bwijt, Uwijt | Transverse eigenvalue, with t equal to 0 for plus and 1 for minus |

## Controls

`controls.py` evaluates the identity and all 210 compressions for a two-column Steane code and for the three- and four-column sign examples in *Necessary conditions for encoding a qutrit in seven qubits*. The last four examples each fail exactly their prescribed test. They are controls for the distinction between 209 and 210 equations. The same file checks the one-site omission balance coefficients and all 49 six-site sign sums. The proofs of positivity, the physical interpretation and the symmetry justifications are in the paper.
