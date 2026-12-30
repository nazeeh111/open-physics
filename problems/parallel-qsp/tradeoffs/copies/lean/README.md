# A kernel-checked lower bound for the number of copies

The theorem `CopyBound.joint_exclusion` in [CopyBound.lean](CopyBound.lean) rules out 95% confidence at absolute error 0.01 with **any number of copies from zero to 1,692,800**. It suffices to test diagonal qubits. The input state is unknown, and the same real-valued joint measurement is used under every hypothesis.

For a two-by-two density matrix $R$ the target is

$$
T(R)=\frac{16^{64}}{15^{60}}\operatorname{Re}\operatorname{Tr}
      \big(R^{124}(I-R^2)^4\big).
$$

This spectral window uses four slots with a degree cap of sixteen in the direct representation. The lower bound counts copies and allows the experimenter to replace that representation by any joint measurement.

## What is formalized

* `path_pay`, `conditional_loss` and `bayes_bound` charge successive overlaps along a path of separated hypotheses. The answer law conditional on an observed bit string can be any Borel probability measure. It need not depend only on the count.
* `ratio_identity`, `upper_tail`, `lower_tail`, `reciprocal_bound` and `edge_lower` prove the directed integer bounds on the binomial tails. A pivot need not be the true crossing of the two likelihoods.
* `state_entry`, `qubit_density`, `tensor_coordinate` and `target_qubit` verify the independent product state, its positivity and trace, and the target formula. A word is represented by the subset of positions occupied by the second bit.
* `Observable` takes Borel sets of real answers to complex matrices. It requires positivity, the identity on the full space and finite additivity on disjoint Borel sets. These conditions cover ordinary measurements with a real-valued output. The probability rule is the real part of the state-effect trace.
* `test_bound` derives the lower bound for general joint effects. The diagonal entries of the success effects form subprobabilities at each word. The proof compares them with weighted path overlaps before grouping by the number of ones. `exact_reduction` handles the open error event $|z-T(R)|>0.01$ exactly.
* `samples_mono` proves that the lower bound cannot decrease when the sample size is reduced. `verified_edges`, `witness_bound` and `quantum_worst` check the complete numerical witness. `joint_exclusion` states the threshold without a numerical premise.
* The formal model starts with the Born probability rule. Reducing a specific circuit, ancilla construction or adaptive protocol to a measurement on the original registers is outside its scope. The upper bound for longest-row sampling is separate.

## Two independent numerical routes

The accompanying study uses a binomial interval around the mode. This Lean proof instead uses a separate pivot for each neighboring pair and a backward integer summation on each side. Both use the same seventeen qubits. In the formal proof the smaller eigenvalue is the probability of a one. The weighted failure bound is strictly greater than $0.050003882227605$.

The Python program [witness.py](witness.py) reconstructs the qubits and the integer comparison. It uses exact arithmetic and searches for useful pivots. [audit.py](audit.py) also recomputes the integer tests at the pivots actually written in the Lean file. Neither program supplies an assumption to the Lean proof.

## Reproduction

Use Lean 4.19.0 with Mathlib v4.19.0 available on `LEAN_PATH` and Python 3.12. For a Lake project pinning that Mathlib version, replace `lean` with `lake env lean`. Run from this folder.

```sh
lean -j 1 CopyBound.lean > CopyBound.log 2>&1 &&
python3 -BSO audit.py &&
python3 -BSO witness.py
```

The compiler must exit successfully. The audit requires all 118 theorem dependency lines in source order. It accepts only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. It also rejects ten deliberate corruptions, including a zero denominator. In the Lean file `decide +kernel` performs the integer checks by kernel reduction, without a native evaluation oracle. The 16 edges each use six recurrences of depth 1,792, or 172,032 integer steps in total. The formal replay can take substantial time.
