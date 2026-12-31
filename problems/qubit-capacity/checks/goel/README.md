# Operational capacity and exact channel tests

The checked endpoint is [Threshold.lean](Threshold.lean). In Goel's finite Kraus model, with total Pauli error probability `q` in `[0, 3/4]` and half-amplitude damping `A`, it proves

```text
Q(D_q ⊗ A) > 0   ↔   q < 1/4
Q(A) = 0
D_q is antidegradable   ↔   1/4 ≤ q
```

The final theorem `QubitCapacity.Threshold.target` reduces superactivation by this pair at `q = 4873/20000` to `AllPowers D_q`. Its right side quantifies over every matrix at every positive block length. The theorem does not discharge that side. The partner reduction for arbitrary qubit channels is in the paper.

## Rebuild the proof

Use a separate checkout of [Goel's repository](https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion), Git, Python 3.10 or newer, Lake and the Lean toolchain specified by the pinned project. Run these commands from this directory. Use a clean scratch directory of your own. The Mathlib cache is optional if the dependencies are built locally.

```sh
git clone https://github.com/david44hello/paper_depolarizing-capacity-quadratic-criterion.git source
git -C source checkout --detach dabaf9e2cb3fa1b5e209040a2ade4c75758ed8b5
(cd source/lean && lake exe cache get)
export ELAN_TOOLCHAIN="$(cat source/lean/lean-toolchain)"
export LEAN_NUM_THREADS=2
python3 -B focused.py source focus --modules-only
python3 -B bridge.py source focus --focused
```

The compiler must report Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The last command rechecks the upstream pin and compiles the local consumers with warnings treated as errors. Each axiom list is parsed, including multiline lists. Missing names, duplicates and dependencies outside `propext`, `Classical.choice` and `Quot.sound` cause failure. The [recorded run](bridge.txt) covers 36 roots including three upstream results. The log records the local platform and compiler.

### What was compiled

[focused.py](focused.py) walks the dependency graph of `DepolarizingCriterion.Capacity.Examples`. The verified run compiled all 45 modules of this graph. Seven umbrella Mathlib imports were specialized and three downstream files received explicit Mathlib imports. The script compares all non-import text with the pinned sources. Modified copies are made only in the scratch directory. The build selects that directory for the upstream theorem modules and excludes the upstream local build directory from its search path. For an independent audit, start fresh. An interrupted run can reuse the script's locally built objects and source stamps.

[bridge.py](bridge.py) imports the real [dual-rail](../../lean/QubitCapacity/Rail.lean) and [two-erasure](../../lean/QubitCapacity/Six.lean) proofs from the local 4.19 project. It updates one Mathlib import path per file, a renamed conditional simplifier, obsolete Boolean sum simplifiers and one redundant tactic. The theorem statements are preserved.

| Module | Checked role |
|---|---|
| [Operational](Operational.lean) | Equivalence to positive rate with eventual codes, worst-case pure-state fidelity and unrestricted encoders and decoders. Also checks the singular Sylvester formula, the upstream lower endpoint and the quantified superactivation predicate. |
| [Joint](Joint.lean) | Damping Kraus matrices, common two-receiver extension, zero capacity, both physical pairs including the unused depolarizing input, and the exact positive ratio excess `36723383/11307150000000`. |
| [Lift](Lift.lean) | Sufficiency of a compressed Sylvester equation on disjoint output spaces. Handles an unnormalized input vector. |
| [Packed](Packed.lean) and [Routes](Routes.lean) | Six physical pairs realize two independent half erasures of dimensions two and four, with five spectator outputs. Checks injectivity of the indexing and the sum of the spectator weights. |
| [AllDepolarizing](AllDepolarizing.lean) | The real equations imply a quadratic violation of the sixth tensor power and a positive operational capacity for every total error below one quarter. |
| [Clone](Clone.lean) and [TensorAD](TensorAD.lean) | An independent construction of both marginals of the depolarizing broadcast channel and closure under tensor product. Goel also supplies these facts. |
| [Threshold](Threshold.lean) | Both directions of the exact sign theorem, its coding form and the equivalence for the requested pair. |

The power at which the quadratic test fails need not be the length of a transmission code. The proof uses the upstream amplification theorem.

### Additional checks

Run `python3 -B three.py` and `python3 -B precision.py` to verify two separate three-use lower bounds using standard Python. The latter checks a strict rational inequality close to the reported three-use threshold by enumerating the 64 Pauli words. Its local Lean counterpart is [Three.lean](../../lean/QubitCapacity/Three.lean).

As an alternative, `python3 -B bridge.py source literal` requests the original upstream imports. The separate `python3 -B verify.py source --full` requests the paper's 29 mapped declarations and the nine roots from Operational. These larger alternative builds were not the source of the recorded result.
