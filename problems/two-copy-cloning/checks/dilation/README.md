# Can these channels use the sharp cloning bound?

For the two-copy game, the bound for [commuting readouts with an angle condition](../../paper/readouts.pdf) depends on how the local channels are realized by unitaries. These checks work directly with channel matrices. They allow arbitrary finite input dimensions and retain joint processing of both output qubits.

**A positive result** on a pair gives an upper bound for every initial state. **A negative result** excludes the tested class of realizations. The actual score may still lie below the cubic benchmark. To optimize the state for the channels, use the [fixed-channel checker](../strategy/README.md). The [unrestricted game](../../README.md) remains open.

## Start here

Run in `problems/two-copy-cloning` with Python 3.10 or later. Direct tests and certificate verification use the standard library. Only numerical search needs NumPy.

```sh
python3 -IB checks/dilation pair checks/strategy/cubic.json
python3 -IB checks/dilation test checks/dilation/plane.json --player alice --wires 1
python3 -IB checks/dilation verify checks/dilation/plane.json checks/dilation/plane-bounds.json --player alice --wires 1
```

The first command tries all four ways to designate one player per mixed question. For the three-cycle strategy all four work. The second excludes the angle condition for Alice’s first mixed output in a qubit example. The last verifies an interval for the noise needed to restore the condition.

| Question | Alice’s tested outputs | Bob’s tested outputs |
| --- | --- | --- |
| 00 | Both | Neither |
| 01 | First | Second |
| 10 | Second | First |
| 11 | Neither | Both |

Use the [same JSON format](../strategy/README.md#enter-a-pair-of-channels) as for fixed scores. The local commands also accept a file with just the chosen player. One filename can be `-` for standard input. Each supplied channel is validated, including those with discarded outputs. The test preserves the entire two-qubit endpoint channel and only the one-qubit marginals used on 01 and 10.

## Choose the local condition

Specify `--player alice` or `--player bob`. The flag `--wires 1`, `2`, `12` or `none` selects output positions, as counted from the left. For Bob, wire 1 is tested at 10. The default is both. In every case the four original bits must commute in some common realization.

On a selected wire compare the other endpoint bit with its conjugate by the mixed bit flip. The angle condition allows $\cos(2\theta)$ in $[-1,h]\cup\{1\}$. Use `--cut` for a rational $h$ between $-1$ and 1. The default $1/8$ means squared principal cosines at most $9/16$ or exactly one. Without a selected wire, only the joint measurement of the original bits is tested.

* `pair` and `test` use exact short tests. They check sharp effects, a polynomial in two reflections, and qubit compressions in several Pauli bases. `unknown` is possible.
* `search` produces rational lower and upper bounds on visibility. Only the proposal uses floating point. Use `--json` to save or pipe an independently checkable report.
* `verify` checks the report against the supplied channels, player and cutoffs. The certificate contains a feasible point and, when the trivial upper bound one is improved, a list of integer matrices giving positive multipliers. If the direct test proves feasibility, a report can use the string `direct` instead. The verifier then repeats that proof on the channels. A nonzero process exit signals invalid data or a failed computation.
* `budget` checks the **universal** tradeoff between changes to the endpoint and mixed channels. It needs no input file.

## Measure how much noise is needed

Visibility is the largest $\lambda$ for which replacing each local channel by $\lambda$ times itself plus $1-\lambda$ times the constant maximally mixed output permits a realization. This is a property of the channels. It is distinct from their probability of winning.

```sh
python3 -IB checks/dilation search checks/dilation/plane.json --player alice --wires 1 --json |
  python3 -IB checks/dilation verify checks/dilation/plane.json - --player alice --wires 1
```

A verified lower bound of one proves feasibility. An upper bound below one proves failure. The search can return an interval reaching one without settling exact feasibility. In particular, rounding a point near a singular boundary may leave a small interval. The program includes any decisive direct test in the verdict. The numerical search is a proposal method and may fail to produce a useful bound. For a dense $n$-dimensional instance there are $O(n^2)$ variables. The optional Newton search uses $O(n^4)$ memory. Use the direct tests first for large inputs.

To run the optional search regression on 28 real and complex local problems, use `python3 -B checks/dilation/search_trials.py` with NumPy. The matrices come from a fixed seed. The regression records the widest verified interval and checks for disagreement with a decisive direct test.

The two examples include both sides of the proof, so no optimizer is needed to check the following bounds.

| Local data | Selected wires | Exact visibility | Checked enclosure |
| --- | --- | --- | --- |
| [Plane](plane.json) · [proof](plane-bounds.json) | 1 | $\sqrt{(1+\sqrt{14}/4)/(1+\sqrt{14}/5+3\sqrt2/20)}$ | 0.9935908702 to 0.9935908987 |
| [Hadamard](incompatible.json) · [proof](incompatible-bounds.json) | none | $2/3$ | 0.6666666597 to 0.6666666750 |

```sh
python3 -IB checks/dilation verify checks/dilation/incompatible.json checks/dilation/incompatible-bounds.json --player alice --wires none
python3 -IB checks/dilation/example_replay.py
python3 -B checks/dilation/test_dilation.py
```

The first example has jointly measurable computational outcomes. Its off-diagonal channel entry prevents the angle restriction. The second already fails joint measurability of its sharp bits.

## Trade changes between the two channels

Assume the original bits admit a commuting realization and the input dimension is at least two. We use the full diamond norm for changes. For endpoint budget $\epsilon$ and mixed budget $\zeta$, one has a guarantee for **every** such input triple precisely when
$$
\arccos(1-\epsilon)+\arccos(1-\zeta)\ \ge\ \tfrac14\arccos h.
$$

```sh
python3 -IB checks/dilation budget --endpoint 0 --trial 0.065
python3 -IB checks/dilation budget --equal --trial 0.01627
```

With the endpoint fixed, 0.065 suffices at the cloning cutoff. With equal budgets, 0.01627 falls just short. The exact common threshold is $1-\sqrt{(1+\sqrt{7/8})/2}$. Use `--endpoint 1/100` to try an intermediate budget. The decimal enclosure is rounded outward. The trial uses rational comparisons with the signs checked before squaring. A one-dimensional input only prepares states and needs no perturbation.

## How verification works

1. [model.py](model.py) eliminates six of the sixteen joint effects using the readout marginals. Two common parts and three overlapping Gram matrices encode each selected angle restriction. A complex Hermitian matrix is checked using its real symmetric representation.
2. [interior.py](interior.py) uses a log-determinant barrier to propose a point and square roots of dual multipliers. It moves rounded candidates toward a known feasible white output when necessary.
3. [proof.py](proof.py) checks the affine matrices by fraction-free Schur complements. The upper bound uses integer Gram factors. Every residual coefficient is charged twice its absolute value because each free coordinate has magnitude at most two.
4. [example_replay.py](example_replay.py) is a second implementation for the two supplied examples. It builds their matrices from the qubit formulas, checks characteristic coefficients, recovers the dual functional by evaluating coordinate directions and checks that both analytic values lie in the certified intervals. The equality proofs are in the paper. It imports no code from the search or first verifier.
5. [sharp.py](sharp.py) and [geometry.py](geometry.py) implement the direct tests and the exact tradeoff. The regression tests include singular matrices, complex input phases, both angular endpoints and corrupted certificates.

The compatible bit formulation is due to [Zhang and Cui](https://github.com/DelicateNorman/pc-90170/blob/a8270b36443f5cba2f67632bb81d498561dabe1e/proof.md). See [the angle theorem](../../paper/readouts.pdf) and the [prior work and credits](../../PRIOR.md) for the cloning benchmark.
