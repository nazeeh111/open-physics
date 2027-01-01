# Can seven qubits protect one qutrit?

**Open · 1 January 2027**

The maximum protected dimension is two or three. This investigation found neither a three-dimensional code nor an obstruction for every complex subspace. The current methods have plateaued. The case for stopping comes from explicit limits on those methods.

[Measurement theorem](measurements/measurements.pdf#page=2) · [Limits of the subspace test](flags/flags.pdf#page=4) · [Try an exact span](flags/checks/README.md) · [All results](README.md) · [Verification](VERIFICATION.md)

## The decision still needed

Find three orthonormal columns in 128 complex dimensions such that, for every one of the 21 single-site Paulis and 189 two-site Paulis, the three diagonal expectations agree and the off-diagonal transitions vanish. Equivalently, for an isometry $V$ require

$$
 V^\dagger E V= \frac{\operatorname{tr}(V^\dagger E V)}{3} I_3.
$$

The means may be nonzero. A negative proof must treat all complex three-planes. Changing logical basis, permuting sites and separately rotating qubits preserve the equations. Averaging a necessary inequality does not make an encoder symmetric.

## What survived scrutiny

| Scope | Result | Consequence |
| --- | --- | --- |
| All encoders | The [single-error Gram matrix](axes/README.md) has spectrum strictly between 0.1 and 1.87. | The 66 images under identity and single-qubit errors are independent. Rank degeneracy was included and excluded by proof. Zero error means do not follow. |
| All encoders | In [every locally rotated stabilizer measurement](measurements/README.md), at least half the probability of the normalized code projector belongs to outcomes with a repeated tested difference. | Four distinct outcomes must sum to zero in binary coordinates with probability at least $1/15360$ each. This last quartet need not be the witness for the half-probability bound. |
| A specified search region | A pair solution and its spin reversal [span six dimensions](spaces/README.md). [Three cuts](flags/README.md) can identify this six-space inside a larger one. | An entire continuum of complex encoders can sometimes be eliminated exactly, including candidates with no specified stabilizer structure. |
| Removing one equation | Omitting **any** one of the 210 tests [permits four columns](extension/README.md). | A proof in the original variables that ignores a test cannot establish impossibility. In the [worked three-column example](flags/flags.pdf#page=6), the sole failure interchanges two logical basis vectors. |

## Why the existing approaches stop

1. **Measurements lose information.** A [Haar argument](measurements/measurements.pdf#page=7) gives noncodes satisfying both new probability bounds simultaneously in every allowed basis. A proof needs more than those inequalities.
2. **A single plane is too little structure.** In the full space the kernel of the 190 alternating forms has dimension 7,938. For each binary word, pairing it with words one to four flips away supplies 98 directions. After any three cuts at least 95 remain. Their powers [survive the tensor test at every degree](flags/flags.pdf#page=4), even with all the optional single-site equations. Together the surviving tensors still use the whole physical space.
3. **Degree eight already has counter-witnesses.** Exact moment functionals rule out the specified degree-eight sum-of-squares contradictions for the [unrestricted equations](paper/degree8.tex) and even a [strengthened pure system](paper/pure8.tex). These functionals specify truncated moments. They supply no encoder. Higher degrees or genuinely additional equations remain possible.

**Numerical evidence.** The [saved unrestricted search](search/README.md) used 24 starts and four stages each. Re-evaluating all 210 compressions of the best saved frame gives total squared trace-free Frobenius defect about 1.10424. This is a failed candidate. It gives no positive lower bound on the global minimum. No conjecture about that minimum is needed for the proofs.

## When to reopen

The missing step is to force or exclude **one common logical triple**, together with its spin partners, behind the eight traceless directions in [equation (1.3)](flags/flags.pdf#page=2). Individual decomposable bivectors do not enforce that compatibility. A useful new idea would couple several such directions and eliminate the explicit 98-dimensional examples while retaining every code. Another route would give a justified covering by tractable spans or an exact candidate. A stronger relaxation should first separate the existing rational moment witnesses.

For a candidate with Gaussian-integer numerators, use the [independent 210-test checker](checks/README.md#checking-a-proposed-encoder). For proposed exact spans use the [solver and separate verifier](flags/checks/README.md). Preserve other algebraic amplitudes in their exact field. A small floating-point residual is a lead only.

## External status and credit

The question matches [QIQCOP op_4765bc6f2ac91d46](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) and [Physics Commons PC-90147](https://github.com/OpenRSI-Foundation/physics-commons/issues/1803) by statement. [Steane](https://arxiv.org/abs/quant-ph/9601029) supplies the two-dimensional code. [Anglès Munné and Huber, Table 1](https://arxiv.org/pdf/2603.19901#page=10) leave dimension three open. [Chuang and collaborators, Corollary 3](https://arxiv.org/pdf/0803.3232#page=9) exclude codeword-stabilized codes. [Cao and collaborators](https://arxiv.org/pdf/2204.03560#page=11) report a numerical search. The [new public verifier](https://github.com/OpenRSI-Foundation/physics-commons/issues/17883) checks supplied columns. See [prior work](PRIOR.md) for the contributions of Qian, Zhang and Cui and the source comparisons.

Nazeeh Abdul-Hadi directed the project. OpenAI Codex assisted with proofs, implementation, separate checking passes and exposition. [Lean coverage](lean/README.md) is partial. The mathematical arguments and finite computations are available for scrutiny. No external peer review is claimed.
