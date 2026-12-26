# Independent Lean verification of two regions

The [preprint](../paper/cover.pdf) gives a computer-assisted proof for all ranks. This branch records an independent Lean 4 development of the fair-readout cases, the supporting region, and part of the binary testing argument. The unrestricted sign remains **conditional in Lean**. The work here and the [spectral development](https://github.com/nazeeh111/open-physics/tree/29b4336ba78bb094dbc9aa0221a507b010f3127f/problems/cqc-2x3/lean) share earlier results and several matrix modules. They are alternatives for the overlapping arguments. Build them in separate checkouts.

## Statements

Write $G_2$ for quantum mutual information less the sum of the two measured mutual informations, all in bits. The matrices, partial traces and Born probabilities are defined in [CoverState](CQC/CoverState.lean). The two settings are arbitrary pairs of complex unitary frames. Set $x\le z$ equal to the ordered absolute values of the two qubit outcome biases. For the corresponding conditional-mean variances $a^2,b^2$, put $V=z^2a^2+x^2b^2$.

* [AxisAcceptance](AxisAcceptance.lean) applies the results to an explicit positive semidefinite complex matrix of trace one. If either qubit readout is fair then $G_2\ge0$. Only the qubit bases need be mutually unbiased for this sign. With both pairs unbiased, equality holds precisely for a product of marginals or an exact record in one setting. The statement expands the record into a matrix equation. The proof uses the equality condition for reading a quantum ensemble and a two-sided factorization of the conditional states.
* [PlaneAcceptance](PlaneAcceptance.lean) checks the exact type of the original supporting-plane obligation and applies it at the verified corner $(0.64467174,0.66)$. In particular the sign holds for $x\ge 0.65$ and $z\ge0.66$. More generally, [plane_quantitative](CQC/CoverPlanePhysical.lean) proves $(\log 2)G_2\ge10^{-14} V$ above every verified displaced corner. This theorem allows every joint rank and arbitrary qutrit frames. Under both unbiasedness conditions the gap is strict off products there. Unoccupied outcomes have zero mass. A saturated mean is treated by [CoverRim](CQC/CoverRim.lean).
* The scalar argument in [CoverSupport](CQC/CoverSupport.lean) excludes a pole by an explicit inward competitor and excludes other points on the circle by an interior mean-value argument. A first-slope level curve and the radial curvature bound imply uniqueness of an ordered interior contact. Equal means follow by continuity. [CoverUniformPlane](CQC/CoverUniformPlane.lean) differentiates the affine tangent on a short segment, and [CoverSpread](CQC/CoverSpread.lean) reflects and sums the resulting estimate. [CoverPlanarGap](CQC/CoverPlanarGap.lean) links this calculation to the complex matrix inequality through the spectral entropy of the actual conditional qubits.
* [PencilAcceptance](PencilAcceptance.lean) checks a separate derivation using joint measurability and Fubini. The positive index of a Hermitian pencil is computed by compression to the strictly positive subspace. The two iterated integrals give the trace test and the spectral integrals for the quadratic and logarithmic weights. These statements **assume integrability in the spectral order**. They do not prove the remaining physical loss estimate. This argument is independent of the sign and equality results above.

## Remaining work

[CoverRegions](CQC/CoverRegions.lean) supplies the fourth field of the earlier four-field reduction. Its structure `CQC.Cover.Application.Remaining` contains the three other estimates for positive definite states. The small square requires $G\ge V/4000$, the cap $G\ge V/500$, and the listed rectangles $G\ge V/400000000$, where $G=(\log 2)G_2$. [The original guide](Cover.md) describes the precise domains. The theorem `from_remaining` maps these hypotheses to the full sign and the equality classification at every rank. The finite Gram and disk certificates in the paper have not been imported as Lean proofs by this branch.

## Reproduction

Use the pinned Lean 4.19.0 and Mathlib revision. From this directory run

```sh
set -eu
lake build CQC.CoverRegions CQC.CoverSymmetric
for section in Axis Plane Pencil
do
  name=$(printf '%s' "$section" | tr '[:upper:]' '[:lower:]')
  lake env lean -DwarningAsError=true "${section}Acceptance.lean" > "${name}-check.txt"
  cmp "${name}-axioms.txt" "${name}-check.txt"
done
```

The three applications print 4, 6 and 11 transitive axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` occur. In particular the corner is selected with kernel reduction. No native decision procedure or axiom is used for the numerical tests.

## Provenance

This is a companion to Nazeeh Abdul-Hadi's CQC research project. The formal proofs were developed with Codex. The two resumed sessions shared matrix infrastructure and used separate proofs of the fair cases and of support. The companion spectral branch uses discrete thresholds for the testing representation. The present proof of the two iterated-integral identities uses one-sided stability of finite spectral counts. The companion branch and the earlier [paper and its credits](../paper/cover.pdf) should be consulted for the common results and the full mathematical argument.
