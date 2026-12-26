import CQC.MatrixCenter
import CQC.TestSharp

/-! The finite decision examples test threshold ties, a zero mode and
the degenerate scalar integral. The matrix examples check types with
a general finite memory and with the concrete six-dimensional system. -/
noncomputable section
namespace CQC.Testing.Audit
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch
open scoped Matrix ComplexOrder

example : mark (1/3) 1 3 = 0 ∧ mark (1/3) 1 2 = 1 ∧ mark (1/3) 0 0 = 0 := by
  norm_num [mark]

example : Testing.count (fun i : Fin 3 => if i = 0 then -1 else if i = 1 then 0 else 1) = 1 := by
  have h0 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  rw [Testing.count,Fin.sum_univ_three]
  norm_num [h0,h1]

example : (∫ s in Set.Ioi (0:ℝ), pairKernel 2 2 s) = 1/2 := by
  rw [(pair_integral (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 2)).2]
  norm_num [Fisher.logMean]

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : Frame ι) (P T : Mat ι) (hp : P.PosDef) (ht : T.PosDef) :
    quadratic (P+T) (P-T) - (∑ i, (observed D (P-T) i)^2/observed D (P+T) i) ≤
      2*Real.log 2 * (vonNeumann (P+T) - vonNeumann P - vonNeumann T -
        Entropy.bits (observed D (P+T)) + Entropy.bits (observed D P) + Entropy.bits (observed D T)) :=
  readout_loss D hp ht

example (Q R : Setting) (M : Mat AB) (hp : unbiased Q.first R.first) (hi : Interior M) :
    2/3*skew (redB M) (qroot (redB M)) (centeredScore R M) -
    107/500*Cover.Boundary.variance (bornTable Q M) ≤ 2*Real.log 2 * defect Q R M :=
  cheap hp hi

example (Q R : Setting) (M : Mat AB) (hp : unbiased Q.first R.first) (hi : Interior M) :
    labelCost R M + 79/100*phaseRemainder Q R M +
      correctedGap (79/100) Q.first R.first Q.second M ≤ 2*Real.log 2 * defect Q R M :=
  information_estimate hp ⟨hi.1.posSemidef,hi.2.1⟩ hi.1

end CQC.Testing.Audit

#print axioms CQC.Testing.inertia
#print axioms CQC.Testing.representation
#print axioms CQC.Testing.block_loss
#print axioms CQC.Testing.measured_loss
#print axioms CQC.Testing.quadratic_eq
#print axioms CQC.Cover.Physical.measured_label_loss
#print axioms CQC.Cover.Physical.Bloch.phase_loss
#print axioms CQC.Cover.Physical.Bloch.decomposition
#print axioms CQC.Cover.Physical.Bloch.information_cost
#print axioms CQC.Cover.Physical.Bloch.information_estimate
#print axioms CQC.Cover.Plane.Fixed.threshold
#print axioms CQC.Cover.Plane.Fixed.fixed_support
#print axioms CQC.Cover.Physical.Bloch.cheap
