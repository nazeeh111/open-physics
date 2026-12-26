import CQC.TrialForm
import CQC.TrialWeights

/-! The constant and odd square averages as trace pairings.
The order of both noncommutative cross products is recorded. -/
noncomputable section
namespace CQC.Testing.Trial
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

def swing (P J L : Mat B) (r : ℝ) := P + r • J + second r • L

def evenCost (J L : Mat B) := (1/3:ℝ) • (J*J) + (4/45:ℝ) • (L*L)

def oddCost (P J L : Mat B) := (1/3:ℝ) • (P*J+J*P) + (4/45:ℝ) • (J*L+L*J)

def offset (P J L : Mat B) (z : ℝ) := (-z*d z) • P + d z • J + e z • L

theorem swing_star {P J L : Mat B} (hp : P.IsHermitian) (hj : J.IsHermitian)
    (hl : L.IsHermitian) (r : ℝ) : (swing P J L r).IsHermitian := by
  simp only [swing,IsHermitian,conjTranspose_add,conjTranspose_smul,star_trivial,
    hp.eq,hj.eq,hl.eq]

theorem swing_avg (C P J L : Mat B) :
    Avg (fun r => expect C (swing P J L r)) (expect C P) := by
  simp only [swing,exp_add,exp_scale]
  exact affinity _ _ _

theorem swing_extra (C P J L : Mat B) {z : ℝ} (hz : z^2 < 1) :
    Avg (fun r => r/(1+r*z)*expect C (swing P J L r)) (expect C (offset P J L z)) := by
  simp only [swing,offset,exp_add,exp_scale]
  exact residue hz _ _ _

theorem square_eq (C P J L : Mat B) (r : ℝ) :
    expect C (swing P J L r * swing P J L r) =
      form (expect C (P*P)) (expect C (J*J)) (expect C (L*L))
        (expect C (P*J+J*P)) (expect C (P*L+L*P)) (expect C (J*L+L*J)) r := by
  simp only [swing,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    exp_add,exp_scale,form]
  ring

theorem even_avg (C P J L : Mat B) :
    Avg (fun r => expect C (swing P J L r * swing P J L r))
      (expect C (P*P)+expect C (evenCost J L)) := by
  simp only [square_eq,evenCost,exp_add,exp_scale]
  apply (form_mean _ _ _ _ _ _).replace (fun _ => rfl)
  ring

theorem odd_avg (D P J L : Mat B) :
    Avg (fun r => r*expect D (swing P J L r * swing P J L r))
      (expect D (oddCost P J L)) := by
  simp only [square_eq,oddCost,exp_add,exp_scale]
  apply (odd_mean _ _ _ _ _ _).replace (fun _ => rfl)
  ring

end CQC.Testing.Trial
