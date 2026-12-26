import CQC.SmallPhase

/-! Averaging the imaginary gain term. The three column means lie
in the open interval, so the optimizing trial has finite cost. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem avg_three {f : B → ℝ → ℝ} {a : B → ℝ} (h : ∀ i, Avg (f i) (a i)) :
    Avg (fun r => ∑ i, f i r) (∑ i, a i) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def imValue (Q R : Setting) (M : Mat AB) (r : ℝ) :=
  (∑ j, weights Q.second M j *
    (other Q.first R.first Q.second M j^2/(1+r*scores R.first Q.second M j))) -
    (trace (signal Q R M)).im^2/(1+r*mean (bornTable R M))

theorem im_mean {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    Avg (imValue Q R M) (hiddenCost Q.first R.first Q.second M) := by
  have hz : mean (bornTable R M)^2 < 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (mean_open hp hi)
  have hv (j : B) : scores R.first Q.second M j ^ 2 < 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (open_column hp Q.second hi.1 j)
  have hh := avg_three (fun j => (recip_total (hv j)
    (other Q.first R.first Q.second M j^2)).smul (weights Q.second M j))
  apply (hh.sub (recip_total hz ((trace (signal Q R M)).im^2))).replace (fun _ => rfl)
  simp only [hiddenCost,slope_abs,mean_form,(signal_components hp hi.1.posSemidef).2]

end CQC.Cover.Physical.Bloch
