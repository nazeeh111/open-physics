import CQC.OrbitBall
import CQC.CoverScores

/-! The classical information of the actual outcome table, including
zero priors and effects. The entropy convention is x log x = 0 at zero. -/
noncomputable section
namespace CQC.Orbit
open Finset CQC.Entropy CQC.Cover.Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000

variable {ι J E : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {w : ι → ℝ} {n : ι → E} {d : ℝ} {p : J → ℝ} {r : J → E}

def probabilities (w : ι → ℝ) (n : ι → E) (x : E) (i : ι) := w i * factor n x i

def joint (w : ι → ℝ) (n : ι → E) (p : J → ℝ) (r : J → E) (j : J) (i : ι) :=
  p j * probabilities w n (r j) i

theorem Measurement.normalized (m : Measurement w n d) (x : E) :
    ∑ i, probabilities w n x i = 1 := by
  have h := m.mean x
  unfold avg at h
  simp only [probabilities,factor,mul_add,mul_one,sum_add_distrib,m.total,h,add_zero]

theorem Measurement.valid (m : Measurement w n d) {x : E} (hx : ‖x‖ ≤ 1) (i : ι) :
    0 ≤ probabilities w n x i := by
  have e := (abs_real_inner_le_norm (n i) x).trans
    (mul_le_one₀ (m.ball i) (norm_nonneg _) hx)
  apply mul_nonneg (m.weights i)
  unfold factor
  linarith only [(abs_le.mp e).1]

omit [Fintype ι] in
theorem mixture (n : ι → E) (ht : ∑ j, p j = 1) (r : J → E) (i : ι) :
    factor n (∑ j, p j • r j) i = ∑ j, p j * factor n (r j) i := by
  simp only [factor, inner_sum,real_inner_smul_right,mul_add,mul_one,sum_add_distrib,ht]

omit [Fintype J] in
theorem Measurement.rows (m : Measurement w n d) (p : J → ℝ) (r : J → E) :
    firstMarg (joint w n p r) = p := by
  funext j
  rw [firstMarg]
  simp only [joint, ← mul_sum, m.normalized, mul_one]

omit [Fintype ι] in
theorem columns (w : ι → ℝ) (n : ι → E) (ht : ∑ j, p j = 1) (r : J → E) :
    secondMarg (joint w n p r) = probabilities w n (∑ j, p j • r j) := by
  funext i
  rw [secondMarg,probabilities,mixture n ht,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold joint probabilities
  ring

theorem Measurement.table_entropy (m : Measurement w n d) (p : J → ℝ) (r : J → E) :
    ∑ j, entropy (joint w n p r j) =
      entropy p + ∑ j, p j * entropy (probabilities w n (r j)) := by
  unfold entropy
  rw [← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [joint, multiply_log (p j) (probabilities w n (r j) _),sum_add_distrib,← sum_mul,
    m.normalized,one_mul,← mul_sum]
  ring

def linearTerm (w : ι → ℝ) (n : ι → E) (x : E) :=
  ∑ i, factor n x i * (w i * Real.log (w i))

theorem single_entropy (w : ι → ℝ) (n : ι → E) (x : E) :
    entropy (probabilities w n x) = -(linearTerm w n x + output w n x) := by
  unfold entropy probabilities linearTerm output avg
  simp only [multiply_log, sum_add_distrib]

theorem linear_avg (w : ι → ℝ) (n : ι → E) (ht : ∑ j, p j = 1) (r : J → E) :
    avg p (fun j => linearTerm w n (r j)) = linearTerm w n (∑ j, p j • r j) := by
  unfold avg linearTerm
  simp only [mixture n ht, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem Measurement.information (m : Measurement w n d) (ht : ∑ j, p j = 1) (r : J → E) :
    CQC.Entropy.information (joint w n p r) =
      avg p (fun j => output w n (r j)) - output w n (∑ j, p j • r j) := by
  rw [CQC.Entropy.information,m.rows,columns w n ht,m.table_entropy]
  simp only [single_entropy,mul_neg,mul_add,sum_neg_distrib,sum_add_distrib]
  have h := linear_avg w n ht r
  unfold avg at h ⊢
  rw [h]
  ring

end CQC.Orbit
#print axioms CQC.Orbit.Measurement.normalized
#print axioms CQC.Orbit.Measurement.valid
#print axioms CQC.Orbit.mixture
#print axioms CQC.Orbit.Measurement.rows
#print axioms CQC.Orbit.columns
#print axioms CQC.Orbit.Measurement.table_entropy
#print axioms CQC.Orbit.single_entropy
#print axioms CQC.Orbit.linear_avg
#print axioms CQC.Orbit.Measurement.information
