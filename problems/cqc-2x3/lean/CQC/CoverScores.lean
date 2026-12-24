import CQC.CoverSimultaneous
import CQC.CoverProduct

/-! A change of eigenbasis within an equal-score subspace preserves
the information of the record. The proof uses identities for x log x
which extend to zero without any choice of a conditional distribution. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker

def signAt (i : A) : ℝ := if i = 0 then 1 else -1

def law (x : ℝ) (i : A) := (1 + signAt i * x) / 2

def recordTable (p d : B → ℝ) : Boundary.Table := fun i j => p j * law (d j) i

theorem law_total (x : ℝ) : ∑ i, law x i = 1 := by
  simp [Fin.sum_univ_two,law,signAt]
  ring

theorem trace_of_record (p d : B → ℝ) : secondMarg (recordTable p d) = p := by
  ext j
  show ∑ i, p j * law (d j) i = p j
  rw [← mul_sum, law_total, mul_one]

theorem multiply_log (x y : ℝ) :
    x * y * Real.log (x*y) = y * (x * Real.log x) + x * (y * Real.log y) := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  rw [Real.log_mul a b]
  ring

theorem record_entropy (p d : B → ℝ) :
    ∑ i, entropy (recordTable p d i) =
      entropy p + ∑ j, p j * entropy (law (d j)) := by
  unfold entropy recordTable
  rw [sum_neg_distrib, sum_comm]
  simp only [multiply_log (p _) (law _ _), sum_add_distrib, ← sum_mul, law_total,
    one_mul, mul_neg, sum_neg_distrib, ← Finset.mul_sum, neg_add]

theorem total_record (p d : B → ℝ) :
    entropy (Function.uncurry (recordTable p d)) =
      entropy p + ∑ j, p j * entropy (law (d j)) := by
  rw [← record_entropy]
  simp only [entropy, Fintype.sum_prod_type, Function.uncurry_apply_pair, sum_neg_distrib]

theorem spectral_prob {T : Mat B} {V : Frame B} {t : B → ℝ} (h : Resolves T V t)
    (U : Frame B) (j : B) :
    ((star (U : Mat B) * T * (U : Mat B)) j j).re =
      ∑ k, Complex.normSq ((star (U : Mat B) * (V : Mat B)) j k) * t k := by
  let W := star (U : Mat B) * (V : Mat B)
  have a : star (U : Mat B) * T * (U : Mat B) = W * diagR t * star W := by
    unfold Resolves at h
    unfold W
    rw [← h, Matrix.star_mul, star_star]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Mat B), onto, one_mul,
      ← Matrix.mul_assoc (V : Mat B), onto, one_mul]
  have b (k : B) : W j k * (t k : ℂ) * star (W j k) =
      ((Complex.normSq (W j k) * t k : ℝ) : ℂ) := by
    rw [mul_right_comm, Complex.ofReal_mul]
    exact congrArg (· * (t k : ℂ)) (Complex.mul_conj _)
  rw [a, Matrix.mul_apply]
  simp only [diagR, mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, b,
    Complex.re_sum, Complex.ofReal_re]
  rfl

theorem frame_column_sum (U V : Frame B) (k : B) :
    ∑ j, Complex.normSq ((star (U : Mat B) * (V : Mat B)) j k) = 1 := by
  let W := star (U : Mat B) * (V : Mat B)
  have h : star W * W = 1 := by
    unfold W
    rw [Matrix.star_mul, star_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Mat B), onto, one_mul, isometry]
  have e := congrArg (fun N : Mat B => N k k) h
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at e
  apply Complex.ofReal_injective
  simpa only [W, Complex.ofReal_sum, Complex.ofReal_one, star_eq_conjTranspose] using e

theorem match_record_entropy {T : Mat B} {U V : Frame B} {t e d : B → ℝ}
    (h : Resolves T V t)
    (hd : ∀ j k, (star (U : Mat B) * (V : Mat B)) j k ≠ 0 → e j = d k) :
    ∑ j, ((star (U : Mat B) * T * (U : Mat B)) j j).re * entropy (law (e j)) =
      ∑ k, t k * entropy (law (d k)) := by
  let W := star (U : Mat B) * (V : Mat B)
  have a (j k : B) : Complex.normSq (W j k) * t k * entropy (law (e j)) =
      Complex.normSq (W j k) * (t k * entropy (law (d k))) := by
    by_cases h0 : W j k = 0
    · rw [h0, map_zero, zero_mul, zero_mul, zero_mul]
    · rw [hd j k h0, mul_assoc]
  simp_rw [spectral_prob h, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ j, Complex.normSq (W j k) * (t k * entropy (law (d k))) :=
      sum_congr rfl fun j _ => a j k
    _ = _ := by rw [← sum_mul, show ∑ j, Complex.normSq (W j k) = 1 from
      frame_column_sum U V k, one_mul]

end CQC.Cover.Physical
