import CQC.SmallDiagonal

/-! The imaginary part of a diagonal trial can be optimized without
altering its real part. We integrate the resulting finite sum later. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def diagPrice (Q R : Setting) (M : Mat AB) (t : ℝ) (a b : B → ℝ) :=
  trialPrice Q R M (inFrame Q.second (diagonal (fun j => (⟨a j,b j⟩ : ℂ)))) t

def imScore (Q R : Setting) (M : Mat AB) (j : B) :=
  (coordinates Q.second (signal Q R M) j j).im

def diagWeight (Q R : Setting) (M : Mat AB) (r : ℝ) (j : B) :=
  observed Q.second (redB M) j + r*observed Q.second (imbalance R.first M) j

theorem diag_split (Q R : Setting) (M : Mat AB) (t : ℝ) (a b : B → ℝ) :
    diagPrice Q R M t a b =
      (∑ j, partPrice (observed Q.second (signal Q R M) j)
        (diagWeight Q R M (parameter t) j) (a j)) +
      ∑ j, partPrice (imScore Q R M j) (diagWeight Q R M (parameter t) j) (b j) := by
  rw [diagPrice,diagonal_trial Q R M (coordinates_inFrame _ _),← sum_add_distrib]
  rfl

theorem imScore_total (Q R : Setting) (M : Mat AB) :
    ∑ j, imScore Q R M j = (trace (signal Q R M)).im := by
  rw [← trace_coordinates Q.second,trace,Complex.im_sum]
  rfl

theorem diagWeight_total (Q R : Setting) {M : Mat AB} (hs : State M) (r : ℝ) :
    ∑ j, diagWeight Q R M r j = 1+r*mean (bornTable R M) := by
  simp only [diagWeight,sum_add_distrib,← mul_sum,observed_total,imbalance_mean R hs,
    redB_trace,hs.2,Complex.one_re]

theorem im_const (Q R : Setting) {M : Mat AB} (hs : State M) (r : ℝ) :
    let y := (trace (signal Q R M)).im
    let z := mean (bornTable R M)
    (∑ j, partPrice (imScore Q R M j) (diagWeight Q R M r j) (y/(1+r*z))) =
      y^2/(1+r*z) := by
  dsimp only
  simp only [partPrice,sum_sub_distrib,← sum_mul,← mul_sum,imScore_total,diagWeight_total Q R hs]
  by_cases h : 1+r*mean (bornTable R M) = 0
  · simp [h]
  field_simp
  ring

theorem im_optimized (a b w : ℝ) :
    partPrice (a*w) (a+b*a) (w/(1+b)) = a*(w^2/(1+b)) := by
  unfold partPrice
  by_cases h : 1+b = 0
  · simp [h]
  field_simp
  ring

end CQC.Cover.Physical.Bloch
