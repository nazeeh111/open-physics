import CQC.TrialPrice

/-! Trial prices on a fixed diagonal algebra. Each column has an
independent complex entry. The price separates into its real and
imaginary parts with the same positive quadratic coefficient. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder ComplexConjugate

def partPrice (a b v : ℝ) := 2*a*v-b*v^2
def entryCost (W : ℂ) (b : ℝ) (v : ℂ) := partPrice W.re b v.re + partPrice W.im b v.im

theorem diagonal_signal (Y : Frame B) {H : Mat B} {q : B → ℂ}
    (h : coordinates Y H = diagonal q) (W : Mat B) :
    expect (star W) H = ∑ j, ((coordinates Y W j j).re*(q j).re +
      (coordinates Y W j j).im*(q j).im) := by
  rw [← expect_coord Y,coordinates_star,h,Testing.expect,trace,Complex.re_sum]
  simp only [diag_apply,mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,
    Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

theorem diagonal_norm (Y : Frame B) {H : Mat B} {q : B → ℂ}
    (h : coordinates Y H = diagonal q) :
    H*star H = likelihood Y (fun j => (q j).re^2+(q j).im^2) ∧
    star H*H = likelihood Y (fun j => (q j).re^2+(q j).im^2) := by
  have hc : star (diagonal q) = diagonal (fun i => conj (q i)) := by
    ext i j : 1
    by_cases he : i = j
    · subst i
      simp [Matrix.star_eq_conjTranspose]
    simp [Matrix.star_eq_conjTranspose,diagonal_apply,he,Ne.symm he]
  have ha (j : B) : q j*conj (q j) = (((q j).re^2+(q j).im^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_apply,sq,sq]
  have hb (j : B) : conj (q j)*q j = (((q j).re^2+(q j).im^2:ℝ):ℂ) := by
    rw [mul_comm,ha]
  constructor <;> apply coordinates_injective Y <;>
    rw [coordinates_mul,coordinates_star,h,hc,diagonal_mul_diagonal,likelihood,coordinates_inFrame,
      diagR]
  · exact congrArg diagonal (funext ha)
  exact congrArg diagonal (funext hb)

theorem diagonal_trial (Q R : Setting) (M : Mat AB) {H : Mat B} {q : B → ℂ}
    (h : coordinates Q.second H = diagonal q) (t : ℝ) :
    trialPrice Q R M H t =
    ∑ j, entryCost (coordinates Q.second (signal Q R M) j j)
      (observed Q.second (redB M) j + parameter t*observed Q.second (imbalance R.first M) j)
      (q j) := by
  obtain ⟨a,b⟩ := diagonal_norm _ h
  rw [trialPrice,diagonal_signal _ h,a,b,sub_sub,interpolate,likelihood_expectation,
    likelihood_expectation,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold entryCost partPrice
  ring

end CQC.Cover.Physical.Bloch
