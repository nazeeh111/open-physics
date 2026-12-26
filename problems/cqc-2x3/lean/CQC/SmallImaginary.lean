import CQC.SmallImagCost
import CQC.SmallImagMean

/-! The optimized imaginary entries provide a second lower bound
on the same residual that is tested by the odd perturbation. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def optIm (Q R : Setting) (M : Mat AB) (r : ℝ) (j : B) :=
  other R.first Q.first Q.second M j/(1+r*scores R.first Q.second M j)

theorem im_opt {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hm : M.PosSemidef) (r : ℝ) :
    (∑ j, partPrice (imScore Q R M j) (diagWeight Q R M r j) (optIm Q R M r j)) =
    ∑ j, weights Q.second M j *
      (other Q.first R.first Q.second M j^2/(1+r*scores R.first Q.second M j)) := by
  refine sum_congr rfl fun j _ => ?_
  rw [imScore,signal_im hp hm,diagWeight,← weights_readout,signal_sample _ _ hm,
    mul_left_comm r,mul_comm (weights _ _ _) (r*_),
    optIm,im_optimized,other_square hp _ hm]

theorem shifted_price (Q R : Setting) (M : Mat AB) (a : ℂ) (t : ℝ) :
    diagPrice Q R M t (fun j => center Q M j+a.re) (fun _ => a.im) =
      trialPrice Q R M (centeredScore Q M+a • 1) t := by
  unfold diagPrice
  congr 1
  apply coordinates_injective Q.second
  rw [coordinates_inFrame,diagonal_shift]
  apply congrArg diagonal
  funext i
  apply Complex.ext <;> simp

theorem im_trial {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ H : Mat B, baseValue Q R M (parameter t)+imValue Q R M (parameter t) ≤
      trialPrice Q R M H t := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have hz : mean (bornTable R M)^2 < 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt (mean_open hp hi)
  let r := parameter t
  let x := mean (bornTable Q M)
  let y := (trace (signal Q R M)).im
  let z := mean (bornTable R M)
  let a (j : B) := center Q M j + (shift x y z r).re
  have hb : diagPrice Q R M t a (fun _ => y/(1+r*z)) = baseValue Q R M r :=
    (shifted_price Q R M (shift x y z r) t).trans
      (price_normal hp hs (centered_star Q M) t (den_pos hz (parameter_mem ht)))
  have he : baseValue Q R M r+imValue Q R M r = diagPrice Q R M t a (optIm Q R M r) := by
    rw [← hb,diag_split,diag_split,im_opt hp hs.1 r,im_const Q R hs r]
    unfold imValue
    ring
  exact ⟨_,he.le⟩

theorem imaginary_gain {Q R : Setting} (hp : unbiased Q.first R.first)
    {M : Mat AB} (hi : Interior M) :
    hiddenCost Q.first R.first Q.second M ≤ rest Q R M := by
  have ha := (base_mean hp hi).add (im_mean hp hi)
  have hb := phase_trial hp hi.1 ha.1 (im_trial hp hi)
  rw [ha.2] at hb
  linarith only [hb]

end CQC.Cover.Physical.Bloch
