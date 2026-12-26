import CQC.MatrixCenter

/-! Scalar functions of the actual centered readouts. The centering
is by the signed mean. The identities with the retained measurement
also apply to empty columns. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def center (Q : Setting) (M : Mat AB) (j : B) :=
  scores Q.first Q.second M j - mean (bornTable Q M)

def mapped (Q : Setting) (M : Mat AB) (p : ℝ → ℝ) :=
  likelihood Q.second (fun j => p (center Q M j))

def residual (Q : Setting) (M : Mat AB) :=
  imbalance Q.first M - mean (bornTable Q M) • redB M

theorem mapped_id (Q : Setting) (M : Mat AB) : mapped Q M id = centeredScore Q M := by
  apply coordinates_injective Q.second
  rw [mapped,likelihood,coordinates_inFrame,centeredScore]
  have e (Y : Frame B) (N : Mat B) (z : ℝ) :
      coordinates Y (N-z • 1) = coordinates Y N - z • 1 := by
    rw [coordinates,coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,isometry]
  rw [e,readScore,likelihood,coordinates_inFrame]
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [diagR,center,score_column,Complex.real_smul]
  simp [diagR,diagonal_apply,Matrix.one_apply,h]

theorem mapped_product (Q : Setting) (M : Mat AB) (p q : ℝ → ℝ) :
    mapped Q M p * mapped Q M q = mapped Q M (fun x => p x*q x) := by
  apply coordinates_injective Q.second
  simp only [coordinates_mul,mapped,likelihood,coordinates_inFrame,diagR,
    diagonal_mul_diagonal,Complex.ofReal_mul]

theorem mapped_mean (Q : Setting) (M : Mat AB) (p : ℝ → ℝ) :
    expect (redB M) (mapped Q M p) = ∑ j, weights Q.second M j * p (center Q M j) := by
  rw [mapped,likelihood_expectation,weights_readout]

theorem signal_sample (X : Frame A) (Y : Frame B) {M : Mat AB} (hm : M.PosSemidef) (j : B) :
    observed Y (imbalance X M) j = weights Y M j * scores X Y M j := by
  have e : observed Y (imbalance X M) j =
      observed Y (condB X M 0) j - observed Y (condB X M 1) j := by
    simp only [imbalance,observed,coordinates,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.sub_apply,Complex.sub_re]
  have h (i : A) : observed Y (condB X M i) = bornTable ⟨X,Y⟩ M i := condB_table ⟨X,Y⟩ M i
  have k : observed X (condA Y M j) = Function.swap (bornTable ⟨X,Y⟩ M) j :=
    condA_table ⟨X,Y⟩ M j
  rw [e,h,h,weights,scores,weighted_pol _ (condA_psd Y hm j),pol,k]

theorem imbalance_mean (Q : Setting) {M : Mat AB} (hs : State M) :
    (trace (imbalance Q.first M)).re = mean (bornTable Q M) := by
  rw [← observed_total Q.second, mean_form]
  simp_rw [signal_sample _ _ hs.1]
  exact pol_sum _ _ hs

theorem residual_sample (R : Setting) (Y : Frame B) {M : Mat AB} (hs : State M) (j : B) :
    observed Y (residual R M) j =
    weights Y M j * (scores R.first Y M j - mean (bornTable R M)) := by
  have e : observed Y (residual R M) j =
      observed Y (imbalance R.first M) j - mean (bornTable R M)*observed Y (redB M) j := by
    simp only [residual,observed,coordinates,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,Complex.sub_re,Complex.smul_re,smul_eq_mul]
  rw [e,signal_sample _ _ hs.1,← weights_readout]
  ring

theorem residual_mapped (Q R : Setting) {M : Mat AB} (hs : State M) (p : ℝ → ℝ) :
    expect (residual R M) (mapped Q M p) =
      ∑ j, weights Q.second M j * (scores R.first Q.second M j - mean (bornTable R M)) *
        p (center Q M j) := by
  rw [mapped,likelihood_expectation]
  simp_rw [residual_sample R Q.second hs]

theorem residual_self (Q : Setting) {M : Mat AB} (hs : State M) (p : ℝ → ℝ) :
    expect (residual Q M) (mapped Q M p) =
      expect (redB M) (centeredScore Q M * mapped Q M p) := by
  rw [residual_mapped _ _ hs,← mapped_id,mapped_product,mapped_mean]
  simp only [center,id_eq,mul_assoc]

theorem coordinate_gap (Q : Setting) {M : Mat AB} (hs : State M) (Z : Frame A) :
    ∑ j, weights Q.second M j * (scores Z Q.second M j - pol Z (redA M)) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,pol_sum _ _ hs,← Finset.sum_mul,weights_sum _ hs,
    one_mul,sub_self]

theorem open_column {X Z : Frame A} (hp : unbiased X Z) (Y : Frame B) {M : Mat AB}
    (hm : M.PosDef) (j : B) : scores X Y M j ^ 2 + scores Z Y M j ^ 2 < 1 := by
  let N := condA Y M j
  have h : N.PosDef := slab_pd colsAB (basisPair ⟨1,Y⟩) hm j
  obtain ⟨U,d,he,_⟩ := state_spectrum h.posSemidef
  have h1 := spectral_length hp h.posSemidef he
  have h2 : mass N = d 0 + d 1 := by rw [mass_eq U,observed_spectrum he]
  have h3 : pol X N ^ 2 + pol Z N ^ 2 < mass N ^ 2 := by
    rw [h2]
    linarith only [h1,sq_nonneg (side X Z N),mul_pos (strict_spectrum h he 0)
      (strict_spectrum h he 1)]
  change (pol X N/mass N)^2 + (pol Z N/mass N)^2 < 1
  rw [div_pow,div_pow,← add_div,div_lt_one (sq_pos_of_pos (mass_pos h))]
  exact h3

end CQC.Cover.Physical.Bloch
