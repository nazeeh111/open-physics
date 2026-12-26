import CQC.CoverPauli
import CQC.CoverConditionalScores

/-! Spectral radius of a conditional qubit state. The coordinates are
normalized only after deriving homogeneous formulas, including zero mass. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

def mass (S : Mat A) := (trace S).re
def meanOf (S X : Mat A) := component S X / mass S
def radiusSq (U V : Frame A) (S : Mat A) :=
  meanOf S (axis U)^2 + meanOf S (axis V)^2 + meanOf S (normalAxis U V)^2

theorem mass_nonneg {S : Mat A} (hs : S.PosSemidef) : 0 ≤ mass S := by
  rw [mass,← observed_total 1]
  exact sum_nonneg (fun i _ => observed_nonneg _ hs i)

theorem eigen_pair {U V : Frame A} (hp : unbiased U V) {S : Mat A}
    (hs : S.PosSemidef) {D : Frame A} {l : A → ℝ} (hd : Resolves S D l) :
    mass S = l 0 + l 1 ∧
      (component S (axis U))^2 + (component S (axis V))^2 +
        (component S (normalAxis U V))^2 = (l 0 - l 1)^2 := by
  have he : mass S = l 0 + l 1 := by
    rw [mass,← observed_total D,observed_spectrum hd,Fin.sum_univ_two]
  have hs₂ : (trace (S*S)).re = l 0^2 + l 1^2 := by
    rw [← total_coordinates D,coordinates_mul,show coordinates D S = _ from hd]
    simp only [trace,diag_apply,diagR,Fin.sum_univ_two,Matrix.diagonal_mul,diagonal_apply_eq,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pow_two]
  refine ⟨he,?_⟩
  have h := pauli_square hp hs.isHermitian
  change 2 * (trace (S*S)).re = mass S ^ 2 + _ + _ + _ at h
  rw [he,hs₂] at h
  linarith only [h]

theorem weighted_means {U V : Frame A} (hp : unbiased U V) {S : Mat A}
    (hs : S.PosSemidef) :
    mass S * meanOf S (axis U) = component S (axis U) ∧
    mass S * meanOf S (axis V) = component S (axis V) ∧
    mass S * meanOf S (normalAxis U V) = component S (normalAxis U V) := by
  by_cases hm : mass S = 0
  · obtain ⟨D,l,hd,hl⟩ := state_spectrum hs
    obtain ⟨e,h⟩ := eigen_pair hp hs hd
    have he : l 0 - l 1 = 0 := by linarith only [hm,e,hl 0,hl 1]
    rw [he,zero_pow (by decide : 2 ≠ 0)] at h
    simp only [hm,zero_mul]
    have h1 := sq_nonneg (component S (axis U))
    have h2 := sq_nonneg (component S (axis V))
    have h3 := sq_nonneg (component S (normalAxis U V))
    refine ⟨?_,?_,?_⟩ <;> symm <;> rw [← sq_eq_zero_iff] <;> linarith only [h,h1,h2,h3]
  simp [meanOf,mul_div_cancel₀ _ hm]

theorem squared_radius {U V : Frame A} (hp : unbiased U V) {S : Mat A}
    (hs : S.PosSemidef) {D : Frame A} {l : A → ℝ} (hd : Resolves S D l) :
    radiusSq U V S = ((l 0 - l 1) / mass S)^2 := by
  simp only [radiusSq,meanOf,div_pow,← add_div,(eigen_pair hp hs hd).2]

theorem radius_range {U V : Frame A} (hp : unbiased U V) {S : Mat A}
    (hs : S.PosSemidef) : radiusSq U V S ≤ 1 := by
  obtain ⟨D,l,hd,hl⟩ := state_spectrum hs
  rw [squared_radius hp hs hd]
  by_cases h : mass S = 0
  · norm_num [h]
  rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero h),one_mul,(eigen_pair hp hs hd).1]
  nlinarith only [mul_nonneg (hl 0) (hl 1)]

theorem components_total (X : Mat A) (V : Frame B) (M : Mat AB) :
    ∑ j, component (condA V M j) X = component (redA M) X := by
  simp only [component,← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,condA_total]

theorem component_axis (S : Mat A) (U : Frame A) :
    component S (axis U) = observed U S 0 - observed U S 1 := by
  have h := trace_move S (U : Mat A) signs
  unfold component axis observed coordinates
  rw [← h,trace,Fin.sum_univ_two]
  simp [signs,sub_eq_add_neg]

theorem apply_means {U V : Frame A} (hp : unbiased U V) {M : Mat AB}
    (hs : State M) (R : Frame B) :
    ∑ j, mass (condA R M j) = 1 ∧
    ∑ j, mass (condA R M j) * meanOf (condA R M j) (axis U) = component (redA M) (axis U) ∧
    ∑ j, mass (condA R M j) * meanOf (condA R M j) (axis V) = component (redA M) (axis V) ∧
    ∑ j, mass (condA R M j) * meanOf (condA R M j) (normalAxis U V) =
      component (redA M) (normalAxis U V) := by
  have h (j : B) := weighted_means hp (condA_psd R hs.1 j)
  refine ⟨?_,?_,?_,?_⟩
  · simp only [mass,← Complex.re_sum,← Matrix.trace_sum,condA_total,redA_trace,hs.2,
      Complex.one_re]
  · simp_rw [fun j => (h j).1]
    exact components_total _ _ _
  · simp_rw [fun j => (h j).2.1]
    exact components_total _ _ _
  · simp_rw [fun j => (h j).2.2]
    exact components_total _ _ _

theorem mass_cond (Q : Setting) (M : Mat AB) (j : B) :
    mass (condA Q.second M j) = secondMarg (bornTable Q M) j := by
  rw [mass,← observed_total Q.first,condA_table]
  rfl

theorem mean_cond (Q : Setting) (M : Mat AB) (j : B) :
    meanOf (condA Q.second M j) (axis Q.first) = scoreAt (bornTable Q M) j := by
  rw [meanOf,component_axis,condA_table,mass_cond,secondMarg,Fin.sum_univ_two]
  rfl

end CQC.Cover.Physical
