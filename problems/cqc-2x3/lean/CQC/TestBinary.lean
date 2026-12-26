import CQC.TestReadout
import CQC.PlaneTable

/-! The logarithmic mean for two qubit probabilities. The coincident
case is treated before division by their difference. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch
open scoped Matrix ComplexOrder

theorem slope_abs (t : ℝ) : Hidden.f (t^2) = MomentLift.H t := by
  rw [Hidden.f,Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 t with h|h
  · rw [abs_of_nonneg h]
  have ha : CQC.A (-t) = -CQC.A t := by
    unfold CQC.A
    rw [sub_neg_eq_add,← sub_eq_add_neg]
    ring
  rw [abs_of_neg h,MomentLift.H,MomentLift.H,if_neg (neg_ne_zero.mpr h.ne),
    if_neg h.ne,ha,neg_div_neg_eq]

theorem symmetric_logMean {p t : ℝ} (hp : 0 < p)
    (ha : 0 < p*((1+t)/2)) (hb : 0 < p*((1-t)/2)) :
    1/Fisher.logMean (p*((1+t)/2)) (p*((1-t)/2)) = 2*Hidden.f (t^2)/p := by
  rw [slope_abs,Fisher.logMean,if_neg (not_or.mpr ⟨ha.ne',hb.ne'⟩)]
  by_cases h : t = 0
  · subst t
    norm_num [MomentLift.H]
    field_simp
  have h1 : 0 < 1+t := by
    have e := pos_of_mul_pos_right ha hp.le
    linarith only [e]
  have h2 : 0 < 1-t := by
    have e := pos_of_mul_pos_right hb hp.le
    linarith only [e]
  have e : p*((1+t)/2) - p*((1-t)/2) = p*t := by ring
  have hne := sub_ne_zero.mp (show p*((1+t)/2) - p*((1-t)/2) ≠ 0 by rw [e]; exact mul_ne_zero hp.ne' h)
  rw [if_neg hne,one_div (_/_),inv_div,e, Real.log_mul hp.ne' (by positivity),
    Real.log_mul hp.ne' (by positivity), Real.log_div h1.ne' (by norm_num),
    Real.log_div h2.ne' (by norm_num),MomentLift.H,if_neg h,CQC.A]
  field_simp
  ring

theorem observed_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Frame ι) {M : Mat ι} (h : M.PosDef) (i : ι) : 0 < observed U M i :=
  strict_spectrum (diagonal_pd U h) (resolves_diagonal _) _

theorem mass_pos {M : Mat (Fin 2)} (h : M.PosDef) : 0 < mass M := by
  rw [mass_eq 1]
  exact add_pos (observed_pos 1 h 0) (observed_pos 1 h 1)

theorem binary_logMean (Z : Frame (Fin 2)) {M : Mat (Fin 2)} (hm : M.PosDef) :
    1/Fisher.logMean (observed Z M 0) (observed Z M 1) =
      2*Hidden.f ((u Z M)^2)/mass M := by
  have ha : observed Z M 0 = mass M*((1+u Z M)/2) := by
    simpa [law,signAt] using measured_law Z hm.posSemidef 0
  have hb : observed Z M 1 = mass M*((1-u Z M)/2) := by
    simpa [law,signAt,sub_eq_add_neg] using measured_law Z hm.posSemidef 1
  rw [ha,hb]
  exact symmetric_logMean (mass_pos hm) (ha ▸ observed_pos Z hm 0) (hb ▸ observed_pos Z hm 1)

theorem off_length {X Z : Frame (Fin 2)} (hp : unbiased X Z) {M : Mat (Fin 2)} (h : M.PosSemidef) :
    4*‖coordinates Z M 0 1‖^2 = mass M^2*(u X M ^ 2 + w X Z M ^ 2) := by
  have he : Complex.normSq (off X Z M) = Complex.normSq (coordinates X M 0 1) := by
    rw [off,map_mul,phase hp,mul_one]
  rw [Complex.normSq_apply] at he
  have hn := purity_coord Z h
  rw [Complex.normSq_eq_norm_sq] at hn
  rw [mul_add,← mul_pow,← mul_pow,weighted_pol X h,weighted_side hp h,side]
  have ha := purity_coord X h
  rw [pol_other hp h] at hn
  linarith only [ha,hn,he]

end CQC.Testing
