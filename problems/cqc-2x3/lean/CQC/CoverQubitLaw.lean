import CQC.CoverBloch
import CQC.SpectralTable

/-! The conditional qubit ensemble, including arbitrary null columns. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Hidden CQC.Hidden.Spectral CQC.Hidden.Weights CQC.Cover.Boundary

/-- Unordered eigenvalues are sufficient. At trace zero both eigenvalues
vanish, and no division by a positive outcome mass is needed. -/
theorem entropy_pair {l : A → ℝ} (hl : ∀ i, 0 ≤ l i) :
    entropy l = entropy (pair (l 0+l 1) (|(l 0-l 1)/(l 0+l 1)|)) := by
  have h0 := hl 0
  have h1 := hl 1
  rcases (add_nonneg h0 h1).eq_or_lt with h|h
  · have a : l 0 = 0 := by linarith
    have b : l 1 = 0 := by linarith
    simp [entropy, Fin.sum_univ_two,pair,a,b]
  have e : (l 0+l 1) * ((1+(l 0-l 1)/(l 0+l 1))/2) = l 0 := by field_simp;ring
  have f : (l 0+l 1) * ((1-(l 0-l 1)/(l 0+l 1))/2) = l 1 := by field_simp;ring
  simp only [entropy,pair,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  rcases le_total 0 ((l 0-l 1)/(l 0+l 1)) with k|k
  · rw [abs_of_nonneg k,e,f]
  rw [abs_of_nonpos k,sub_neg_eq_add,← sub_eq_add_neg,e,f,add_comm]

theorem spectral_pair {U V : Frame A} (hp : unbiased U V)
    {S : Mat A} (hs : S.PosSemidef) :
    Real.log 2 * vonNeumann S = entropy (pair (mass S) (Real.sqrt (radiusSq U V S))) := by
  obtain ⟨W,l,hW,hl⟩ := state_spectrum hs
  rw [entropy_eq hs.isHermitian hW,bits,mul_div_cancel₀ _
    (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',squared_radius hp hs hW,
    Real.sqrt_sq_eq_abs,(eigen_pair hp hs hW).1]
  exact entropy_pair hl

def columns (Q R : Setting) {M : Mat AB} (hp : unbiased Q.first R.first) (hs : State M) :
    ClosedLaw B (bias (redA M) Q.first) (bias (redA M) R.first)
      (component (redA M) (normalAxis Q.first R.first)) where
  p j := mass (condA Q.second M j)
  u j := meanOf (condA Q.second M j) (axis Q.first)
  v j := meanOf (condA Q.second M j) (axis R.first)
  w j := meanOf (condA Q.second M j) (normalAxis Q.first R.first)
  pos j := mass_nonneg (condA_psd Q.second hs.1 j)
  mass := (apply_means hp hs Q.second).1
  first := (apply_means hp hs Q.second).2.1
  second := (apply_means hp hs Q.second).2.2.1
  third := (apply_means hp hs Q.second).2.2.2
  ball j := radius_range hp (condA_psd Q.second hs.1 j)

variable {Q R : Setting} {M : Mat AB}

theorem table_matched (hp : unbiased Q.first R.first) (hs : State M) :
    Function.swap (bornTable Q M) = binary (columns Q R hp hs).p (columns Q R hp hs).u := by
  funext j i
  change bornTable Q M i j = pair (mass (condA Q.second M j))
    (meanOf (condA Q.second M j) (axis Q.first)) i
  rw [score_law Q hs.1,mass_cond,mean_cond,col_law]
  fin_cases i <;> simp [law,signAt,pair] <;> ring

theorem table_crossed (hp : unbiased Q.first R.first) (hs : State M) :
    Function.swap (bornTable (opposite R Q) M) =
      binary (columns Q R hp hs).p (columns Q R hp hs).v := by
  let D := opposite R Q
  funext j i
  change bornTable D M i j = pair (mass (condA D.second M j))
    (meanOf (condA D.second M j) (axis D.first)) i
  rw [score_law D hs.1, mass_cond,mean_cond,col_law]
  fin_cases i <;> simp [law,signAt,pair] <;> ring

theorem trit_info (hp : unbiased Q.first R.first) (hs : State M) :
    Real.log 2 * tritLabel Q.second M = chi (columns Q R hp hs) := by
  let L := columns Q R hp hs
  have lm : mass (redA M) = 1 := by rw [mass,redA_trace,hs.2,Complex.one_re]
  have hr : radiusSq Q.first R.first (redA M) =
      bias (redA M) Q.first ^ 2 + bias (redA M) R.first ^ 2 +
        component (redA M) (normalAxis Q.first R.first) ^ 2 := by
    simp only [radiusSq, meanOf, lm, div_one]
    rfl
  have he : observed Q.second (redB M) = L.p := by
    rw [← col_law]
    exact funext fun j => (mass_cond Q M j).symm
  have id (j : B) : Real.log 2 * vonNeumann (condA Q.second M j) =
      entropy (pair (L.p j) (rad L j)) := spectral_pair hp (condA_psd Q.second hs.1 j)
  have hh : (∑ j, entropy (pair (L.p j) (rad L j))) = entropy (massPair L.p (rad L)) := by
    simp only [entropy, massPair, binary, Fintype.sum_prod_type, sum_neg_distrib]
  rw [tritLabel,mul_sub,mul_add,Finset.mul_sum,spectral_pair hp (redA_psd hs.1),
    he,bits,mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',lm,hr]
  simp_rw [id]
  rw [hh]
  exact qubit_information L

end CQC.Cover.Physical
