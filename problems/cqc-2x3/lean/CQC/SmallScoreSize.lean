import CQC.SmallOperator
import CQC.SmallEnsemble

/-! Spectral radius and normalized trace of the centered score.
Averaging the three eigenvalues with their actual outcome weights
selects one of them on the same side of the mean as its sign. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Cover.Boundary
open scoped Matrix ComplexOrder

def normTrace (H : Mat B) := (trace (H*H)).re/3

theorem abs_score (X : Frame A) (Y : Frame B) {M : Mat AB} (hm : M.PosSemidef)
    (j : B) : |scores X Y M j| ≤ 1 := by
  have h := condA_psd Y hm j
  have ha := observed_nonneg X h 0
  have hb := observed_nonneg X h 1
  rw [scores,u,pol,mass_eq X]
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · simp [← e]
  rw [abs_div,abs_of_pos e,div_le_one e,abs_le]
  constructor <;> linarith only [ha,hb]

theorem read_size (Q : Setting) {M : Mat AB} (hm : M.PosSemidef) :
    Size (readScore Q M) 1 := by
  apply Size.likelihood_bound
  intro j
  rw [score_column]
  exact abs_score _ _ hm j

theorem score_trace (Q : Setting) (M : Mat AB) :
    normTrace (centeredScore Q M) = (∑ j, center Q M j ^ 2)/3 := by
  rw [normTrace,← mapped_id,mapped_product,mapped,likelihood,← trace_coordinates Q.second,
    coordinates_inFrame,trace,Complex.re_sum]
  simp [diagR,sq]

theorem exists_signed (Q : Setting) {M : Mat AB} (hi : Interior M) :
    ∃ i, 0 ≤ center Q M i * mean (bornTable Q M) := by
  have hs : State M := ⟨hi.1.posSemidef,hi.2.1⟩
  have he : (∑ j, weights Q.second M j * (center Q M j * mean (bornTable Q M))) = 0 := by
    simp only [← mul_assoc,← sum_mul,center,mean_form,coordinate_gap Q hs,zero_mul]
  by_contra! ha
  have ht : (∑ j, weights Q.second M j * (center Q M j * mean (bornTable Q M))) < 0 :=
    sum_neg (fun i _ => mul_neg_of_pos_of_neg (mass_pos (condA_pd Q.second hi.1 i)) (ha i))
      univ_nonempty
  exact ht.ne he

theorem center_le {u z : ℝ} (h : |u| ≤ 1) : (u-z)^2 ≤ (1+|z|)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub u z).trans (add_le_add h le_rfl)) 2

theorem center_special {u z : ℝ} (h : |u| ≤ 1) (he : 0 ≤ (u-z)*z) :
    (u-z)^2 ≤ (1+|z|)^2-4*|z| := by
  have ha := abs_le.mp h
  rcases le_total z 0 with hz|hz
  · rw [abs_of_nonpos hz]
    rcases hz.eq_or_lt with h0|h0
    · rw [h0]; simpa using pow_le_pow_left₀ (abs_nonneg u) h 2
    have hn : u-z ≤ 0 := nonpos_of_mul_nonneg_left he h0
    nlinarith only [hn,ha.1,sq_nonneg (u-z)]
  rw [abs_of_nonneg hz]
  rcases hz.eq_or_lt with h0|h0
  · rw [← h0]; simpa using pow_le_pow_left₀ (abs_nonneg u) h 2
  have hn := nonneg_of_mul_nonneg_left he h0
  nlinarith only [hn,ha.2,sq_nonneg (u-z)]

theorem score_trace_bound (Q : Setting) {M : Mat AB} (hi : Interior M)
    (hx : |mean (bornTable Q M)| ≤ 1/5) :
    normTrace (centeredScore Q M) ≤ 1+2/15+1/25 := by
  obtain ⟨i,hi'⟩ := exists_signed Q hi
  let x := mean (bornTable Q M)
  have h (j : B) : center Q M j ^ 2 ≤ (1+|x|)^2 - (if j=i then 4*|x| else 0) := by
    have ha := abs_score Q.first Q.second hi.1.posSemidef j
    split
    next he => subst j; exact center_special ha hi'
    next => rw [sub_zero]; exact center_le ha
  have he := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  simp only [sum_ite_eq',mem_univ,if_true] at he
  rw [score_trace]
  change |x| ≤ 1/5 at hx
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,hx,pow_le_pow_left₀ (abs_nonneg _) hx 2]

end CQC.Cover.Physical.Bloch
