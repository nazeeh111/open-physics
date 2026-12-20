import CQC.TailScores
import CQC.TailCutoffs

/-! Sufficient conditions in bits, including the low qubit entropy case.
The abstract spectral input records the hypotheses still proved in the
article and its finite certificate. -/

noncomputable section
namespace CQC.Tail
open Finset CQC.Entropy CQC.Hidden CQC.Hidden.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {J : Type*} [Fintype J] {x y z : ℝ}
variable {p : Fin 6 → ℝ} {U : OrthonormalBasis (Fin 6) ℂ E}
variable {Q : ClosedLaw J z x y} {R : ClosedLaw J x z y}

def Available (M : Model U p Q R) : Prop :=
  Nonempty (Certificate M) ∨
    (bits (marginalA z x y) ≤ 109/1000 ∧ measured Q R ≤ 2*bits (marginalA z x y))

def deficit (p : Fin 6 → ℝ) (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y) :=
  bits p + measured Q R - bits (marginalA z x y)

def gap (p : Fin 6 → ℝ) (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y)
    (tau : Fin 3 → ℝ) :=
  bits (marginalA z x y) + bits tau - bits p - measured Q R

variable {M : Model U p Q R} {tau : Fin 3 → ℝ}

theorem profile (h : Available M) (he : mass p ≤ 7/100) :
    deficit p Q R < 137/100 + Tail.binary (mass p) - charge (mass p) := by
  rcases h with hw|⟨ha,hi⟩
  · obtain ⟨W⟩ := hw
    exact model_profile M W he
  · exact low_entropy (entropy_upper M.pos M.total) hi ha he

theorem gap_deficit (p : Fin 6 → ℝ) (Q : ClosedLaw J z x y) (R : ClosedLaw J x z y)
    (tau : Fin 3 → ℝ) :
    gap p Q R tau = bits tau - deficit p Q R := by
  unfold gap deficit
  ring

theorem rank_two_entropy (h : Available M) (he : mass p = 0)
    (hb : 137/100 ≤ bits tau) : 0 < gap p Q R tau := by
  have hi := profile h (show mass p ≤ 7/100 by rw [he]; norm_num)
  rw [he,binary_zero,charge] at hi
  norm_num at hi
  rw [gap_deficit]
  linarith only [hi,hb]

theorem four_percent (h : Available M) (he : mass p ≤ 1/25)
    (hb : 3/2 ≤ bits tau) : 0 < gap p Q R tau := by
  rw [gap_deficit]
  exact sub_pos.mpr (((profile h (by linarith only [he])).trans
    (at_four (mass_nonneg M.pos) he)).trans_le hb)

theorem seven_percent (h : Available M) (he : mass p ≤ 7/100)
    (hb : 31/20 ≤ bits tau) : 0 < gap p Q R tau := by
  rw [gap_deficit]
  exact sub_pos.mpr (((profile h he).trans (at_seven (mass_nonneg M.pos) he)).trans_le hb)

def fullCharge (e : ℝ) := min (charge e) (32/125-e)

theorem extrapolate {e a b c : ℝ} (hs : Endpoints a b c)
    (he : 0 ≤ e) (h : b ≤ a+1) :
    line a b e + fullCharge e ≤ c := by
  unfold fullCharge
  rcases le_total e (7/100) with h₀|h₀
  · exact (add_le_add le_rfl (min_le_left _ _)).trans (interpolate hs he h₀)
  refine (add_le_add le_rfl (min_le_right _ _)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₀)
  have h₂ := hs.seven
  unfold line at h₂ ⊢
  linarith only [h₁,h₂]

theorem rest_le {t : Fin 6 → ℝ} (ht : Antitone t) :
    pressure firstᶜ t ≤ pressure first t + 1 := by
  have hp : 0 < partition first t := weight_pos t (show 0 ∈ first by decide)
  have hq : 0 < partition firstᶜ t := weight_pos t (show 2 ∈ firstᶜ by decide)
  have h : ∀ j : Fin 6, 1 ≤ j → Real.exp (t j * Real.log 2) ≤ Real.exp (t 1 * Real.log 2) :=
    fun j hj => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (ht hj) log2pos.le)
  have hu := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (ht (show (0:Fin 6) ≤ 1 by decide)) log2pos.le)
  have hs : partition firstᶜ t ≤ 2 * partition first t := by
    have h₁ : firstᶜ = ({2,3,4,5} : Finset (Fin 6)) := by decide
    rw [partition,partition,h₁]
    simp [first]
    linarith only [hu,h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  have hl := Real.log_le_log hq hs
  rw [Real.log_mul (by norm_num) hp.ne'] at hl
  rw [pressure,pressure,div_add' _ _ _ log2pos.ne',div_le_div_iff_of_pos_right log2pos]
  linarith only [hl]

theorem all_masses (h : Available M) :
    deficit p Q R < 137/100 + Tail.binary (mass p) - fullCharge (mass p) := by
  unfold deficit
  rcases h with hw|⟨ha,hi⟩
  · obtain ⟨W⟩ := hw
    have h₁ := score_bound U W.V M.pos M.total M.sorted W.sorted
    have h₂ := extrapolate W.ends (mass_nonneg M.pos) (rest_le W.sorted)
    rw [field_mean W] at h₁
    linarith only [h₁,h₂,paired_bound Q R W.q_bound W.r_bound,W.box]
  · have h₁ : fullCharge (mass p) ≤ 32/125-mass p := min_le_right _ _
    linarith only [h₁,ha,hi,entropy_upper M.pos M.total]

end CQC.Tail
