import CQC.ThreeEstimates
import CQC.BoxOrdering

/-! Passage from the interior cap to every rank. At equality in the
threshold the white-noise path can leave the cap. First orient both
means and rotate the larger mean strictly upward, then pass to the
limit in the bases. -/
noncomputable section
namespace CQC.Cover.Application.Cap
open CQC.Cover.Physical CQC.Cover.Physical.Ordering CQC.Cover.Boundary
open CQC.Entropy Filter Topology
open scoped Matrix ComplexOrder

def InteriorBound (c k : ℝ) :=
  ∀ x z : ℝ, 0 < x → x ≤ z → x^2+z^2 < 1 → c ≤ z → Regional k x z

variable {c k : ℝ} {Q R : Setting} {M : Mat AB}

theorem strict (h : InteriorBound c k) (hp : paired Q R) (hs : State M)
    (hx : 0 < smallMean Q R M) (hz : c < largeMean Q R M) :
    k*reserve Q R M ≤ Real.log 2*defect Q R M := by
  have hq := (path_mean Q M).abs
  have hr := (path_mean R M).abs
  have h₁ := (hq.min hr).eventually (lt_mem_nhds hx)
  have h₂ := (hq.max hr).eventually (lt_mem_nhds hz)
  refine le_of_tendsto_of_tendsto ((path_reserve Q R hs).const_mul k)
    ((path_defect Q R hs).const_mul (Real.log 2)) ?_
  filter_upwards [h₁,h₂] with n hn hm
  have hi := path_full hs n
  have he : c < largeMean Q R (mixPath M n) := hm
  exact h _ _ hn (mean_order Q R _).2 (mean_disk hp hi) he.le Q R _ hp hi rfl rfl

theorem rotate_up (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop,
      let t := 1/((n:ℝ)+1)
      a < (rotC t ^ 2-rotS t ^ 2)*a+2*rotC t*rotS t*b := by
  have hc : Continuous (fun t : ℝ => (1-t^2)*b-2*t*a) := by fun_prop
  have he : Tendsto (fun n : ℕ =>
      let t := 1/((n:ℝ)+1)
      (1-t^2)*b-2*t*a) atTop (𝓝 b) := by
    simpa [Function.comp_def] using
      (hc.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
  filter_upwards [he.eventually (lt_mem_nhds hb)] with n hn
  let t := 1/((n:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have h₀ : 0 < (1-t^2)*b-2*t*a := hn
  have h₁ : 0 < rotC t*b-rotS t*a := by
    rw [rotC,rotS,div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div]
    exact div_pos h₀ (by positivity)
  have h₂ : 0 < 2*rotS t := by unfold rotS; positivity
  change a < (rotC t ^ 2-rotS t ^ 2)*a+2*rotC t*rotS t*b
  linarith only [mul_pos h₂ h₁,congrArg (fun z : ℝ => z*a) (circle t)]

theorem first_large (h : InteriorBound c k) (hp : paired Q R) (hs : State M)
    (hq : 0 < mean (bornTable Q M)) (hr : 0 < mean (bornTable R M))
    (hz : c ≤ mean (bornTable Q M)) :
    k*reserve Q R M ≤ Real.log 2*defect Q R M := by
  have li : Tendsto (fun n => reserve (move Q (pathTurn hp n)) (move R (pathTurn hp n)) M)
      atTop (𝓝 (reserve Q R M)) :=
    (((path_mean_turn hp Q M).pow 2).mul (path_variance_turn hp R hs)).add
      (((path_mean_turn hp R M).pow 2).mul (path_variance_turn hp Q hs))
  have ri : Tendsto (fun n => defect (move Q (pathTurn hp n)) (move R (pathTurn hp n)) M)
      atTop (𝓝 (defect Q R M)) :=
    tendsto_const_nhds.sub
      ((information_continuous.continuousAt.tendsto.comp (path_law hp Q M)).add
        (information_continuous.continuousAt.tendsto.comp (path_law hp R M)))
  refine le_of_tendsto_of_tendsto (li.const_mul k) (ri.const_mul (Real.log 2)) ?_
  filter_upwards [rotate_up (mean (bornTable Q M)) hr,
    (path_mean_turn hp R M).eventually (lt_mem_nhds hr)] with n hn hn'
  have hb : mean (bornTable Q M) < mean (bornTable (move Q (pathTurn hp n)) M) := by
    rw [pathTurn,(mean_turn hp _ M).1]
    exact hn
  have ha : 0 < mean (bornTable (move R (pathTurn hp n)) M) := hn'
  refine strict h (move_pair hp (pathTurn hp n)) hs
    (lt_min ((hq.trans hb).trans_le (le_abs_self _)) (ha.trans_le (le_abs_self _))) ?_
  exact (hz.trans_lt hb).trans_le ((le_abs_self _).trans (le_max_left _ _))

theorem left (h : InteriorBound c k) (hp : paired Q R) (hs : State M)
    (hq : 0 < |mean (bornTable Q M)|) (hr : 0 < |mean (bornTable R M)|)
    (hz : c ≤ |mean (bornTable Q M)|) :
    k*reserve Q R M ≤ Real.log 2*defect Q R M := by
  have HE := first_large h (orient_pair hp M) hs
    (by rwa [orient_mean]) (by rwa [orient_mean]) (by rwa [orient_mean])
  simpa only [defect,reserve,orient_mean,orient_variance,sq_abs,orient_info] using HE

theorem quantitative (h : InteriorBound c k) (hp : paired Q R) (hs : State M)
    (hx : 0 < smallMean Q R M) (hz : c ≤ largeMean Q R M) :
    k*reserve Q R M ≤ Real.log 2*defect Q R M := by
  obtain ⟨hq,hr⟩ := lt_min_iff.mp hx
  rcases le_max_iff.mp hz with h₁|h₂
  · exact left h hp hs hq hr h₁
  have ht := left h (Q := R) (R := Q)
    ⟨unbiased_reverse hp.1,unbiased_reverse hp.2⟩ hs hr hq h₂
  rw [show defect R Q M = defect Q R M by rw [defect,defect,
    add_comm (mutualBits (bornTable R M))],
    show reserve R Q M = reserve Q R M by rw [reserve,reserve,add_comm]] at ht
  exact ht

end CQC.Cover.Application.Cap
