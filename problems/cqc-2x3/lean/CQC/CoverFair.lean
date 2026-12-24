import CQC.CoverMotion

/-! Crossing the axes by a change of the qubit bases only. This passage
applies to any bound with the two fixed crossed variance weights. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy CQC.Cover.Boundary Filter Topology

theorem motion_zero {Q R : Setting} (h : paired Q R) : motion h 0 = 1 := by
  apply Subtype.ext
  change turn (axis Q.first) (axis R.first) 0 = (1 : Mat A)
  simp [turn, rotC, rotS]

theorem move_zero {Q R : Setting} (h : paired Q R) (S : Setting) :
    move S (motion h 0) = S := by
  rw [motion_zero]
  simp [move]

theorem continuous_turn {Q R : Setting} (h : paired Q R) (i j : A) :
    Continuous (fun t : ℝ => (motion h t : Mat A) i j) := by
  have den : ∀ t : ℝ, 1+t^2 ≠ 0 := fun t => by positivity
  have c : Continuous rotC := Continuous.div (by fun_prop) (by fun_prop) den
  have s : Continuous rotS := Continuous.div (by fun_prop) (by fun_prop) den
  simp only [motion, turn, add_apply, smul_apply]
  exact (c.smul continuous_const).add (s.smul continuous_const)

theorem continuous_prod {ι : Type*} [Fintype ι] {F G : ℝ → Mat ι}
    (hf : ∀ i j, Continuous (fun t => F t i j))
    (hg : ∀ i j, Continuous (fun t => G t i j)) (i j : ι) :
    Continuous (fun t => (F t * G t) i j) := by
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ => (hf i k).mul (hg k j)

theorem continuous_tensor {Q R : Setting} (h : paired Q R) (S : Setting) (i j : AB) :
    Continuous (fun t => tensor (move S (motion h t)) i j) := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,d⟩
  simp only [tensor, kronecker_apply]
  have hc := continuous_prod (F:=fun t => (motion h t : Mat A)) (G:=fun _ => (S.first : Mat A))
    (continuous_turn h) (fun _ _ => continuous_const) i j
  exact hc.mul (continuous_const (y:=(S.second : Mat B) b d))

theorem continuous_law {Q R : Setting} (h : paired Q R) (S : Setting) (M : Mat AB) :
    Continuous (fun t => bornTable (move S (motion h t)) M) := by
  let F := fun t => tensor (move S (motion h t))
  have hc : ∀ i j, Continuous (fun t => F t i j) := continuous_tensor h S
  have hstar : ∀ i j, Continuous (fun t => star (F t) i j) := by
    intro i j
    simp only [star_eq_conjTranspose, conjTranspose_apply]
    exact (hc j i).star
  have hl := continuous_prod (F:=fun t => star (F t)) (G:=fun _ => M)
    hstar (fun _ _ => continuous_const)
  have hp := continuous_prod (F:=fun t => star (F t)*M) (G:=F) hl hc
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact Complex.continuous_re.comp (hp (i,j) (i,j))

def pathTurn {Q R : Setting} (h : paired Q R) (n : ℕ) := motion h (1 / ((n:ℝ) + 1))

theorem path_law {Q R : Setting} (h : paired Q R) (S : Setting) (M : Mat AB) :
    Tendsto (fun n => bornTable (move S (pathTurn h n)) M) atTop (𝓝 (bornTable S M)) := by
  simpa only [Function.comp_def, pathTurn, move_zero] using
    ((continuous_law h S M).continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)

theorem path_variance_turn {Q R : Setting} (h : paired Q R) (S : Setting)
    {M : Mat AB} (hs : State M) :
    Tendsto (fun n => variance (bornTable (move S (pathTurn h n)) M)) atTop
      (𝓝 (variance (bornTable S M))) :=
  variance_limit (fun n => born_nonnegative (move S (pathTurn h n)) hs.1) (path_law h S M)

theorem path_mean_turn {Q R : Setting} (h : paired Q R) (S : Setting) (M : Mat AB) :
    Tendsto (fun n => mean (bornTable (move S (pathTurn h n)) M)) atTop
      (𝓝 (mean (bornTable S M))) := by
  have c : Continuous mean := by unfold mean; fun_prop
  exact c.continuousAt.tendsto.comp (path_law h S M)

theorem remove_fair {k : ℝ} {M : Mat AB} (hs : State M)
    (off : ∀ Q R : Setting, paired Q R → 0 < smallMean Q R M →
      k * reserve Q R M ≤ Real.log 2 * defect Q R M)
    {Q R : Setting} (h : paired Q R)
    (he : (mean (bornTable Q M) = 0 ∧ mean (bornTable R M) ≠ 0) ∨
          (mean (bornTable R M) = 0 ∧ mean (bornTable Q M) ≠ 0)) :
    k * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  have li : Tendsto
      (fun n => reserve (move Q (pathTurn h n)) (move R (pathTurn h n)) M) atTop
      (𝓝 (reserve Q R M)) :=
    (((path_mean_turn h Q M).pow 2).mul (path_variance_turn h R hs)).add
      (((path_mean_turn h R M).pow 2).mul (path_variance_turn h Q hs))
  have ri : Tendsto
      (fun n => defect (move Q (pathTurn h n)) (move R (pathTurn h n)) M) atTop
      (𝓝 (defect Q R M)) :=
    tendsto_const_nhds.sub
      ((information_continuous.continuousAt.tendsto.comp (path_law h Q M)).add
        (information_continuous.continuousAt.tendsto.comp (path_law h R M)))
  refine le_of_tendsto_of_tendsto (li.const_mul k) (ri.const_mul (Real.log 2)) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  apply off _ _ (move_pair h _)
  apply arc_nonzero h (by positivity) _ M he
  have e : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
  linarith

end CQC.Cover.Physical
