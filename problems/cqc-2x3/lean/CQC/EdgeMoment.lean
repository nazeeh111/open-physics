import CQC.EdgeRadial

/-! Explicit derivatives and bounds for the radial moments. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

theorem moment_deriv (m j : ℕ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (moment m j) (((j:ℝ)+1)*moment m (j+1) s) s := by
  obtain ⟨r,hr,h1⟩ := exists_between (max_lt hs zero_lt_one)
  let b := ((j:ℝ)+1)*(1/(1-r)^((j+1)+1))
  have he : ((j:ℝ)+1)*moment m (j+1) s =
      ∫ q, ((j:ℝ)+1)*value m (j+1) s q ∂law := (integral_const_mul _ _).symm
  rw [he]
  apply average_deriv (b := b) (F := value m j)
    (G := fun z q => ((j:ℝ)+1)*value m (j+1) z q)
  filter_upwards [gt_mem_nhds ((le_max_left s 0).trans_lt hr)] with t ht
  have ht' := ht.trans h1
  refine ⟨value_cont m j ht', continuous_const.mul (value_cont m (j+1) ht'),fun q =>
    ⟨?_,value_deriv m j ht' q⟩⟩
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (value_nonneg m (j+1) ht' q))]
  exact mul_le_mul_of_nonneg_left ((value_upper m (j+1) ht.le
    ((le_max_right s 0).trans hr.le) h1 q).trans
    (div_le_div_of_nonneg_right (pow_le_one₀ q.property.1 q.property.2)
      (pow_pos (sub_pos.mpr h1) _).le)) (by positivity)

theorem moment_cont (m j : ℕ) {s : ℝ} (hs : s < 1) :
    ContinuousAt (moment m j) s :=
  (moment_deriv m j hs).continuousAt

theorem moment_lower (m j : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    1/(((m+2*j : ℕ):ℝ)+1) ≤ moment m j s := by
  rw [← unit_power]
  apply integral_mono (compact_int (continuous_subtype_val.pow _))
    (compact_int (value_cont m j hs'))
  intro q
  exact le_div_self (pow_nonneg q.property.1 _)
    (pow_pos (den_positive hs' q) _)
    (pow_le_one₀ (den_positive hs' q).le (sub_le_self _ (mul_nonneg hs (sq_nonneg _))))

theorem moment_upper (m j : ℕ) {s r : ℝ} (hs : s ≤ r) (hr : 0 ≤ r) (hr' : r < 1) :
    moment m j s ≤ (1/(((m+2*j : ℕ):ℝ)+1))/(1-r)^(j+1) := by
  rw [← unit_power,← integral_div]
  exact integral_mono (compact_int (value_cont m j (hs.trans_lt hr')))
    (compact_int ((continuous_subtype_val.pow _).div_const _))
    (value_upper m j hs hr hr')

theorem moment_f {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : moment 0 0 s = f s := by
  have b := integral_H (show Real.sqrt s^2 < 1 by rwa [Real.sq_sqrt hs])
  rw [← unit_integral (fun t => 1/(1-t^2*Real.sqrt s^2))] at b
  simp only [Real.sq_sqrt hs] at b
  unfold f
  rw [← b,moment]
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => by simp [value,mul_comm s])

def h := moment 2 0
def h₁ := moment 2 1
def h₂ := moment 2 2

theorem f_decomp {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : f s = 1+s*h s := by
  rw [← moment_f hs hs',h,moment,moment,← integral_const_mul]
  have he : (1:ℝ) = ∫ _ : UnitParam, (1:ℝ) ∂law := by simp
  conv_rhs => lhs;rw [he]
  rw [← integral_add (integrable_const _) ((compact_int (value_cont 2 0 hs')).const_mul _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  have hp := den_positive hs' q
  simp only [value,Nat.zero_add,Nat.mul_zero,add_zero,pow_zero,pow_one]
  field_simp

theorem h_deriv {s : ℝ} (hs : s < 1) : HasDerivAt h (h₁ s) s := by
  simpa [h,h₁] using moment_deriv 2 0 hs

theorem h₁_deriv {s : ℝ} (hs : s < 1) : HasDerivAt h₁ (2*h₂ s) s := by
  simpa [h₁,h₂,one_add_one_eq_two] using moment_deriv 2 1 hs

end CQC.Cover.Edge
