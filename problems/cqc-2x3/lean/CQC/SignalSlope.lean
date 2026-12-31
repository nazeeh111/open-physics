import CQC.SignalShift

/-! A comparison principle for paired spectra. Use a determinant ratio
to control the derivative of the shifted entropy difference. The elementary
barrier vanishes at infinity and needs no lower spectral cutoff. -/
noncomputable section
namespace CQC.TwoSignals.Shift
open Finset Filter Topology Set
set_option maxHeartbeats 6200000

theorem log_ratio {A B S T t δ : ℝ}
    (a : 0 < A) (b : 0 < B) (s : 0 < S) (r : 0 < T) (hd : 0 ≤ δ)
    (ha : B = A+δ) (hs : T = S+t^4*δ/3)
    (hl : t^4*A ≤ S) (hu : B ≤ (t+1/2)^2) :
    Real.log A - Real.log B - (Real.log S - Real.log T) ≤ -(2*δ/3)/(t+1/2)^2 := by
  have j : A*T ≤ (B-2*δ/3)*S := by
    rw [hs,ha]
    linarith only [mul_le_mul_of_nonneg_right hl hd]
  have e : Real.log (A*T/(B*S)) =
      Real.log A - Real.log B - (Real.log S - Real.log T) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul a.ne' r.ne',
      Real.log_mul b.ne' s.ne']
    ring
  rw [← e]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  calc
    _ ≤ (B-2*δ/3)*S/(B*S) - 1 :=
      sub_le_sub (div_le_div_of_nonneg_right j (by positivity)) le_rfl
    _ = -(2*δ/3)/B := by field_simp; ring
    _ ≤ _ := by
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) b hu)

theorem compare_at_zero {F D : ℝ → ℝ} {k : ℝ}
    (hc : Continuous F) (hd : ∀ t : ℝ, 0 < t → HasDerivAt F (D t) t)
    (ht : Tendsto F atTop (𝓝 0))
    (h : ∀ t : ℝ, 0 < t → D t ≤ -k/(t+1/2)^2) :
    2*k ≤ F 0 := by
  let g : ℝ → ℝ := fun t => F t - k/(t+1/2)
  let r : ℝ → ℝ := fun t => D t - (-k/(t+1/2)^2)
  have dg (t : ℝ) (p : 0 < t) : HasDerivAt g (r t) t := by
    have u := (hasDerivAt_const t k).div ((hasDerivAt_id' t).add_const (1/2 : ℝ))
      (show t+1/2 ≠ 0 by positivity)
    exact ((hd t p).sub u).congr_deriv (by unfold r; ring)
  have high : Tendsto (fun t : ℝ => t+1/2) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2))
      tendsto_id
  have lim : Tendsto g atTop (𝓝 0) := by
    have l : Tendsto (fun t : ℝ => k/(t+1/2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop high
    simpa only [sub_zero] using ht.sub l
  have e : (0:ℝ) ≤ g 0 := by
    apply le_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
    have cg : ContinuousOn g (Icc 0 t) := by
      refine hc.continuousOn.sub (continuousOn_const.div
        (continuous_id.add continuous_const).continuousOn ?_)
      intro u hu
      change u+1/2 ≠ 0
      have := hu.1
      positivity
    obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope g r p cg (fun u hu => dg u hu.1)
    have z : r u ≤ 0 := sub_nonpos.mpr (h u hu.1)
    rw [eq,sub_zero,div_le_iff₀ p,zero_mul] at z
    exact sub_nonpos.mp z
  dsimp only [g] at e
  rw [zero_add,div_div_eq_mul_div,div_one] at e
  linarith only [e]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem entropy_contrast {a b : ι → ℝ} {s r : κ → ℝ} {δ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, 0 ≤ s i) (hr : ∀ i, 0 ≤ r i)
    (he : ∑ i, a i = ∑ i, b i) (hf : ∑ i, s i = ∑ i, r i) (hd : 0 ≤ δ)
    (proof : ∀ t : ℝ, 0 < t →
       poly b t = poly a t + δ ∧ poly r t = poly s t + t^4*δ/3 ∧
       t^4*poly a t ≤ poly s t ∧ poly b t ≤ (t+1/2)^2) :
    4*δ/3 ≤ CQC.Entropy.entropy b - CQC.Entropy.entropy a -
      (CQC.Entropy.entropy r - CQC.Entropy.entropy s) := by
  let D := fun t : ℝ => Real.log (poly a t) - Real.log (poly b t) -
      (Real.log (poly s t) - Real.log (poly r t))
  have k (t : ℝ) (ht : 0 < t) : D t ≤ -(2*δ/3)/(t+1/2)^2 := by
    obtain ⟨a₀,b₀,c₀,d₀⟩ := proof t ht
    exact log_ratio (poly_pos ha ht) (poly_pos hb ht) (poly_pos hs ht) (poly_pos hr ht)
      hd a₀ b₀ c₀ d₀
  have l := (loss_limit ha hb he).sub (loss_limit hs hr hf)
  rw [sub_zero] at l
  have e := compare_at_zero ((loss_cont a b).sub (loss_cont s r))
    (fun _ ht => (deriv_loss ha hb ht).sub (deriv_loss hs hr ht)) l k
  rw [loss_zero,loss_zero] at e
  linarith only [e]

end CQC.TwoSignals.Shift
#print axioms CQC.TwoSignals.Shift.log_ratio
#print axioms CQC.TwoSignals.Shift.compare_at_zero
#print axioms CQC.TwoSignals.Shift.entropy_contrast
