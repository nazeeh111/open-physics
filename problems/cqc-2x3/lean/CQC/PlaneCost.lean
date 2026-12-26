import CQC.PlaneSector
import CQC.HiddenClosed

/-! The entropy difference minus an arbitrary linear function attains
a minimum on the closed disk. At the axial point of the circle the
gain in the first coordinate beats the binary entropy cost. -/
noncomputable section
namespace CQC.Cover.Plane
open CQC.MomentLift CQC.Hidden Set Filter Topology

def cost (p q x z : ℝ) := phi x z - p*x - q*z

def Lowest (p q x z : ℝ) : Prop :=
  ∀ a b : ℝ, a^2+b^2 ≤ 1 → cost p q x z ≤ cost p q a b

theorem g_all : Continuous g := by
  have hp : Continuous (fun t : ℝ => (1+t)*Real.log (1+t)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id')
  have hm : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  exact (hp.add hm).div_const 2

theorem g_neg (t : ℝ) : g (-t) = g t := by
  unfold g
  rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm]

theorem g_zero : g 0 = 0 := by norm_num [g]

theorem g_increases {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) : g a ≤ g b := by
  rcases hb.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g A h g_all.continuousOn
    (fun t h => deriv_g (by nlinarith [h.1,h.2]))
  have hl := (ha.trans_lt ht.1).trans (A_gt (ha.trans_lt ht.1) (ht.2.trans_le hc))
  rw [he,lt_div_iff₀ (sub_pos.mpr h),zero_mul] at hl
  exact (sub_pos.mp hl).le

theorem cost_cont (p q : ℝ) : Continuous (fun w : ℝ × ℝ => cost p q w.1 w.2) := by
  have he := energy_all
  have hg := g_all
  unfold cost phi
  fun_prop

def disk : Set (ℝ × ℝ) := {w | w.1^2+w.2^2 ≤ 1}

theorem unit_interval {x z : ℝ} (h : x^2+z^2 ≤ 1) : x ∈ Icc (-1:ℝ) 1 := by
  constructor <;> nlinarith only [h,sq_nonneg z]

theorem compact_disk : IsCompact disk := by
  have hc : IsClosed disk :=
    isClosed_le (show Continuous (fun w : ℝ × ℝ => w.1^2+w.2^2) by fun_prop)
      (show Continuous (fun _ : ℝ × ℝ => (1:ℝ)) from continuous_const)
  have hi : IsCompact (Icc (-1:ℝ) 1) := isCompact_Icc
  apply (hi.prod hi).of_isClosed_subset hc
  rintro ⟨x,z⟩ (hw : x^2+z^2 ≤ 1)
  exact ⟨unit_interval hw,unit_interval (z := x) (by rwa [add_comm])⟩

theorem cost_exists (p q : ℝ) : ∃ x z : ℝ, x^2+z^2 ≤ 1 ∧ Lowest p q x z := by
  have hn : disk.Nonempty := ⟨(0,0),by norm_num [disk]⟩
  obtain ⟨w,hw,h⟩ := compact_disk.exists_isMinOn hn (cost_cont p q).continuousOn
  refine ⟨w.1,w.2,hw,?_⟩
  intro a b ha
  exact isMinOn_iff.mp h (a,b) ha

theorem cost_swap (p q x z : ℝ) : cost q p z x = cost p q x z := by
  rw [cost,cost,phi,phi,add_comm (z^2)]
  ring

theorem Lowest.swap {p q x z : ℝ} (h : Lowest p q x z) : Lowest q p z x := by
  intro b a he
  rw [cost_swap,cost_swap p q a b]
  exact h _ _ (by rwa [add_comm])

theorem Lowest.nonneg {p q x z : ℝ} (h : Lowest p q x z) (hp : 0 < p)
    (hd : x^2+z^2 ≤ 1) : 0 ≤ x := by
  have e := h (-x) z (by rwa [neg_sq])
  rw [cost,cost,phi,phi,neg_sq,g_neg] at e
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [e]

theorem ordered {p q x z : ℝ} (h : Lowest p q x z) (hp : p < q)
    (hd : x^2+z^2 ≤ 1) : x ≤ z := by
  have e := h z x (by rwa [add_comm])
  rw [cost,cost,phi,phi,add_comm (z^2)] at e
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [e]

theorem corner_price {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    g 1 - g (1-t^2) ≤ t^2/2*(Real.log 2+1) - t^2*Real.log t := by
  have hs : 0 < 2-t^2 := by nlinarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 2/(2-t^2) by positivity)
  rw [Real.log_div (by norm_num) hs.ne',le_sub_iff_add_le,le_div_iff₀ hs] at h
  rw [g,g,show (1:ℝ)+1 = 2 by norm_num,show 1+(1-t^2) = 2-t^2 by ring,
    sub_sub_cancel,Real.log_pow]
  norm_num
  linarith only [h]

theorem corner_excluded {p q : ℝ} (hp : 0 < p) : ¬ Lowest p q 0 1 := by
  intro h
  let J := fun t : ℝ => t/2*(Real.log 2+1) - t*Real.log t + q*t
  have hc : Continuous J :=
    (((continuous_id'.div_const 2).mul continuous_const).sub Real.continuous_mul_log).add
      (continuous_const.mul continuous_id')
  have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), J t < p := by
    have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
    exact ht.eventually (Iio_mem_nhds (by simpa [J] using hp : J 0 < p))
  obtain ⟨t,ht,h1,h2⟩ := (hv.and (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)))).exists
  change 0 < t at h1
  change t < 1 at h2
  have hd : t^2+(1-t^2)^2 ≤ 1 := by
    have ht2 : 0 ≤ 1-t^2 := by nlinarith only [h1,h2]
    linarith only [mul_nonneg (sq_nonneg t) ht2]
  have h3 := g_increases (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hd) le_rfl
  have h4 := g_increases (le_refl (0:ℝ)) (show (0:ℝ) ≤ t from h1.le) h2.le
  have e := h t (1-t^2) hd
  norm_num [cost,phi,energy,g_zero] at e
  rw [g_zero] at h4
  unfold J at ht
  linarith only [e,h3,h4,corner_price h1 h2,mul_lt_mul_of_pos_left ht h1]

end CQC.Cover.Plane
