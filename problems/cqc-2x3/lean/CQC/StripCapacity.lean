import CQC.PlaneRegion
import CQC.PlaneCost
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! A sharp upper bound on a single readout at fixed qubit means.
The scalar function is the binary entropy deficit at a given squared
radius, multiplied by two and measured in natural units. -/
noncomputable section
namespace CQC.Cover.Readout
open CQC.Entropy CQC.Hidden CQC.MomentLift CQC.Cover.Boundary
open CQC.Cover.Physical CQC.Cover.Physical.Bloch Set Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 4000000

theorem energy_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    energy s ≤ energy t := by
  have u : Real.sqrt t ≤ 1 := by
    nlinarith only [Real.sq_sqrt (hs.trans h),ht]
  exact mul_le_mul_of_nonneg_left
    (Plane.g_increases (Real.sqrt_nonneg s) (Real.sqrt_le_sqrt h) u) (by norm_num)

def cost (x : ℝ) := -energy (1-x^2)

theorem convex_cost : ConvexOn ℝ (Icc (0:ℝ) 1) cost := by
  have k : Continuous cost := by
    have h := energy_all
    unfold cost
    fun_prop
  have inner {x : ℝ} (h : x ∈ interior (Icc (0:ℝ) 1)) :
      0 < 1-x^2 ∧ 1-x^2 < 1 := by
    rw [interior_Icc] at h
    constructor <;> nlinarith only [h.1,h.2]
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => 2*x*f (1-x^2))
    (f'' := fun x => 2*f (1-x^2) - 4*D (1-x^2))
    (convex_Icc _ _) k.continuousOn
  · intro x hx
    obtain ⟨a,b⟩ := inner hx
    have h := (deriv_energy a b).comp x (((hasDerivAt_id' x).pow 2).const_sub 1)
    apply HasDerivAt.hasDerivWithinAt
    apply h.neg.congr_deriv
    ring
  · intro x hx
    obtain ⟨a,b⟩ := inner hx
    have h := (deriv_f a b).comp x (((hasDerivAt_id' x).pow 2).const_sub 1)
    apply HasDerivAt.hasDerivWithinAt
    apply (((hasDerivAt_id' x).const_mul 2).mul h).congr_deriv
    dsimp only [Function.comp_apply]
    have hx2 : x ≠ 0 := by
      intro he
      rw [he] at b
      norm_num at b
    rw [show 1-(1-x^2) = x^2 by ring]
    field_simp
    ring
  intro x hx
  obtain ⟨a,b⟩ := inner hx
  have lo := f_mono (le_refl 0) a.le b
  have e : f 0 = 1 := by norm_num [f,H]
  linarith only [lo,e,(strip a b).2.1]

/-- The conditional qubit states lie in the disk. Average the vertical
radii first and apply convexity only to nonnegative arguments. -/
theorem disk_average {ι : Type*} [Fintype ι] {w u v : ι → ℝ} {x : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) (hx : ∑ i, w i*v i = x)
    (hd : ∀ i, u i ^ 2 + v i ^ 2 ≤ 1) :
    (∑ i, w i * energy (u i ^ 2)) ≤ energy (1-x^2) := by
  let r := fun i => Real.sqrt (1-u i^2)
  have hz (i : ι) : 0 ≤ 1-u i^2 := by linarith only [hd i,sq_nonneg (v i)]
  have hr (i : ι) : r i ^ 2 = 1-u i^2 := Real.sq_sqrt (hz i)
  have hr₀ (i : ι) : 0 ≤ r i := Real.sqrt_nonneg _
  have hr₁ (i : ι) : r i ≤ 1 := by nlinarith only [hr i,sq_nonneg (u i)]
  have h₁ : (∑ i, w i*r i) ≤ 1 :=
    (sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (hr₁ i))).trans_eq hm
  have ha : |x| ≤ ∑ i, w i*r i := by
    rw [← hx]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith only [hr i,hr₀ i,hd i,sq_abs (v i)]) (hw i)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hsq
  have ht : 0 ≤ 1-(∑ i, w i*r i)^2 := by
    nlinarith only [h₁,(abs_nonneg _).trans ha]
  have top := energy_mono ht (sub_le_sub_left hsq 1) (sub_le_self 1 (sq_nonneg x))
  have hj : cost (∑ i, w i*r i) ≤ ∑ i, w i*cost (r i) :=
    convex_cost.map_sum_le (fun i _ => hw i) hm (fun i _ => ⟨hr₀ i,hr₁ i⟩)
  have hh (i : ι) : cost (r i) = -energy (u i^2) := by
    rw [cost,hr,sub_sub_cancel]
  simp only [hh,mul_neg,sum_neg_distrib] at hj
  change -energy (1-(∑ i, w i*r i)^2) ≤ _ at hj
  exact (neg_le_neg_iff.mp hj).trans top

theorem capacity {Q R : Setting} {M : Mat AB}
    (hp : unbiased Q.first R.first) (hs : State M) :
    2*Real.log 2 * mutualBits (bornTable R M) ≤
    energy (1-mean (bornTable Q M)^2) - energy (mean (bornTable R M)^2) := by
  have hp' := unbiased_reverse hp
  have h := disk_average (w := weights R.second M)
    (u := scores R.first R.second M) (v := scores Q.first R.second M)
    (ensemble hp' R.second hs).pos (weights_sum _ hs)
    (pol_sum _ _ hs) (circle hp' R.second hs)
  have e := table_info R hs
  rw [Hidden.holevo] at e
  change Real.log 2 * mutualBits (bornTable R M) = _ at e
  rw [mean_form Q M,mean_form R M]
  linarith only [h,e]

end CQC.Cover.Readout
#print axioms CQC.Cover.Readout.energy_mono
#print axioms CQC.Cover.Readout.convex_cost
#print axioms CQC.Cover.Readout.disk_average
#print axioms CQC.Cover.Readout.capacity
