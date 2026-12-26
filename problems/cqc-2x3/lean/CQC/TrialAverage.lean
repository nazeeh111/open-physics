import CQC.TrialChord

/-! Exact moments for the symmetric trial parameter. Its average is
written as an ordinary integral over the unit interval by r=2t-1. -/
noncomputable section
namespace CQC.Testing.Trial
open MeasureTheory Set

def parameter (t : ℝ) := 2*t-1

theorem parameter_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    parameter t ∈ Icc (-1:ℝ) 1 := by
  unfold parameter
  constructor <;> linarith only [ht.1,ht.2]

def Avg (f : ℝ → ℝ) (x : ℝ) : Prop :=
  IntervalIntegrable (fun t => f (parameter t)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, f (parameter t)) = x

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Avg.add (ha : Avg f a) (hb : Avg g b) : Avg (fun r => f r + g r) (a+b) := by
  refine ⟨ha.1.add hb.1,?_⟩
  rw [intervalIntegral.integral_add ha.1 hb.1,ha.2,hb.2]

theorem Avg.sub (ha : Avg f a) (hb : Avg g b) : Avg (fun r => f r - g r) (a-b) := by
  refine ⟨ha.1.sub hb.1,?_⟩
  rw [intervalIntegral.integral_sub ha.1 hb.1,ha.2,hb.2]

theorem Avg.smul (ha : Avg f a) (c : ℝ) : Avg (fun r => c*f r) (c*a) := by
  refine ⟨ha.1.const_mul c,?_⟩
  rw [intervalIntegral.integral_const_mul,ha.2]

theorem Avg.replace (ha : Avg f a) (h : ∀ t, f t = g t) (e : a = b) : Avg g b := by
  rwa [← funext h,← e]

theorem on_unit (hf : ContinuousOn f (Icc (-1:ℝ) 1)) :
    IntervalIntegrable (fun t => f (parameter t)) volume 0 1 := by
  have he : ContinuousOn parameter (Icc (0:ℝ) 1) := by unfold parameter; fun_prop
  exact (hf.comp he (fun _ => parameter_mem)).intervalIntegrable_of_Icc zero_le_one

theorem Avg.on_interval (ha : Avg f a) (hg : ContinuousOn g (Icc (-1:ℝ) 1))
    (h : ∀ r ∈ Icc (-1:ℝ) 1, f r = g r) (e : a = b) : Avg g b := by
  refine ⟨on_unit hg,?_⟩
  refine Eq.trans ?_ (ha.2.trans e)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact (h _ (parameter_mem ht)).symm

theorem avg_const (c : ℝ) : Avg (fun _ => c) c := by
  exact ⟨intervalIntegrable_const,by simp⟩

theorem parameter_deriv (t : ℝ) : HasDerivAt parameter 2 t := by
  apply (((hasDerivAt_id' t).const_mul 2).sub_const 1).congr_deriv
  ring

theorem avg_power (n : ℕ) :
    Avg (fun r => r^n) ((1-(-1:ℝ)^(n+1))/(2*((n:ℝ)+1))) := by
  have hi := on_unit (f := fun r => r^n) (by fun_prop)
  have hd (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun y => parameter y^(n+1)/(2*((n:ℝ)+1))) (parameter t ^ n) t := by
    apply (((parameter_deriv t).pow (n+1)).div_const (2*((n:ℝ)+1))).congr_deriv
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,← sub_div]
  norm_num [parameter]

theorem avg_first : Avg (fun r => r) 0 := by simpa using avg_power 1
theorem avg_second : Avg (fun r => r^2) (1/3) := by convert avg_power 2 using 1; norm_num
theorem avg_third : Avg (fun r => r^3) 0 := by convert avg_power 3 using 1; norm_num
theorem avg_fourth : Avg (fun r => r^4) (1/5) := by convert avg_power 4 using 1; norm_num
theorem avg_fifth : Avg (fun r => r^5) 0 := by convert avg_power 5 using 1; norm_num

theorem avg_poly (a b c d e f : ℝ) :
    Avg (fun r => a + b*r + c*r^2 + d*r^3 + e*r^4 + f*r^5) (a+c/3+e/5) := by
  apply (((((avg_const a).add (avg_first.smul b)).add (avg_second.smul c)).add
    (avg_third.smul d)).add (avg_fourth.smul e)).add (avg_fifth.smul f) |>.replace
  · intro r; rfl
  ring

end CQC.Testing.Trial
