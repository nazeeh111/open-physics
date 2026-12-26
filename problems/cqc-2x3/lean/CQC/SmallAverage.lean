import CQC.HiddenQuadratic

/-! Uniform averages in the variable s = t². We keep t in the
probability space and evaluate each polynomial moment exactly. -/
noncomputable section
namespace CQC.Small
open MeasureTheory CQC.MomentLift

def Mean (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable (fun t : UnitParam => f (t.val^2)) law ∧
    (∫ t : UnitParam, f (t.val^2) ∂law) = a

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem unit_square (t : UnitParam) : t.val^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ t.property.1 t.property.2 2⟩

theorem Mean.mk (hf : ContinuousOn f (Set.Icc (0:ℝ) 1)) :
    Mean f (∫ t : UnitParam, f (t.val^2) ∂law) := by
  have he : Continuous (fun t : UnitParam => f (t.val^2)) :=
    hf.comp_continuous (by fun_prop) unit_square
  exact ⟨he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),rfl⟩

theorem Mean.add (hf : Mean f a) (hg : Mean g b) : Mean (fun s => f s+g s) (a+b) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1,hf.2,hg.2]

theorem Mean.sub (hf : Mean f a) (hg : Mean g b) : Mean (fun s => f s-g s) (a-b) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  rw [integral_sub hf.1 hg.1,hf.2,hg.2]

theorem Mean.scale (hf : Mean f a) (c : ℝ) : Mean (fun s => c*f s) (c*a) :=
  ⟨hf.1.const_mul c,by rw [integral_const_mul,hf.2]⟩

theorem Mean.times (hf : Mean f a) (c : ℝ) : Mean (fun s => f s*c) (a*c) :=
  ⟨hf.1.mul_const c,by rw [integral_mul_const,hf.2]⟩

theorem Mean.replace (hf : Mean f a) (he : ∀ s, f s = g s) (h : a = b) : Mean g b := by
  rwa [← funext he,← h]

theorem Mean.mono (hf : Mean f a) (hg : Mean g b)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, f s ≤ g s) : a ≤ b := by
  rw [← hf.2,← hg.2]
  exact integral_mono hf.1 hg.1 (fun t => h _ (unit_square t))

theorem mean_const (c : ℝ) : Mean (fun _ => c) c := ⟨integrable_const _,by simp⟩

theorem mean_power (n : ℕ) : Mean (fun s => s^n) (1/(2*(n:ℝ)+1)) := by
  refine ⟨(Mean.mk (f := fun s => s^n) (by fun_prop)).1,?_⟩
  simp only [← pow_mul,unit_power,Nat.cast_mul,Nat.cast_ofNat]

theorem mean_one : Mean id (1/3) := by
  apply (mean_power 1).replace
  · intro s; simp
  norm_num

theorem mean_two : Mean (fun s => s^2) (1/5) := by
  apply (mean_power 2).replace (fun _ => rfl)
  norm_num

theorem mean_three : Mean (fun s => s^3) (1/7) := by
  apply (mean_power 3).replace (fun _ => rfl)
  norm_num

end CQC.Small
