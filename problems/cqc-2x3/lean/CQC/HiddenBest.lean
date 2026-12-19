import CQC.HiddenTangent
import CQC.HiddenCollapse

/-! Scaling an arbitrary two-point law along the last coordinate
gives a necessary quadratic Jensen inequality. The two sharpness
statements use only interior two-point laws on a plane. -/

open Set Filter Topology CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def PairBound (T : ℝ → ℝ → ℝ) : Prop :=
  ∀ u w v y a b : ℝ, u^2+w^2 < 1 → v^2+y^2 < 1 → 0 ≤ a → 0 ≤ b → a+b = 1 →
    T (a*u+b*v) (a*w+b*y) ≤ a*T u w+b*T v y

theorem convex_of_pairs {T : ℝ → ℝ → ℝ} {c : ℝ}
    (h : PairBound T) (hl : QuadraticLimit T c) : RayConvex c := by
  intro x k _ _
  let U := fun t : ℝ => x+t
  let W := fun t : ℝ => 1+t*k
  have hu : ∀ t ∈ Ioo (-x) (1-x), U t^2 < 1 := by
    intro t ht
    have hv : U t < 1 := by unfold U; linarith [ht.2]
    have hw : 0 < U t := by unfold U; linarith [ht.1]
    nlinarith
  refine ⟨convex_Ioo _ _,?_⟩
  intro t ht r hr a b ha hb hab
  have hm := (convex_Ioo (-x) (1-x)) ht hr ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  have ht' := hu t ht
  have hr' := hu r hr
  have hm' := hu _ hm
  have h₁ := hl _ (W t) ht'
  have h₂ := hl _ (W r) hr'
  have h₃ := hl _ (W (a*t+b*r)) hm'
  apply le_of_tendsto_of_tendsto h₃ ((h₁.const_mul a).add (h₂.const_mul b))
  filter_upwards [eventually_small ht' (W t),eventually_small hr' (W r)] with e he₁ he₂
  have h₀ := h (U t) (e*W t) (U r) (e*W r) a b he₁ he₂ ha hb hab
  have hv : a*U t+b*U r = U (a*t+b*r) := by
    unfold U
    linear_combination x*hab
  have hw : a*(e*W t)+b*(e*W r) = e*W (a*t+b*r) := by
    unfold W
    linear_combination e*hab
  rw [hv,hw] at h₀
  simpa only [add_div,mul_div_assoc] using (div_le_div_of_nonneg_right h₀ (sq_nonneg e))

def pairLaw (u w v y a b : ℝ) (hu : u^2+w^2 < 1) (hv : v^2+y^2 < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    ClosedLaw (Fin 2) (a*u+b*v) 0 (a*w+b*y) where
  p := ![a,b]
  u := ![u,v]
  v := ![0,0]
  w := ![w,y]
  pos := by intro i; fin_cases i <;> simp [ha,hb]
  mass := by simpa [Fin.sum_univ_succ] using hab
  first := by simp [Fin.sum_univ_succ]
  second := by simp [Fin.sum_univ_succ]
  third := by simp [Fin.sum_univ_succ]
  ball := by intro i; fin_cases i <;> simp [hu.le,hv.le]

def GainFor (c : ℝ) : Prop :=
  ∀ x y : ℝ, ∀ Q : ClosedLaw (Fin 2) x 0 y,
    c * (holevo Q.p (fun i => Q.v i^2+Q.w i^2) (0^2+y^2) -
         holevo Q.p (fun i => Q.v i^2) (0^2)) ≤
    holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+0^2+y^2) -
    holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+0^2)

def CostFor (c : ℝ) : Prop :=
  ∀ x y : ℝ, ∀ Q : ClosedLaw (Fin 2) x 0 y,
    c*((∑ i, Q.p i*(Q.w i^2*f (Q.v i^2))) - y^2*f (0^2)) ≤
      2*(holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+0^2+y^2) -
        holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+0^2))

theorem gain_pairs {c : ℝ} (hc : GainFor c) : PairBound (axisGain c) := by
  intro u w v y a b hu hv ha hb hab
  have ht := hc _ _ (pairLaw u w v y a b hu hv ha hb hab)
  simp [pairLaw,holevo,Fin.sum_univ_succ] at ht
  simp only [axisGain,increment,zero_add]
  linarith only [ht]

theorem cost_pairs {c : ℝ} (hc : CostFor c) : PairBound (axisCost c) := by
  intro u w v y a b hu hv ha hb hab
  have ht := hc _ _ (pairLaw u w v y a b hu hv ha hb hab)
  have h₀ : f 0 = 1 := by norm_num [f,H]
  simp [pairLaw,holevo,Fin.sum_univ_succ,h₀] at ht
  unfold axisCost increment
  linarith only [ht]

theorem sharp_gain : IsGreatest {c : ℝ | GainFor c} cStar :=
  ⟨fun _ _ Q => discarded_coordinate Q,fun c hc =>
    ray_bound (convex_of_pairs (gain_pairs hc) (gain_limit c))⟩

theorem sharp_cost : IsGreatest {c : ℝ | CostFor c} cStar :=
  ⟨fun _ _ Q => weighted_coordinate Q,fun c hc =>
    ray_bound (convex_of_pairs (cost_pairs hc) (cost_limit c))⟩

end CQC.Hidden
