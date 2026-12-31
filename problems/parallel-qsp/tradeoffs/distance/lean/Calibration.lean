import Endpoints

/-! # Calibrating an ordinary root to a prescribed endpoint ratio -/

noncomputable section
namespace Ordinary

def residual (b β a : ℝ) : ℝ :=
  (1+a)^2 + b^2 - β^2 * ((1-a)^2 + b^2)

theorem residual_strict {a c : ℝ} (b β : ℝ) (ha : 0 ≤ a)
    (hc : c ≤ 1/2) (hlt : a < c) : residual b β a < residual b β c := by
  have p : (1+a)^2 < (1+c)^2 := by nlinarith
  have q : (1-c)^2+b^2 ≤ (1-a)^2+b^2 := by nlinarith
  unfold residual
  linarith [mul_le_mul_of_nonneg_left q (sq_nonneg β)]

theorem ratio_eq {a b β : ℝ} (ha : a ≤ 1/2) (hβ : 1 ≤ β) :
    weight ⟨a,b⟩ = β ↔ residual b β a = 0 := by
  let z : ℂ := ⟨a,b⟩
  have d : 0 < ‖(1:ℂ) - z‖ := by
    have h := Complex.abs_re_le_norm (1-z)
    rw [Complex.sub_re, Complex.one_re] at h
    change |1-a| ≤ _ at h
    linarith [le_abs_self (1-a)]
  have e : ‖(-1:ℂ)-z‖^2 = (1+a)^2 + b^2 := by
    have g := dist_square (-1) z
    rw [Complex.ofReal_neg, Complex.ofReal_one] at g
    rw [g]
    change (-1-a)^2+b^2 = _
    ring
  have f : ‖(1:ℂ)-z‖^2 = (1-a)^2 + b^2 := by
    have g := dist_square 1 z
    rw [Complex.ofReal_one] at g
    exact g
  change ‖(-1:ℂ)-z‖ / ‖1-z‖ = β ↔ _
  rw [div_eq_iff d.ne', residual, ← e, ← f, ← mul_pow, sub_eq_zero]
  constructor
  · intro h
    rw [h]
  · intro h
    have nn := mul_nonneg (zero_le_one.trans hβ) d.le
    exact le_antisymm (le_of_sq_le_sq h.le nn) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-- Every permitted vertical coordinate admits a unique horizontal position. -/
theorem calibrate {s β b : ℝ} (h : 6 ≤ s) (hb : |b| ≤ 1)
    (hl : 1 ≤ β) (hu : β ≤ B s) :
    ∃! a : ℝ, Regular s ⟨a,b⟩ ∧ weight ⟨a,b⟩ = β := by
  have hβ : β ≤ 3/2 := hu.trans (B_le h)
  have start : residual b β 0 ≤ 0 := by
    have l : 1 ≤ β^2 := by nlinarith
    unfold residual
    nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg b)]
  have finish : 0 ≤ residual b β (1/2) := by
    obtain ⟨bl,bu⟩ := abs_le.mp hb
    have u : β^2 ≤ (3/2:ℝ)^2 := by nlinarith
    have v := mul_le_mul_of_nonneg_right u (sq_nonneg b)
    unfold residual
    nlinarith
  have cont : Continuous (residual b β) := by unfold residual; fun_prop
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (residual b β 0) (residual b β (1/2))
      from ⟨start,finish⟩)
  have e := (ratio_eq ha.2 hl).mpr he
  refine ⟨a, ⟨⟨ha.1,ha.2,hb,e.le.trans hu⟩,e⟩, ?_⟩
  rintro c ⟨hc,eq⟩
  have ec := (ratio_eq (a := c) hc.2.1 hl).mp eq
  rcases lt_trichotomy c a with lt | eq | gt
  · have bad := residual_strict b β (a := c) hc.1 ha.2 lt
    linarith
  · exact eq
  · have bad := residual_strict b β (c := c) ha.1 hc.2.1 gt
    linarith

/-- Rational u and v keep the horizontal position and squared height rational. -/
theorem rational_curve {s β u v : ℝ} (hs : 6 ≤ s) (hl : 1 ≤ β) (hu : β ≤ B s)
    (eu : u = (β-1)/(β+1)) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let b := Real.sqrt (v*(1-(1+v)*u^2))
    Regular s ⟨(1+v)*u,b⟩ ∧ weight ⟨(1+v)*u,b⟩ = β := by
  have hβ := hu.trans (B_le hs)
  have p : 0 < β+1 := by linarith
  have e := (eq_div_iff p.ne').mp eu
  have lo : 0 ≤ u := by rw [eu]; exact div_nonneg (by linarith) p.le
  have hi : u ≤ 1/5 := by rw [eu, div_le_iff₀ p]; linarith
  have uu : u^2 ≤ 1/25 := by nlinarith
  have d : 0 ≤ 1-(1+v)*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hv' (sq_nonneg u)]
  have em := Real.sq_sqrt (mul_nonneg hv d)
  have bnd : v*(1-(1+v)*u^2) ≤ 1 := by
    have p' : 0 ≤ (1+v)*u^2 := by positivity
    nlinarith [mul_nonneg hv p']
  have babs : |Real.sqrt (v*(1-(1+v)*u^2))| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  have ha : (1+v)*u ≤ 1/2 := by nlinarith
  have id : β*(1-u) = 1+u := by linarith
  have eqn : residual (Real.sqrt (v*(1-(1+v)*u^2))) β ((1+v)*u) = 0 := by
    unfold residual
    rw [em]
    calc
      _ = (1+v)*((1+u)^2 - (β*(1-u))^2) := by ring
      _ = 0 := by rw [id]; ring
  have ew := (ratio_eq ha hl).mpr eqn
  exact ⟨⟨mul_nonneg (by linarith) lo,ha,babs,ew.le.trans hu⟩,ew⟩

end Ordinary
