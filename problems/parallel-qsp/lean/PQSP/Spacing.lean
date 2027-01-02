import PQSP.Probes

/-!
Integer choices in the comparison of two local windows.

The variables a and b are the two local population exponents. In
units of log degree, the two opposite prices have sum a+b. The
initial position in one arithmetic progression is x. Moving two
signs at one end changes this position by 2*(1-a) or 2*(1-b).
Reversing which monic factor has the smaller bound gives the
additional shift by a.

The analytic estimates which supply the prices are separate.
-/
noncomputable section
namespace PQSP.Spacing

def Miss (lo hi x step : ℝ) : Prop :=
  ∀ j : ℤ, ¬ (lo < x + j * step ∧ x + j * step < hi)

theorem next_step (x lo : ℝ) {step : ℝ} (hp : 0 < step) :
    ∃ j : ℤ, lo < x + j * step ∧ x + j * step ≤ lo + step := by
  let z := (lo-x)/step
  have h := (le_div_iff₀ hp).mp (Int.floor_le z)
  have k := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one z)
  refine ⟨⌊z⌋ + 1,?_⟩
  push_cast
  constructor <;> linarith

theorem width {lo hi x step : ℝ} (hp : 0 < step) (miss : Miss lo hi x step) :
    hi-lo ≤ step := by
  obtain ⟨j,h₁,h₂⟩ := next_step x lo hp
  by_contra! h
  exact miss j ⟨h₁,by linarith⟩

theorem endpoint {lo hi x step : ℝ} (hp : 0 < step) (hl : hi-lo = step)
    (miss : Miss lo hi x step) :
    ∃ j : ℤ, x + j * step = hi := by
  obtain ⟨j,h₁,h₂⟩ := next_step x lo hp
  refine ⟨j, le_antisymm (by linarith) ?_⟩
  exact le_of_not_gt fun h => miss j ⟨h₁,h⟩

theorem same {a b x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1)
    (hl : 0 < a → Miss (a+b-1) 1 x (2*(1-a)))
    (hr : 0 < b → Miss (a+b-1) 1 x (2*(1-b))) :
    a = b := by
  rcases lt_trichotomy a b with h|h|h
  · linarith [width (by linarith) (hr (ha.trans_lt h))]
  · exact h
  · linarith [width (by linarith) (hl (hb.trans_lt h))]

theorem shift {lo hi x step b : ℝ} (hp : 0 < step) (hl : hi-lo=step)
    (h₁ : Miss lo hi x step) (h₂ : Miss lo hi (x+b) step) :
    ∃ j : ℤ, b = j * step := by
  obtain ⟨i,hi'⟩ := endpoint hp hl h₁
  obtain ⟨k,hk⟩ := endpoint hp hl h₂
  refine ⟨i-k, ?_⟩
  push_cast
  linarith

/-- If neither orientation lets a progression enter the open interval,
both scale exponents agree and lie in the specified countable set. -/
theorem restriction {a b x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hn : 0 < a+b)
    (hl : 0 < a → Miss (a+b-1) 1 x (2*(1-a)))
    (hr : 0 < b → Miss (a+b-1) 1 x (2*(1-b)))
    (ht : 0 < a → Miss (a+b-1) 1 (x+a) (2*(1-a))) :
    a=b ∧ ∃ j : ℤ, 1 ≤ j ∧ a = 2*j/(2*j+1 : ℝ) := by
  have he := same ha ha' hb hb' hl hr
  have hap : 0 < a := by linarith
  have hs : 0 < 2*(1-a) := by linarith
  obtain ⟨j,hj⟩ := shift hs (by linarith) (hl hap) (ht hap)
  have hjp : 0 < (j:ℝ) := by
    by_contra! h
    exact (not_le_of_gt hap) (hj.trans_le (mul_nonpos_of_nonpos_of_nonneg h hs.le))
  have hjz : 0 < j := by exact_mod_cast hjp
  refine ⟨he,j,by omega,?_⟩
  rw [eq_div_iff (show (2*j+1:ℝ) ≠ 0 by positivity)]
  linarith

theorem first {a b x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) (hn : 0 < a+b)
    (hl : 0 < a → Miss (a+b-1) 1 x (2*(1-a)))
    (hr : 0 < b → Miss (a+b-1) 1 x (2*(1-b)))
    (ht : 0 < a → Miss (a+b-1) 1 (x+a) (2*(1-a))) :
    2/3 ≤ a ∧ 2/3 ≤ b := by
  obtain ⟨he,j,hj,h⟩ := restriction ha ha' hb hb' hn hl hr ht
  have hp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj' : (0:ℝ) < j := by linarith
  have hlower : (2:ℝ)/3 ≤ a := by
    rw [h,le_div_iff₀ (by positivity)]
    linarith
  exact ⟨hlower,he ▸ hlower⟩

theorem strict {a b t : ℝ} (ha : a < 1) (hb : b < 1)
    (h₁ : a+b-1 < t) (h₂ : t < 1) :
    max (max a b) (max t (a+b-t)) < 1 :=
  max_lt (max_lt ha hb) (max_lt h₂ (by linarith))

/-- No integer multiple of the full step is strictly between its ends. -/
theorem missed {x step : ℝ} (hp : 0 < step) : Miss x (x+step) x step := by
  intro j hj
  by_cases h : j ≤ 0
  · have h' : (j:ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg h' hp.le]
  · have h' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right h' hp.le]

/-- The local step argument by itself cannot rule out the first case. -/
theorem boundary : Miss (1/3) 1 (1/3) (2/3) ∧ Miss (1/3) 1 1 (2/3) := by
  have h := missed (x := 1/3) (by norm_num : (0:ℝ)<2/3)
  norm_num at h
  refine ⟨h,?_⟩
  intro j hj
  have k := h (j+1)
  push_cast at k
  exact k ⟨by linarith [hj.1],by linarith [hj.2]⟩

/-- Decomposing the per-root loss before applying the logarithm. -/
theorem distance {x y w : ℝ} (h : 0 < w) :
    1-((x-y)^2+(w-y^2))/w =
      (x*(1-x)+2*x*y-x)/w := by
  field_simp
  ring

theorem distance_right {x y w : ℝ} (h : 0 < w) :
    1-((x-y)^2+(w-(1-y)^2))/w =
      (x*(1-x)+(1-x)*(1-2*y))/w := by
  field_simp
  ring

theorem root_loss {u : ℝ} (hu : 0 < u) :
    1-u^2 ≤ -2 * Real.log u := by
  have h := Real.log_le_sub_one_of_pos (pow_pos hu 2)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

/-- Combine the four normalized window prices before taking a maximum. -/
theorem price_bound {a b x y s u v r t : ℝ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hxy : x*y = 1)
    (hs : s = a*b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (ht : 0 ≤ t)
    (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    max (a*x*u) (b*v) * max (a*y*r) (b*t) ≤
      max (max (u*r) (v*t)) (max (s*x*u*t) (s*y*v*r)) := by
  have h₁ : a*x*u*(a*y*r) ≤ u*r := by
    calc
      _ = a*a*(x*y)*(u*r) := by ring
      _ ≤ u*r := by
        rw [hxy,mul_one]
        exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left ha' ha).trans ha)
  have h₂ : b*v*(b*t) ≤ v*t := by
    calc
      _ = b*b*(v*t) := by ring
      _ ≤ v*t := mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left hb' hb).trans hb)
  rcases le_total (a*x*u) (b*v) with f|f <;>
    rcases le_total (a*y*r) (b*t) with g|g
  · rw [max_eq_right f, max_eq_right g]
    exact h₂.trans ((le_max_right _ _).trans (le_max_left _ _))
  · rw [max_eq_right f, max_eq_left g]
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    rw [hs]
    exact le_of_eq (by ring)
  · rw [max_eq_left f, max_eq_right g]
    apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
    rw [hs]
    exact le_of_eq (by ring)
  · rw [max_eq_left f, max_eq_left g]
    exact h₁.trans ((le_max_left _ _).trans (le_max_left _ _))

end PQSP.Spacing
