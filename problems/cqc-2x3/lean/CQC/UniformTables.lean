import CQC.UniformCuts

/-!
The simultaneous comparison of Section 4 for two finite conditional
laws, including zero weights. The normalized coordinates are
X = (u-x)/a, Z = (v-z)/b, g = p/k_Z and k = k_X p. In these coordinates
D/(x z k) = X + r Z + g r X Z. We keep the common plane estimate and
the matrix estimate of the cubic term on R as explicit inputs.
-/

noncomputable section
namespace CQC.UniformTables
open Finset

variable {ι : Type*} [Fintype ι] {w X Z : ι → ℝ}
variable {a b e f r g m : ℝ}

def residual (r g x z : ℝ) := x + r*z + g*r*x*z

/-- The weighted Cauchy inequality in the form used in the proof. -/
theorem pairing (hw : ∀ i, 0 ≤ w i) (ha : 0 < a) (hb : 0 < b)
    (hx : ∑ i, w i * X i ^ 2 ≤ a^2) (hz : ∑ i, w i * Z i ^ 2 ≤ b^2) :
    -(a*b) ≤ ∑ i, w i * X i * Z i ∧ (∑ i, w i * X i * Z i) ≤ a*b := by
  have h₁ (i : ι) :
      0 ≤ b^2*(w i*X i^2) + 2*a*b*(w i*X i*Z i) + a^2*(w i*Z i^2) := by
    convert mul_nonneg (hw i) (sq_nonneg (b*X i+a*Z i)) using 1
    ring
  have h₂ (i : ι) :
      0 ≤ b^2*(w i*X i^2) - 2*a*b*(w i*X i*Z i) + a^2*(w i*Z i^2) := by
    convert mul_nonneg (hw i) (sq_nonneg (b*X i-a*Z i)) using 1
    ring
  have t := sum_nonneg (s := univ) fun i _ => h₁ i
  have u := sum_nonneg (s := univ) fun i _ => h₂ i
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at t u
  have p := mul_le_mul_of_nonneg_left hx (sq_nonneg b)
  have q := mul_le_mul_of_nonneg_left hz (sq_nonneg a)
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
    linarith only [t,p,q]
  · apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
    linarith only [u,p,q]

/-- Expanded form of the pointwise tangent estimate. Zero plane
values are allowed when the product also vanishes. -/
theorem local_plane {d l u F k v : ℝ}
    (hl : 0 ≤ l) (hh : l ≤ 2*d) (ht : u^2 ≤ F*l)
    (hf : 0 ≤ F) (hc : k*v = u-l) :
    k^2*v^2 ≤ 2*d*(F+l-2*u) := by
  have z : 0 ≤ F+l-2*u := by
    by_contra! h
    have h₂ := mul_pos (sub_pos.mpr h) (show 0 < 2*u+F+l by linarith)
    linarith only [h₂,ht,sq_nonneg (F-l)]
  have w₁ := mul_le_mul_of_nonneg_right hh z
  rw [← mul_pow,hc]
  linarith only [w₁,ht]

/-- Sum of the local estimates using mean one for the plane.
The product u is the original product of the two conditional
means divided by x z. -/
theorem tangent {D u l F : ι → ℝ} {k d p q : ℝ}
    (hk : 0 < k) (hd : 0 ≤ d) (hw : ∀ i, 0 ≤ w i)
    (hu : ∑ i, w i*u i = 1+p*q*(∑ i, w i*X i*Z i))
    (hl : ∑ i, w i*l i = 1) (hf : ∑ i, w i*F i ≤ 1)
    (hs : ∀ i, k^2*D i^2 ≤ 2*d*(F i+l i-2*u i))
    (hr : d*p*q = r*k^2) :
    ∑ i, w i*D i^2 ≤ -(4*r)*(∑ i, w i*X i*Z i) := by
  have pt (i : ι) : k^2*(w i*D i^2) ≤
      2*d*(w i*F i+w i*l i-2*(w i*u i)) := by
    convert mul_le_mul_of_nonneg_left (hs i) (hw i) using 1 <;> ring
  have v := sum_le_sum (s := univ) fun i _ => pt i
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,hl,hu] at v
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  have t := congrArg (fun b : ℝ => b*(∑ i, w i*X i*Z i)) hr
  change d*p*q*(∑ i, w i*X i*Z i) = r*k^2*(∑ i, w i*X i*Z i) at t
  linarith only [v,t,mul_le_mul_of_nonneg_left hf hd]

structure Law (ι : Type*) [Fintype ι] (a b r g : ℝ) where
  w : ι → ℝ
  X : ι → ℝ
  Z : ι → ℝ
  wpos : ∀ i, 0 ≤ w i
  secondX : ∑ i, w i*X i^2 = a^2
  secondZ : ∑ i, w i*Z i^2 = b^2
  energy : ∑ i, w i*(residual r g (X i) (Z i))^2 ≤ -(4*r)*(∑ i, w i*X i*Z i)

theorem residual_bound (t : Law ι a b r g) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) :
    ∑ i, t.w i*(residual r g (t.X i) (t.Z i))^2 ≤ 4*r*a*b := by
  have z := (pairing t.wpos ha hb t.secondX.le t.secondZ.le).1
  linarith only [t.energy,mul_le_mul_of_nonneg_left z hr.le]

theorem fourth (t : Law ι e 1 r g) (hm : 0 < m)
    (hw : ∀ i, t.w i ≠ 0 → m^2 ≤ t.w i) :
    ∑ i, t.w i*(t.Z i^2)^2 ≤ (1/m)^2 := by
  have q (i : ι) : t.w i*(t.Z i^2)^2 ≤ (1/m)^2*(t.w i*t.Z i^2) := by
    by_cases h : t.w i = 0
    · simp [h]
    have k := single_le_sum
      (s := univ) (f := fun j => t.w j*t.Z j^2)
      (fun j _ => mul_nonneg (t.wpos j) (sq_nonneg _)) (mem_univ i)
    change t.w i*t.Z i^2 ≤ ∑ j, t.w j*t.Z j^2 at k
    rw [t.secondZ] at k
    have z : t.Z i^2 ≤ (1/m)^2 := by
      rw [div_pow]
      apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
      linarith only [mul_le_mul_of_nonneg_right (hw i h) (sq_nonneg (t.Z i)),k]
    linarith only [mul_le_mul_of_nonneg_left z (mul_nonneg (t.wpos i) (sq_nonneg (t.Z i)))]
  have h := sum_le_sum (s := univ) fun i _ => q i
  simpa only [← mul_sum,t.secondZ,one_pow,mul_one] using h

theorem first (t : Law ι e 1 r g) (he : 0 < e) (hg : 0 ≤ g)
    (hr : 0 < r) (hm : 0 < m) (hw : ∀ i, t.w i ≠ 0 → m^2 ≤ t.w i) :
    r ≤ e + g*e*r/m + 2*Real.sqrt (e*r) := by
  let v := Real.sqrt (e*r)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have v2 : v^2 = e*r := Real.sq_sqrt (by positivity)
  have h := residual_bound t he zero_lt_one hr
  have c := (pairing t.wpos he zero_lt_one t.secondX.le t.secondZ.le).1
  have q := (pairing (Z := fun i => t.Z i^2) t.wpos he
    (show 0 < 1/m by positivity) t.secondX.le (fourth t hm hw)).1
  have k : ∑ i, t.w i*(residual r g (t.X i) (t.Z i))^2 ≤ (2*v)^2 := by
    linarith only [h,v2]
  have u := (pairing (X := fun i => residual r g (t.X i) (t.Z i)) t.wpos
    (show 0 < 2*v by positivity) zero_lt_one k t.secondZ.le).2
  have expand (i : ι) :
      t.w i*residual r g (t.X i) (t.Z i)*t.Z i =
      t.w i*t.X i*t.Z i + r*(t.w i*t.Z i^2) + g*r*(t.w i*t.X i*t.Z i^2) := by
    unfold residual
    ring
  simp only [expand,sum_add_distrib,← mul_sum,t.secondZ] at u
  change r ≤ e + g*e*r/m + 2*v
  rw [div_eq_mul_inv]
  simp only [one_div] at q
  linarith only [u,c,mul_le_mul_of_nonneg_left q (show 0 ≤ g*r by positivity)]

theorem second (t : Law ι 1 f r g) (hf : 0 < f) (hr : 0 < r)
    (hc : -(g*r/m+2*Real.sqrt (f*r)) ≤ g*r*(∑ i, t.w i*t.Z i*t.X i^2)) :
    1 ≤ f*r + g*r/m + 4*Real.sqrt (f*r) := by
  let v := Real.sqrt (f*r)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have v2 : v^2 = f*r := Real.sq_sqrt (by positivity)
  have h := residual_bound t zero_lt_one hf hr
  have c := (pairing t.wpos zero_lt_one hf t.secondX.le t.secondZ.le).1
  have k : ∑ i, t.w i*(residual r g (t.X i) (t.Z i))^2 ≤ (2*v)^2 := by
    linarith only [h,v2]
  have u := (pairing (X := fun i => residual r g (t.X i) (t.Z i)) t.wpos
    (show 0 < 2*v by positivity) zero_lt_one k t.secondX.le).2
  have expand (i : ι) :
      t.w i*residual r g (t.X i) (t.Z i)*t.X i =
      t.w i*t.X i^2 + r*(t.w i*t.X i*t.Z i) + g*r*(t.w i*t.Z i*t.X i^2) := by
    unfold residual
    ring
  simp only [expand,sum_add_distrib,← mul_sum,t.secondX] at u
  change -(g*r/m+2*v) ≤ _ at hc
  change 1 ≤ f*r + g*r/m + 4*v
  linarith only [u,hc,mul_le_mul_of_nonneg_left c hr.le]

/-- Strict separation of the conditional deviations from the two laws.
One cubic estimate on the R table is a hypothesis from Section 4. -/
theorem separation {κ : Type*} [Fintype κ] (Q : Law ι e 1 r g) (R : Law κ 1 f r g)
    (he : 0 < e) (hf : 0 < f) (hf' : f ≤ 113/100)
    (hr : 0 < r) (hg : 0 ≤ g) (hg' : g ≤ 25)
    (hm : 0 < m) (hm' : m^2 ≤ 1/2)
    (hw : ∀ i, Q.w i ≠ 0 → m^2 ≤ Q.w i)
    (hc : -(g*r/m+2*Real.sqrt (f*r)) ≤ g*r*(∑ i, R.w i*R.Z i*R.X i^2)) :
    m < 360*e :=
  UniformCuts.compare he hr hm hm' hf' hg' (le_of_eq (Real.sq_sqrt (by positivity)))
    (le_of_eq (Real.sq_sqrt (by positivity))) (first Q he hg hr hm hw) (second R hf hr hc)

end CQC.UniformTables
