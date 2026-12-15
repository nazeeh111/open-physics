import Cloning.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-! # Weighting the Schmidt coordinates

A Gram representation of the localization kernel using real finite sums,
including a common direction for all null coordinates. No integral is
needed. The other results check scalar steps of the transfer proof. -/

namespace Cloning.Localization
noncomputable section

private theorem cauchyGram {I : Type} [DecidableEq I] (s : Finset I) (x : I → ℝ)
    (pos : ∀ i ∈ s, 0 < x i) :
    ∃ (n : ℕ) (v : I → Fin n → ℝ), ∀ i ∈ s, ∀ j ∈ s,
      (∑ l, v i l * v j l) = 1 / (x i + x j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ _ => 0, ?_⟩
    simp
  | @insert a s _ha ih =>
    have hp : 0 < x a := pos a (Finset.mem_insert_self _ _)
    obtain ⟨n, v, hv⟩ := ih (fun i hi => pos i (Finset.mem_insert_of_mem hi))
    let t (i : I) := (x i - x a) / (x i + x a)
    let r (i : I) := Real.sqrt (2*x a) / (x i + x a)
    refine ⟨n+1, fun i => Fin.cons (r i) (fun l => t i * v i l), ?_⟩
    intro i hi j hj
    have p := pos i hi
    have q := pos j hj
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have e : ∀ l, t i * v i l * (t j * v j l) = t i * t j * (v i l * v j l) :=
      fun _ => by ring
    simp_rw [e]
    rw [← Finset.mul_sum]
    have f : t i * t j * (∑ l, v i l * v j l) = t i * t j * (1 / (x i + x j)) := by
      by_cases h : i = a
      · subst i; simp [t]
      by_cases k : j = a
      · subst j; simp [t]
      rw [hv i (Finset.mem_of_mem_insert_of_ne hi h) j (Finset.mem_of_mem_insert_of_ne hj k)]
    rw [f]
    unfold r t
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity)]
    have hx : 0 < x i + x a := by positivity
    have hy : 0 < x j + x a := by positivity
    have hz : 0 < x i + x j := by positivity
    field_simp
    ring

def weight (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 1 else 4*x*y/(x+y)^2

/-- The first term is the extra null direction. -/
theorem gram {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ (n : ℕ) (w : I → ℝ) (v : I → Fin n × Fin n → ℝ), ∀ i j,
      w i * w j + ∑ l, v i l * v j l = weight (x i) (x j) := by
  classical
  let s := Finset.univ.filter fun i => 0 < x i
  obtain ⟨n,u,hu⟩ := cauchyGram s x (by simp [s])
  refine ⟨n, fun i => if x i = 0 then 1 else 0,
    fun i l => 2*x i*(u i l.1 * u i l.2), ?_⟩
  intro i j
  by_cases hi : x i = 0
  · by_cases hj : x j = 0 <;> simp [hi,hj,weight]
  by_cases hj : x j = 0
  · simp [hi,hj,weight]
  have hp := lt_of_le_of_ne (hx i) (Ne.symm hi)
  have hq := lt_of_le_of_ne (hx j) (Ne.symm hj)
  have h := hu i (by simp [s,hp]) j (by simp [s,hq])
  simp only [weight,hi,hj, false_and, if_false, zero_mul, zero_add, Fintype.sum_prod_type]
  have e : ∀ a b, 2*x i*(u i a*u i b)*(2*x j*(u j a*u j b)) =
      4*x i*x j*(u i a*u j a)*(u i b*u j b) := fun _ _ => by ring
  simp_rw [e, ← Finset.mul_sum, h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h]
  have hsum : 0 < x i + x j := by positivity
  field_simp
  ring

theorem unit {x : ℝ} : weight x x = 1 := by
  by_cases h : x = 0
  · simp [weight, h]
  have hh : x+x ≠ 0 := by intro e; apply h; linarith
  simp only [weight,h,false_and,if_false]
  exact (div_eq_iff (pow_ne_zero 2 hh)).mpr (by ring)

theorem interval {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ weight x y ∧ weight x y ≤ 1 ∧
    weight x y * (x^2+y^2) ≤ 4*x*y := by
  by_cases e : x = 0 ∧ y = 0
  · simp [weight,e.1,e.2]
  have p : 0 < x+y := by
    by_contra! h
    exact e ⟨by linarith, by linarith⟩
  rw [weight,if_neg e]
  have b : 0 < (x+y)^2 := by positivity
  refine ⟨by positivity, (div_le_iff₀ b).mpr ?_, ?_⟩
  · nlinarith [sq_nonneg (x-y)]
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ b).mpr
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- The plus and minus norms for a pair of transposed blocks. -/
theorem parity {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hplus : v ≤ u) :
    (1-weight x y)*((x^2+y^2)*u+2*x*y*v) ≤ (x^2+y^2)*u-2*x*y*v := by
  by_cases e : x = 0 ∧ y = 0
  · simp [e.1,e.2]
  have p : 0 < x+y := by
    by_contra! h
    exact e ⟨by linarith, by linarith⟩
  have g := (interval hx hy).2.1
  have good : 0 ≤ (2-weight x y)*2*x*y := by
    have a : 0 ≤ 2-weight x y := by linarith
    positivity
  have eq : (1-weight x y)*((x^2+y^2)*u+2*x*y*u) =
      (x^2+y^2)*u-2*x*y*u := by
    rw [weight,if_neg e]
    field_simp
    ring
  linarith only [eq,mul_le_mul_of_nonneg_left hplus good]

/-- Pay the localization loss with the antisymmetric square. -/
theorem remainder {g r u f b : ℝ} (hg : 0 ≤ g) (h : g ≤ 1)
    (hr : r^2 = 2-g) (hb : 5/4 ≤ b) :
    (u+r*f)^2-(1-g+b)*u^2 ≤ 5*f^2 := by
  have ha : 0 < 5/4-g := by linarith
  have hq : 0 ≤ (1-g)*(7/4+g) := mul_nonneg (by linarith) (by linarith)
  have hc : (u+r*f)^2-(1-g+5/4)*u^2 ≤ 5*f^2 := by
    apply le_of_mul_le_mul_left _ ha
    have e := sq_nonneg ((5/4-g)*u-r*f)
    have t := mul_nonneg hq (sq_nonneg f)
    have z := congrArg (fun y : ℝ => (9/4-g)*f^2*y) hr
    dsimp at z
    linarith only [e,t,z]
  linarith only [hc,mul_le_mul_of_nonneg_right hb (sq_nonneg u)]

theorem high {x : ℝ} (h : 1/2 ≤ x) (u : x ≤ 1) :
    2*(1-Real.sqrt x) ≤ (20/17)*(1-x) := by
  have e := Real.sq_sqrt (show 0 ≤ x by linarith)
  have z := Real.sqrt_nonneg x
  have a : 7/10 ≤ Real.sqrt x := by nlinarith
  have b : Real.sqrt x ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem opposite {x y : ℝ} (hx : 1/2 ≤ x) (hy : y ≤ 1/2) :
    1/2 ≤ x+y-2*x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem active {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (ux : x ≤ 1) (uy : y ≤ 1) :
    (2-x-y)/2 ≤ x+y-2*x*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr uy) (sub_nonneg.mpr hx)]

theorem constants {d h γ u z a b : ℝ} (hd : 2 ≤ d) (hh : 0 ≤ h) (h8 : h ≤ 8/13)
    (hg : γ ≤ d/2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u^2 ≤ (20/17)*d*a) (hz : z^2 ≤ d*b) :
    h*((8+4*d)*u^2+12*u*z+(6+2/d)*z^2)+4*γ*b ≤ 7*d^2*(a+b) := by
  have hd0 : 0 < d := by linarith
  have hm : 2/d ≤ 1 := (div_le_iff₀ hd0).mpr (by linarith)
  have h1 : (8+4*d)*u^2+12*u*z+(6+2/d)*z^2 ≤ (11+4*d)*u^2+19*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg z),sq_nonneg (u-2*z)]
  have q : 0 ≤ (11+4*d)*u^2+19*z^2 := by positivity
  have h2 : (8/13)*(11+4*d)*((20/17)*d*a) ≤ 7*d^2*a := by
    linarith only [mul_nonneg (show 0 ≤ d-2 by linarith) (show 0 ≤ d*a by positivity),
      show 0 ≤ d*a by positivity]
  have h3 : ((8/13)*19+2)*(d*b) ≤ 7*d^2*b := by
    linarith only [mul_nonneg (show 0 ≤ d-2 by linarith) (show 0 ≤ d*b by positivity),
      show 0 ≤ d*b by positivity]
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 hh,mul_le_mul_of_nonneg_right h8 q,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (8/13)*(11+4*d) by positivity),hz,
    mul_le_mul_of_nonneg_right hg hb]

theorem quotient {W v d m n N m0 : ℝ} (hd : 0 < d) (hN : 0 < N)
    (hm : 2*n*m0=m*N) (h : 2*d^2*N*(W-v) ≤ n*(7*d^2*m0)) :
    W-v ≤ (7/4)*m := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*d^2*N by positivity)
  linarith only [h,congrArg (fun t : ℝ => d^2*t) hm]

/-- Squared Frobenius version of the comparison of a matrix with
its transposed block partner, with no choice of sign for x or y. -/
theorem twoBlocks {x y A B : ℝ} (hB : |B| ≤ A) :
    (1-weight |x| |y|)*((x^2+y^2)*A+2*x*y*B) ≤ (x^2+y^2)*A-2*x*y*B := by
  have w := interval (abs_nonneg x) (abs_nonneg y)
  have q := parity (abs_nonneg x) (abs_nonneg y) (le_refl A)
  rw [sq_abs, sq_abs] at q
  have a : x*y*B ≤ |x| * |y| * A := calc
    _ ≤ |x*y*B| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left hB (by positivity)
  linarith only [q, mul_le_mul_of_nonneg_left a (show 0 ≤ 2-weight |x| |y| by linarith [w.2.1])]

/-- The same weights control the numerical losses of the two
coefficient comparisons. -/
theorem weighted {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let g := weight x y
    g*x*y*(1/x^2+1/y^2) ≤ 4 ∧
    g^2*(x^2+y^2)*(1/x^2+1/y^2) ≤ 16 := by
  dsimp
  have h : weight x y * (x^2+y^2) ≤ 4*x*y := (interval hx.le hy.le).2.2
  have e : weight x y*x*y*(1/x^2+1/y^2) = weight x y * (x^2+y^2)/(x*y) := by
    field_simp
    ring
  have f : weight x y^2*(x^2+y^2)*(1/x^2+1/y^2) =
      (weight x y * (x^2+y^2)/(x*y))^2 := by
    field_simp
    ring
  rw [e,f]
  have b : weight x y * (x^2+y^2)/(x*y) ≤ 4 := by
    apply (div_le_iff₀ (show 0 < x*y by positivity)).mpr
    linarith only [h]
  refine ⟨b, ?_⟩
  have hw := (interval hx.le hy.le).1
  have hn : 0 ≤ weight x y * (x^2+y^2)/(x*y) := by positivity
  nlinarith

/-- The last transfer estimate at the chosen scalar, from the
preceding analytic matrix inequalities. -/
theorem finalBound {d k h γ u z a b p q r L T V : ℝ}
    (hd : 2 ≤ d) (hk : 5/8*h ≤ k) (hh : 0 ≤ h) (h8 : h ≤ 8/13)
    (hg : γ ≤ d/2) (hg0 : 0 ≤ γ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hu : u^2 ≤ (20/17)*d*a) (hz : z^2 ≤ d*b) (hp : p-q ≤ b)
    (transfer : r ≤ (d*k+h+4*γ)*(1-q)+d*k*q+h*T-k/2*L)
    (localize : T-5/16*L ≤ V+5*z^2)
    (replace : V ≤ q+(8+4*d)*u^2+12*u*z+(1+2/d)*z^2) :
    r + 4*γ*p - (d*k+h+4*γ) ≤ 7*d^2*(a+b) := by
  have t := constants hd hh h8 hg ha hb hu hz
  linarith only [transfer, mul_le_mul_of_nonneg_right hk hL, t,
    mul_le_mul_of_nonneg_left localize hh, mul_le_mul_of_nonneg_left replace hh,
    mul_le_mul_of_nonneg_left hp hg0]


end
end Cloning.Localization
