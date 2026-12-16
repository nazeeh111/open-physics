import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Lower Chebyshev growth and spectral passage with signed energy differences.

Measures here already contain the positive heat weight at the anchor.
They may charge negative energies. Only each fixed lag and its double
are used eventually. The dynamical hypothesis is convergence to zero
of the integral of the normalized squared polynomial, along the
extraction under consideration.
-/
noncomputable section
namespace WindowTransfer
open MeasureTheory Filter Set Real
open scoped Topology

def poly (n : ℕ) (h b E : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (2 * exp (h * (b-E)) - 1)

def scale (n : ℕ) (h b a : ℝ) : ℝ :=
  exp (2 * n * √h * √(b-a)) / 2

theorem scale_pos (n : ℕ) (h b a : ℝ) : 0 < scale n h b a := by
  unfold scale
  positivity

/-- Solve a real hyperbolic equation on the exterior of the approximation interval. -/
theorem hyper (x : ℝ) (hx : 0 ≤ x) :
    ∃ y : ℝ, √x ≤ y ∧ cosh (2*y) = 2 * exp x - 1 := by
  have ha : cosh (√x) ≤ exp (x/2) := by
    simpa [sq_sqrt hx] using cosh_le_exp_half_sq (√x)
  let u := max (√x) (2 * exp (x/2))
  have hb : exp (x/2) ≤ cosh u := by
    rw [Real.cosh_eq]
    have h : 2 * exp (x/2) ≤ u := le_max_right _ _
    linarith [Real.add_one_le_exp u, exp_pos (-u)]
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc (show √x ≤ u from le_max_left _ _)
    continuous_cosh.continuousOn (show exp (x/2) ∈ Icc (cosh √x) (cosh u) from ⟨ha,hb⟩)
  refine ⟨y,hy.1,?_⟩
  rw [cosh_two_mul]
  have hsq : cosh y ^ 2 = exp x := by
    rw [he, sq, ← exp_add, add_halves]
  linarith [cosh_sq y]

theorem polynomial_lower (n : ℕ) (h b a E : ℝ) (hh : 0 ≤ h) (hab : a ≤ b) (he : E ≤ a) :
    scale n h b a ≤ poly n h b E := by
  obtain ⟨y,hy,hv⟩ := hyper (h*(b-E)) (mul_nonneg hh (sub_nonneg.mpr (he.trans hab)))
  have hy' : √h * √(b-a) ≤ y := by
    rw [← Real.sqrt_mul hh]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (sub_le_sub_left he b) hh)) hy
  unfold poly scale
  rw [← hv, Polynomial.Chebyshev.T_real_cosh, Real.cosh_eq]
  push_cast
  have hle : 2 * (n : ℝ) * √h * √(b-a) ≤ n * (2*y) := by
    convert mul_le_mul_of_nonneg_left hy' (show 0 ≤ 2*(n:ℝ) by positivity) using 1 <;> ring
  linarith only [Real.exp_monotone hle, exp_pos (-((n:ℝ) * (2*y)))]

def heat (k : ℕ) (E : ℝ) := exp (-E * k)

def moment (μ : Measure ℝ) (k : ℕ) := ∫ E, heat k E ∂μ

/-- Pointwise control, even for E negative. -/
theorem weighted (k : ℕ) (a E u ε : ℝ) (hε : 0 < ε)
    (h : E ≤ a → 1 ≤ u) :
    heat k E ≤ heat k a * heat 0 E + ε * heat (k+k) E + (4*ε)⁻¹ * u^2 := by
  have h0 : heat 0 E = 1 := by simp [heat]
  have h2 : heat (k+k) E = heat k E ^ 2 := by
    simp only [heat, Nat.cast_add, mul_add, Real.exp_add, sq]
  rw [h0, mul_one, h2]
  have hp : 0 ≤ (4*ε)⁻¹ := by positivity
  by_cases hc : E ≤ a
  · have hu := h hc
    have hsq := mul_le_mul_of_nonneg_left (one_le_pow₀ hu (n:=2)) hp
    have hpos : 0 < heat k a := exp_pos _
    have he : heat k E ≤ ε * heat k E ^ 2 + (4*ε)⁻¹ := by
      rw [add_comm, ← sub_le_iff_le_add, ← one_div]
      apply (le_div_iff₀ (show 0 < 4*ε by positivity)).2
      linarith only [sq_nonneg (2*ε*heat k E - 1)]
    linarith
  · have hle : heat k E ≤ heat k a := Real.exp_monotone
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_not_ge hc)) (Nat.cast_nonneg _))
    exact hle.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))

theorem bound (k : ℕ) (a ε : ℝ) (hε : 0 < ε) (μ : Measure ℝ)
    (u : ℝ → ℝ) (hu : ∀ E, E ≤ a → 1 ≤ u E)
    (i0 : Integrable (heat 0) μ) (ik : Integrable (heat k) μ)
    (i2 : Integrable (heat (k+k)) μ) (iu : Integrable (fun E => u E ^ 2) μ) :
    moment μ k ≤ heat k a * moment μ 0 + ε * moment μ (k+k) +
      (4*ε)⁻¹ * ∫ E, u E ^ 2 ∂μ := by
  let g := ((i0.const_mul (heat k a)).add (i2.const_mul ε))
  have h := integral_mono ik (g.add (iu.const_mul (4*ε)⁻¹))
      (fun E => weighted k a E (u E) ε hε (hu E))
  rw [integral_add' g (iu.const_mul (4*ε)⁻¹),
      integral_add' (i0.const_mul (heat k a)) (i2.const_mul ε),
      integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

/-- Fixed-lag convergence need not have any modulus in the cutoff. -/
theorem pass (μ : ℕ → Measure ℝ) (ν : Measure ℝ) (a : ℝ) (u : ℕ → ℝ → ℝ)
    (hu : ∀ n E, E ≤ a → 1 ≤ u n E)
    (i : ∀ k, ∀ᶠ n in atTop, Integrable (heat k) (μ n))
    (iu : ∀ᶠ n in atTop, Integrable (fun E => u n E ^ 2) (μ n))
    (matchLag : ∀ k, Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (small : Tendsto (fun n => ∫ E, u n E ^ 2 ∂μ n) atTop (𝓝 0)) (k : ℕ) :
    moment ν k ≤ heat k a * moment ν 0 := by
  have cap (ε : ℝ) (hε : 0 < ε) :
      moment ν k ≤ heat k a * moment ν 0 + ε * moment ν (k+k) := by
    have hr := (((matchLag 0).const_mul (heat k a)).add
      ((matchLag (k+k)).const_mul ε)).add (small.const_mul (4*ε)⁻¹)
    rw [mul_zero, add_zero] at hr
    apply le_of_tendsto_of_tendsto (matchLag k) hr
    filter_upwards [i 0,i k,i (k+k),iu] with n i0 ik i2 iu'
    exact bound k a ε hε (μ n) (u n) (hu n) i0 ik i2 iu'
  have ht : Tendsto (fun ε : ℝ => heat k a * moment ν 0 + ε * moment ν (k+k))
      (𝓝[>] 0) (𝓝 (heat k a * moment ν 0)) := by
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds (x := heat k a * moment ν 0) |>.add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:= (0:ℝ)) (s:=Ioi 0))).mul_const
           (moment ν (k+k)))
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with ε he; exact cap ε he)

/-- The point a is left in the allowed spectrum. -/
theorem hole (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ℝ)
    (hi : ∀ k, Integrable (heat k) ν)
    (h : ∀ k, moment ν k ≤ heat k a * moment ν 0) :
    ν (Iio a) = 0 := by
  have hh (b : ℝ) (hb : b < a) : ν (Iic b) = 0 := by
    by_contra hn
    have hp : 0 < ν.real (Iic b) :=
      lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hn).symm
    let C := moment ν 0
    obtain ⟨k,hk⟩ := exists_nat_gt (C / (ν.real (Iic b) * (a-b)))
    have low : ν.real (Iic b) * heat k b ≤ moment ν k := by
      have hm := setIntegral_mono_on (f:=fun _ : ℝ => heat k b)
        (integrable_const (μ:=ν.restrict (Iic b)) (heat k b))
        (hi k).integrableOn measurableSet_Iic
        (fun E he => Real.exp_monotone
          (mul_le_mul_of_nonneg_right (neg_le_neg (show E ≤ b from he)) (Nat.cast_nonneg k)))
      rw [setIntegral_const, smul_eq_mul] at hm
      exact hm.trans (setIntegral_le_integral (hi k)
        (ae_of_all _ (fun x => (exp_pos _).le)))
    have hh' : ν.real (Iic b) * exp ((a-b)*k) ≤ C := by
      have hmul := mul_le_mul_of_nonneg_right (low.trans (h k)) (exp_pos (a*k)).le
      unfold heat at hmul
      rw [mul_assoc, ← exp_add, mul_comm (exp _) (moment ν 0), mul_assoc (moment ν 0),
         ← exp_add, show -a * (k:ℝ) + a * k = 0 by ring, exp_zero, mul_one,
         show -b * (k:ℝ) + a * k = (a-b)*k by ring] at hmul
      exact hmul
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp ((a-b)*k)) hp.le
    have hx := (div_lt_iff₀ (mul_pos hp (sub_pos.mpr hb))).mp hk
    linarith only [hm,hh',hx,hp]
  refine measure_mono_null ?_ (measure_iUnion_null
    (fun j : ℕ => hh (a-1/((j:ℝ)+1)) (sub_lt_self _ (by positivity))))
  intro x hx
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < a-x from sub_pos.mpr hx)
  exact mem_iUnion.mpr ⟨j,show x ≤ a-1/((j:ℝ)+1) by linarith⟩

def test (n : ℕ) (h b a E : ℝ) := poly n h b E / scale n h b a

/-- The finite physical estimate implies a support exclusion for the same
limiting measure. The smallness estimate itself is an explicit input. -/
theorem window (μ : ℕ → Measure ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a b : ℝ) (hab : a ≤ b) (N : ℕ → ℕ) (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n)
    (i : ∀ k, ∀ᶠ n in atTop, Integrable (heat k) (μ n))
    (iv : ∀ k, Integrable (heat k) ν)
    (iu : ∀ᶠ n in atTop, Integrable (fun E => test (N n) (h n) b a E ^ 2) (μ n))
    (matchLag : ∀ k, Tendsto (fun n => moment (μ n) k) atTop (𝓝 (moment ν k)))
    (small : Tendsto (fun n => ∫ E, test (N n) (h n) b a E ^ 2 ∂μ n) atTop (𝓝 0)) :
    ν (Iio a) = 0 := by
  apply hole ν a iv
  apply pass μ ν a (fun n => test (N n) (h n) b a) _ i iu matchLag small
  intro n E he
  exact (one_le_div (scale_pos _ _ _ _)).mpr (polynomial_lower _ _ _ _ _ (hh n) hab he)

#print axioms scale_pos
#print axioms hyper
#print axioms polynomial_lower
#print axioms weighted
#print axioms bound
#print axioms pass
#print axioms hole
#print axioms window

end WindowTransfer
