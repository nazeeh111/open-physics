import CQC.Measurement

/-! An entrywise logarithmic tangent inequality. Its proof integrates
positive rank-one forms by a differentiable path on [0,1]. -/

noncomputable section
namespace CQC.Entropy.Recovery

open Set Finset
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def slopePath (a b t : ℝ) : ℝ :=
  if a = b then t / mix t a
  else (Real.log (mix t a) - Real.log (mix t b)) / (a-b)

def slope (a b : ℝ) : ℝ := slopePath a b 1

theorem slope_self (a : ℝ) : slope a a = 1 / a := by simp [slope, slopePath, mix]

theorem slope_comm (a b : ℝ) : slope a b = slope b a := by
  by_cases h : a = b
  · rw [h]
  simp only [slope, slopePath, if_neg h, if_neg (Ne.symm h)]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

private theorem mix_strict {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < mix t x := by
  rcases ht.1.eq_or_lt with h | h
  · simp [mix, ← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hx)

private theorem mix_deriv (x t : ℝ) : HasDerivAt (fun s => mix s x) (x-1) t := by
  have h := hasDerivAt_id' t
  unfold mix
  convert ((hasDerivAt_const t (1:ℝ)).sub h).add (h.mul_const x) using 1
  ring

private theorem deriv_divided {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (slopePath x y) (1/(mix t x * mix t y)) t := by
  have h := (mix_strict hx ht).ne'
  have k := (mix_strict hy ht).ne'
  by_cases e : x=y
  · subst y
    unfold slopePath
    simp only [if_pos (rfl : x = x)]
    convert (hasDerivAt_id' t).div (mix_deriv x t) h using 1
    field_simp
    unfold mix
    ring
  unfold slopePath
  simp only [if_neg e]
  convert (((mix_deriv x t).log h).sub ((mix_deriv y t).log k)).div_const (x-y) using 1
  field_simp [sub_ne_zero.mpr e]
  unfold mix
  ring

private def path (a x y t : ℝ) :=
  Real.log (mix t x) - Real.log (mix t a) - (x-a)*slopePath x y t

private theorem path_deriv {a x y t : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (path a x y)
      (t / mix t a * ((x-a)/mix t x) * ((y-a)/mix t y)) t := by
  have h := (mix_strict hx ht).ne'
  have k := (mix_strict ha ht).ne'
  have u := (mix_strict hy ht).ne'
  unfold path
  convert (((mix_deriv x t).log h).sub ((mix_deriv a t).log k)).sub
    ((deriv_divided hx hy ht).const_mul (x-a)) using 1
  field_simp
  unfold mix
  ring

private theorem tangent_real {a : ℝ} (ha : 0 < a)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (Real.log (d i) - Real.log a -
      (d i-a)*slope (d i) (d j)) * (v i * v j) := by
  let f := fun t => ∑ i, ∑ j, path a (d i) (d j) t * (v i*v j)
  let g := fun t => ∑ i, ∑ j, (t/mix t a * ((d i-a)/mix t (d i)) *
    ((d j-a)/mix t (d j))) * (v i*v j)
  have h (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    refine HasDerivAt.sum (fun i _ => HasDerivAt.sum fun j _ => ?_)
    exact (path_deriv ha (hd i) (hd j) ht).mul_const (v i*v j)
  have p : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (h t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have e : g t = (t/mix t a) * (∑ i, ((d i-a)/mix t (d i))*v i)^2 := by
        rw [sq, sum_mul_sum]
        simp only [g, mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e]
      exact mul_nonneg (div_nonneg ht.1.le (mix_pos ht ha.le).le) (sq_nonneg _)
  have e := p (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) (by norm_num)
  have h0 (x y : ℝ) : slopePath x y 0 = 0 := by simp [slopePath, mix]
  simpa [f, path, h0, mix, slope] using e

def pair (x y : ℂ) : ℝ := (conj x * y).re

theorem pair_sum (v : ι → ℂ) :
    (∑ i, ∑ j, pair (v i) (v j)) = ‖∑ i, v i‖^2 := by
  simp only [pair, ← Complex.re_sum, ← mul_sum]
  rw [← sum_mul, ← map_sum, Complex.conj_mul']
  norm_cast

/-- A zero modular eigenvalue is allowed on an orthogonal pair.
The convention at a zero of negligible weight is Real.log 0 = 0. -/
theorem tangent {a : ℝ} (ha : 0 ≤ a)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) (v : ι → ℂ)
    (hs : a = 0 → (∑ i, v i) = 0) :
    0 ≤ ∑ i, ∑ j, (Real.log (d i) - Real.log a -
      (d i-a)*slope (d i) (d j)) * pair (v i) (v j) := by
  have p (b : ℝ) (hb : 0 < b) :
      0 ≤ ∑ i, ∑ j, (Real.log (d i) - Real.log b -
        (d i-b)*slope (d i) (d j)) * pair (v i) (v j) := by
    simp only [pair, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, mul_add, sum_add_distrib]
    exact add_nonneg (tangent_real hb hd (fun i => (v i).re))
      (tangent_real hb hd (fun i => (v i).im))
  rcases ha.eq_or_lt with h|h
  · have h0 := hs h.symm
    subst a
    let q := fun b : ℝ => ∑ i, ∑ j, (Real.log (d i) -
      (d i-b)*slope (d i) (d j)) * pair (v i) (v j)
    have e (b : ℝ) : (∑ i, ∑ j, (Real.log (d i) - Real.log b -
        (d i-b)*slope (d i) (d j)) * pair (v i) (v j)) = q b := by
      calc
        _ = q b - Real.log b * (∑ i, ∑ j, pair (v i) (v j)) := by
          simp only [q, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        _ = _ := by rw [pair_sum, h0]; simp
    rw [e]
    have hc : Continuous q := by unfold q; fun_prop
    refine ge_of_tendsto (hc.continuousWithinAt : ContinuousWithinAt q (Ioi 0) 0) ?_
    exact eventually_mem_nhdsWithin.mono fun b hb => by rw [← e b]; exact p b hb
  exact p a h

end CQC.Entropy.Recovery
