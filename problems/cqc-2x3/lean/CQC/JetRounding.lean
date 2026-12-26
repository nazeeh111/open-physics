import CQC.JetPolynomial

/-! Ten nearest-integer roundings, including ties. The total
error bound is five units on the coefficient grid. -/
noncomputable section
namespace CQC.Cover.Grid

theorem val_times (a b : ℤ) : val (a*b) = (unit:ℝ)*val a*val b := by
  rw [val,val,val,Int.cast_mul,mul_div_cancel₀ _ pos.ne',mul_div_assoc]

theorem val_five : val (5*unit) = 5 := by
  rw [val,Int.cast_mul,mul_div_cancel_right₀ _ pos.ne']
  norm_num

theorem upper_product (a : ℤ) : val a ≤ (unit:ℝ)*val (up a) := by
  have he : -a / unit * unit ≤ -a := Int.ediv_mul_le _ unit_pos.ne'
  have hf : a ≤ up a*unit := by
    rw [up,down,neg_mul]
    exact le_neg.mpr he
  exact (val_le.mpr hf).trans_eq (by rw [val_times,val_unit,mul_one])

theorem nearest_error (a : ℤ) :
    |(unit:ℝ)*val (nearest a)-val a| ≤ 1/2 := by
  have h := nearest_bounds a
  have h₁ : -(unit:ℝ) ≤ 2*((nearest a:ℝ)*unit-a) := by exact_mod_cast h.1
  have h₂ : 2*((nearest a:ℝ)*unit-a) ≤ (unit:ℝ) := by exact_mod_cast h.2
  rw [val,val,mul_div_cancel₀ _ pos.ne',abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ pos]
    linarith only [h₁]
  rw [sub_le_comm,le_div_iff₀ pos]
  linarith only [h₂]

namespace Quad
variable {w : Point}

theorem error_term (a : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |(unit:ℝ)*(val (nearest a)*x)-val a*x| ≤ 1/2 := by
  rw [← mul_assoc,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (nearest_error _)

theorem error_add {x y a b r s : ℝ}
    (h : |(unit:ℝ)*x-a| ≤ r) (k : |(unit:ℝ)*y-b| ≤ s) :
    |(unit:ℝ)*(x+y)-(a+b)| ≤ r+s := by
  rw [mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem error_linear (p : Quad) (h : w.Inside) :
    |(unit:ℝ)*(p.map nearest).linear w-p.linear w| ≤ 3/2 := by
  have e := error_add (error_add (error_term p.dx h.1) (error_term p.dy h.2.1))
    (error_term p.dz h.2.2)
  exact e.trans_eq (by norm_num)

theorem error_square (p : Quad) (h : w.Inside) :
    |(unit:ℝ)*(p.map nearest).square w-p.square w| ≤ 3 := by
  obtain ⟨hx,hy,hz⟩ := h
  have e := error_add (error_add (error_add (error_add
    (error_add (error_term p.xx (unit_mul hx hx)) (error_term p.xy (unit_mul hx hy)))
      (error_term p.yy (unit_mul hy hy))) (error_term p.xz (unit_mul hx hz)))
      (error_term p.yz (unit_mul hy hz))) (error_term p.zz (unit_mul hz hz))
  exact e.trans_eq (by norm_num)

theorem round_bound (p : Quad) (h : w.Inside) :
    |(unit:ℝ)*(p.map nearest).eval w-p.eval w| ≤ 5 := by
  have e := error_add (error_add (nearest_error p.a) (p.error_linear h)) (p.error_square h)
  exact e.trans_eq (by norm_num)

end Quad
end CQC.Cover.Grid
