import CQC.VerticalEnclosures
import CQC.VerticalFirst

/-! In the squared horizontal coordinate the truncated vertical slope
admits a tangent lower bound. The difference between that slope and the
mean cost admits a chord upper bound. These are polynomial statements,
so the pivot of the vertical tangent can lie outside the disk. -/

noncomputable section
namespace CQC.Cover.Vertical
open Finset

namespace Horizontal

def blend (r x y : ℝ) := (1-r)*x+r*y

private theorem blend_nonneg {r x y : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ blend r x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hx) (mul_nonneg hr hy)

private structure Regular (f : ℝ → ℝ) : Prop where
  nn : ∀ {x}, 0 ≤ x → 0 ≤ f x
  inc : ∀ {x y}, 0 ≤ x → x ≤ y → f x ≤ f y
  seg : ∀ {r x y}, 0 ≤ r → r ≤ 1 → 0 ≤ x → x ≤ y →
    f (blend r x y) ≤ blend r (f x) (f y)

private theorem constant {t : ℝ} (ht : 0 ≤ t) : Regular (fun _ => t) := by
  refine ⟨fun _ => ht, fun _ _ => le_rfl, ?_⟩
  intro r x y _ _ _ _
  unfold blend
  exact le_of_eq (by ring)

private theorem variable_reg : Regular (fun x => x) :=
  ⟨fun hx => hx, fun _ h => h, fun _ _ _ _ => le_rfl⟩

private theorem plus {f g : ℝ → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x + g x) := by
  refine ⟨fun h => add_nonneg (hf.nn h) (hg.nn h),
    fun h e => add_le_add (hf.inc h e) (hg.inc h e), ?_⟩
  intro r x y hr h1 hx hxy
  exact (add_le_add (hf.seg hr h1 hx hxy) (hg.seg hr h1 hx hxy)).trans_eq
    (by unfold blend; ring)

private theorem times {f g : ℝ → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x * g x) := by
  refine ⟨fun h => mul_nonneg (hf.nn h) (hg.nn h), ?_, ?_⟩
  · intro x y hx hxy
    exact mul_le_mul (hf.inc hx hxy) (hg.inc hx hxy) (hg.nn hx) (hf.nn (hx.trans hxy))
  intro r x y hr h1 hx hxy
  have hh := mul_le_mul (hf.seg hr h1 hx hxy) (hg.seg hr h1 hx hxy)
    (hg.nn (blend_nonneg hr h1 hx (hx.trans hxy)))
    (blend_nonneg hr h1 (hf.nn hx) (hf.nn (hx.trans hxy)))
  refine hh.trans ?_
  have he := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr h1))
    (mul_nonneg (sub_nonneg.mpr (hf.inc hx hxy)) (sub_nonneg.mpr (hg.inc hx hxy)))
  unfold blend
  linarith only [he]

private theorem power (n : ℕ) : Regular (fun x => x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant (show (0:ℝ) ≤ 1 by norm_num)
  | succ n ih => simpa only [pow_succ] using times ih variable_reg

/-- Subtracting the pure power from the convolution leaves a
polynomial built only by adding and multiplying nonnegative factors. -/
private theorem rest {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Regular (fun x => base t x n - x^n) := by
  induction n with
  | zero => simpa only [base_zero,pow_zero,sub_self] using
      constant (show (0:ℝ) ≤ 0 from le_rfl)
  | succ n ih =>
    have e : (fun x => base t x (n+1) - x^(n+1)) =
        fun x => (t+x)*(base t x n - x^n) + t*x^n + t^(n+1) := by
      funext x
      rw [base_next,pow_succ x]
      ring
    rw [e]
    exact plus (plus (times (plus (constant ht) variable_reg) ih)
      (times (constant ht) (power n))) (constant (pow_nonneg ht _))

private def numerator (t : ℝ) (n : ℕ) (x : ℝ) :=
  ((n:ℝ)+1)*base t x n - base x t n

private theorem regular_num {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : Regular (numerator t n) := by
  induction n with
  | zero =>
    have e : numerator t 0 = fun _ => 0 := by funext x; simp [numerator,base_zero]
    rw [e]
    exact constant le_rfl
  | succ n ih =>
    have e : numerator t (n+1) = fun x =>
        (t+x)*numerator t n x + (base t x (n+1)-x^(n+1)) + ((n:ℝ)+1)*t^(n+1) := by
      funext x
      unfold numerator
      rw [base_next,base_next x]
      push_cast
      ring
    rw [e]
    exact plus (plus (times (plus (constant ht) variable_reg) ih)
      (rest ht (n+1))) (constant (by positivity))

def penalty (w t : ℝ) (n : ℕ) := partialW w t n - partialK w t n

private theorem identity (w t : ℝ) (n : ℕ) :
    wTerm w t n - kTerm w t n =
      (numerator t n w / ((n:ℝ)+2) - c*(n:ℝ)*t^n) / (2*(n:ℝ)+3) := by
  rw [w_base,k_base,numerator,both]
  field_simp
  ring

theorem chord {t a b r : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    penalty (blend r a b) t n ≤ blend r (penalty a t n) (penalty b t n) := by
  unfold penalty partialW partialK partialSum
  simp only [← sum_sub_distrib,identity]
  unfold blend
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := (regular_num ht i).seg hr h1 ha hab
  have k := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (i:ℝ)+2)
  have v := div_le_div_of_nonneg_right (sub_le_sub k (le_refl (c*(i:ℝ)*t^i)))
    (by positivity : 0 ≤ 2*(i:ℝ)+3)
  unfold blend at v
  exact v.trans_eq (by ring)

private theorem slope_reg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    Regular (fun w => firstX s t w n) := by
  induction n with
  | zero => simpa only [firstX] using constant (show (0:ℝ) ≤ 0 from le_rfl)
  | succ n ih =>
    simp only [firstX]
    exact plus (times (plus variable_reg (constant ht)) ih) (constant (base_nonneg ht hs n))

private theorem slope_increasing {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    partialSum (deltaX s t a) n ≤ partialSum (deltaX s t b) n :=
  sum_le_sum fun i _ => div_le_div_of_nonneg_right ((slope_reg hs ht i).inc ha hab)
    (by positivity : 0 ≤ 2*(i:ℝ)+3)

def tangent (s t w : ℝ) (n : ℕ) :=
  partialW s t n + (w-s)*partialSum (deltaX s t s) n

theorem tangent_le {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w) (n : ℕ) :
    tangent s t w n ≤ partialW w t n := by
  rw [tangent,poly_w,poly_w,add_comm,← le_sub_iff_add_le,delta_x]
  rcases le_total s w with h|h
  · exact mul_le_mul_of_nonneg_left (slope_increasing hs ht hs h n) (sub_nonneg.mpr h)
  exact mul_le_mul_of_nonpos_left (slope_increasing hs ht hw h n) (sub_nonpos.mpr h)

theorem horizontal_minorant {s t a b r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    Minorant (blend r a b) (tangent s t (blend r a b) n)
      (t*blend r (penalty a t n) (penalty b t n)) := by
  have hw := blend_nonneg hr h1 ha (ha.trans hab)
  exact (finite_minorant hw ht n).weaken (tangent_le hs ht hw n)
    (mul_le_mul_of_nonneg_left (chord ht ha hab hr h1 n) ht)

end Horizontal
end CQC.Cover.Vertical
