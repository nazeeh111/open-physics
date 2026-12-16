import Cloning.Bounds
import Mathlib.Data.Matrix.Basic

/-! # Rechecking an endpoint of the two-copy game

The first identity uses unnormalized Bell matrices, with arbitrary finite
index sets and a possibly noncommutative coefficient ring. The analytic
parts use the real part of the inner product. -/
namespace Cloning.Retest
noncomputable section

section Switch
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

def Units (C : Matrix ι ι R) : Prop :=
  ∀ a i k l, C a i * C k l = if i = k then C a l else 0

def Across (A B : Matrix ι ι R) : Prop :=
  ∀ i j k l, ∀ z : R, A i j * (B k l * z) = B k l * (A i j * z)

omit [Fintype ι] [DecidableEq ι] in
theorem across_of_commute (A B : Matrix ι ι R)
    (eq : ∀ i j k l, A i j * B k l = B k l * A i j) : Across A B := by
  intro i j k l z
  rw [← mul_assoc, eq, mul_assoc]

/-- For scaled projections C,J,M,T the two additional Bell factors
contribute the factor d squared on the left of the normalized identity. -/
theorem exchange (C J M T : Matrix ι ι R) (hc : Units C) (hj : Units J)
    (hmc : Across M C) (hjc : Across J C) (hmt : Across M T)
    (hjt : Across J T) :
    C * M * J * C * T * J = C * T * M * J := by
  ext a b
  simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  have row (i j k l m : ι) :
      C a i * (M i j * (J j k * (C k l * (T l m * J m b)))) =
        if i = k then
          (if k = m then C a l * (T l k * (M i j * J j b)) else 0) else 0 := by
    rw [hjc, hmc, ← mul_assoc, hc]
    split
    · rw [hjt, hmt, hj]
      split
      · subst m
        rfl
      · simp
    · simp
  simp only [row]
  have inner (i j k l : ι) :
      (∑ m : ι, if i = k then
          (if k = m then C a l * (T l k * (M i j * J j b)) else 0) else 0) =
       if i = k then C a l * (T l k * (M i j * J j b)) else 0 := by
    by_cases h : i = k <;> simp [h]
  simp only [inner]
  rw [Finset.sum_comm (f := fun l i => ∑ j, C a l * (T l i * (M i j * J j b)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun l j => C a l * (T l i * (M i j * J j b)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp
end Switch

open scoped RealInnerProductSpace
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The loss after averaging and projecting. The misses are orthogonal
because the two actual tests in one mixed question commute. -/
theorem projectionLoss (g h x y : E) (hxy : ⟪g-x,h-y⟫ = 0)
    (h₁ : ⟪x,h-y⟫ = 0) (h₂ : ⟪g-x,y⟫ = 0) :
    (‖g‖^2 + ‖h‖^2)/2 - ‖x + y‖^2/4 =
       ‖g-h‖^2/2 - ‖x-y‖^2/4 := by
  simp only [inner_sub_left,inner_sub_right, real_inner_self_eq_norm_sq] at hxy h₁ h₂
  rw [norm_add_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith only [hxy,h₁,h₂]

/-- Completed squares for the two components of a reflection split.
The second component is written using the negative spectral projection. -/
theorem split (x y v w : E) (β b : ℝ)
    (pos : 1 < β) (hb : 0 < b+1) :
    4 * (⟪x,v⟫ + 2*⟪y,w⟫) / (b+1) - (β-1)*‖x‖^2 - 2*‖y‖^2 ≤
       4*‖v‖^2 / ((β-1)*(b+1)^2) + 8*‖w‖^2/(b+1)^2 := by
  have hp : 0 < β-1 := by linarith
  have h := sq_nonneg ‖((β-1)*(b+1)) • x - (2:ℝ) • v‖
  have g := sq_nonneg ‖(b+1) • y - (2:ℝ) • w‖
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at h g
  rw [show ⟪v,x⟫ = ⟪x,v⟫ from real_inner_comm _ _] at h
  rw [show ⟪w,y⟫ = ⟪y,w⟫ from real_inner_comm _ _] at g
  simp only [← real_inner_self_eq_norm_sq]
  have hp2 : 0 < (b+1)^2 := by positivity
  have hp3 := mul_pos hp hp2
  apply (mul_le_mul_iff_of_pos_right hp3).mp
  rw [add_mul,div_mul_cancel₀ _ hp3.ne',show (8*⟪w,w⟫/(b+1)^2)*((β-1)*(b+1)^2) =
      (β-1)*(8*⟪w,w⟫) by rw [mul_left_comm,div_mul_cancel₀ _ hp2.ne']]
  have hl : ∀ x : ℝ, (x/(b+1))*((β-1)*(b+1)^2) = (β-1)*(b+1)*x := by
    intro k
    calc
      _ = ((β-1)*(b+1)) * ((k/(b+1))*(b+1)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  rw [sub_mul, sub_mul, hl]
  linarith only [h,mul_nonneg hp.le g]

/-- Real inner product form of the two ordered losses.
The vectors j and k are obtained from the crossed word. -/
theorem second (j k r l v u : E) (d D η : ℝ)
    (hw : ‖j‖^2 = ‖k‖^2) (hz : ⟪k,j⟫ = d*⟪u,v⟫)
    (hd : D = d*⟪l,r⟫) (h₁ : η = d*⟪u,r⟫) (h₂ : η = d*⟪l,v⟫) :
    ‖j‖^2 = 2*η-D+d*⟪l-u,r-v⟫ + ‖j-k‖^2/2 := by
  rw [norm_sub_sq_real, show ⟪j,k⟫ = ⟪k,j⟫ from real_inner_comm _ _]
  simp only [inner_sub_left,inner_sub_right]
  linarith only [hw,hz,hd,h₁,h₂]

/-- From a small quadratic error and an almost fixed vector, without
a bound on the inverse of any positive eigenvalue. -/
theorem repair (v z e : E) (T : E →ₗ[ℝ] E)
    (self : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫)
    (hv : ‖v‖ ≤ 1) (h : ⟪z,z⟫ ≤ ⟪z,T v - v⟫ + ⟪z,e⟫) :
    ‖z‖^2 ≤ 2*‖T z-z‖+‖e‖^2 := by
  rw [real_inner_self_eq_norm_sq, inner_sub_right, self, ← inner_sub_left] at h
  have h₁ := real_inner_le_norm (T z-z) v
  have h₂ := real_inner_le_norm z e
  have h₃ := mul_le_mul_of_nonneg_left hv (norm_nonneg (T z-z))
  linarith only [h,h₁,h₂,h₃,sq_nonneg (‖z‖-‖e‖)]

end Inner
section Comparison

/-- The constants used to pay for both squares. -/
theorem threshold (β q : ℝ)
    (he : (β-1)*(β+1-q)*(β-q)=4*β) :
    (β-q)*(β-1)*(β-q+1)^2 =
     4*(β^2+1-q+(β-1)*(1-q)) := by
  linear_combination (β+1-q) * he

/-- Scalar consequence of the crossed identity. -/
theorem crossLower (w u η D d n : ℝ)
    (hd : 0 ≤ d) (hw : 2*η-D+d*u ≤ w) (hu : -n ≤ u) :
    0 ≤ w-(2*η-D-d*n) := by
  linarith only [hw,mul_le_mul_of_nonneg_left hu hd]

/-- Collection of the exact comparison, keeping the two cross terms.
Here t represents sqrt(n(m-n)), L the projected loss, R the remaining
nonnegative norm terms, and W the upper expression for the square. -/
theorem collect (b q m n D c d t η ν w L R W : ℝ)
    (hl : (b+q)^2*m+w-q^2*c-2*(b+q)*(η-q*(1-m))+R-W ≤ L)
    (hw : W ≤ b^2*(m-n)/2 + (m-n+d^2*n)/2 + d*t + b*(ν-η)) :
    ((b^2-1)/2-q^2)*m-q*(D-q)+q^2*(1-c) +
      ((b^2+1-d^2)/2-d)*n - d*t -
      (2*(b+q-1)-b)*(η-D)-b*(ν-q) + R + (w-(2*η-D-d*n)) ≤
      L-q+q^2+(b+q-1)*(D-q) := by
  linarith only [hl,hw]

/-- Explicit error budget uniform over private dimensions. -/
theorem robust (b q m n D c d t η ν z : ℝ)
    (hb : 2 ≤ b) (hbq : b+q ≤ 13/5) (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : n ≤ z) (ht : t ≤ 3*z/2)
    (hc : c ≤ 1) (hd : 0 ≤ d)
    (hD : q*(D-q) ≤ m) (he : η-D ≤ z) (hv : ν-q ≤ z) :
    m/4 - (d^2/2+5*d/2+16/5)*z ≤
      ((b^2-1)/2-q^2)*m-q*(D-q)+q^2*(1-c) +
      ((b^2+1-d^2)/2-d)*n - d*t -
      (2*(b+q-1)-b)*(η-D)-b*(ν-q) := by
  have h0 := hn.trans hz
  have hm' : 5/4 ≤ (b^2-1)/2-q^2 := by
    nlinarith only [hb, hq, hq', mul_nonneg (sub_nonneg.mpr hb)
      (show (0:ℝ) ≤ b+2 by linarith), mul_nonneg (sub_nonneg.mpr hq')
      (show (0:ℝ) ≤ 1/2+q by linarith)]
  have h₁ := mul_le_mul_of_nonneg_right hm' hm
  have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ d^2/2+d by positivity)
  have h₃ := mul_le_mul_of_nonneg_left ht hd
  have h₄ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(b+q-1)-b by linarith)
  have h₅ := mul_le_mul_of_nonneg_left hv (show 0 ≤ b by linarith)
  have h₆ := mul_le_mul_of_nonneg_right (show 2*(b+q-1) ≤ 16/5 by linarith) h0
  have h₇ := mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hc)
  have h₈ : 0 ≤ (b^2+1)*n := by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hD]

/-- No misses. The improved bound on D uses the exact transfer
isometry on the two differences. -/
theorem zeroMiss (b q m D c : ℝ) (hb : 2 ≤ b)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hm : 0 ≤ m) (hc : c ≤ 1)
    (hD : D-q ≤ m) :
    3*m/4 ≤ ((b^2-1)/2-q^2)*m-q*(D-q)+q^2*(1-c) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hb) (show (0:ℝ) ≤ b+2 by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hq') (show (0:ℝ) ≤ 1/2+q by linarith)
  have h₃ : 5/4 ≤ (b^2-1)/2-q^2 := by linarith only [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_left hD hq, mul_le_mul_of_nonneg_right hq' hm,
    mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hc), mul_le_mul_of_nonneg_right h₃ hm]

end Comparison
end
end Cloning.Retest
