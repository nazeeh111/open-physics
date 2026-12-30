import Q733.PairSpectrum

/-!
Scalar and geometric steps of the incidence proof. The spin matrices, the
rank calculations and the interpretation of the lifted equations are
separate inputs. All the complex equalities are over the entire field.
-/

namespace Q733.FanoLines
noncomputable section

open Complex
set_option maxHeartbeats 1300000

/-- The three minors of a quadratic parametrization of a null vector. -/
def mX (a b : ℂ) := a^2-b^2
def mY (a b : ℂ) := -I*(a^2+b^2)
def mZ (a b : ℂ) := -2*a*b

theorem null_sum (a b : ℂ) : mX a b ^ 2 + mY a b ^ 2 + mZ a b ^ 2 = 0 := by
  unfold mX mY mZ
  rw [mul_pow, neg_sq, I_sq]
  ring

theorem polar_sum (a b c d : ℂ) :
    mX a b * mX c d + mY a b * mY c d + mZ a b * mZ c d =
    -2 * (a*d-b*c)^2 := by
  unfold mX mY mZ
  linear_combination (a^2+b^2)*(c^2+d^2) * Complex.I_sq

/-- The third weight is singled out. Cyclic permutation treats either
of the other two choices. -/
theorem no_opposite (x y : ℂ)
    (circle : normSq (6*x+y) = normSq (2*x+5*y))
    (neg : (8*x-y)+(9*y-2*x) = 0) : x = y := by
  have e : 6*x+y = (-3:ℂ)*(2*x+5*y) := by
    linear_combination 2 * neg
  rw [e, normSq_mul] at circle
  have hm : normSq (-3:ℂ) = 9 := by norm_num [Complex.normSq_apply]
  rw [hm] at circle
  have hz : 2*x+5*y = 0 := Complex.normSq_eq_zero.mp (by linarith only [circle])
  linear_combination (1/2:ℂ) * neg - hz

theorem paired_null (x y a b c p q r t : ℂ) (nt : t ≠ 0)
    (circle : normSq (6*x+y) = normSq (2*x+5*y))
    (n : a^2+b^2+c^2=0) (n' : p^2+q^2+r^2=0)
    (ha : t*p=(8*x-y)*a) (hb : t*q=(8*x-y)*b) (hc : t*r=(9*y-2*x)*c) :
    a*p+b*q+c*r=0 := by
  let u := 8*x-y
  let v := 9*y-2*x
  have E : (u-v)*(u+v)*c^2 = 0 := by
    change t*p=u*a at ha
    change t*q=u*b at hb
    change t*r=v*c at hc
    linear_combination u^2 * n - t^2 * n' + (t*p+u*a) * ha +
      (t*q+u*b) * hb + (t*r+v*c) * hc
  have h : (u-v)*c^2 = 0 := by
    rcases mul_eq_zero.mp E with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rw [h, zero_mul]
      · have xy := no_opposite x y circle h
        have eq : u-v=0 := by unfold u v; rw [xy]; ring
        rw [eq, zero_mul]
    · rw [h, mul_zero]
  apply (mul_eq_zero.mp (show t * (a*p+b*q+c*r)=0 from ?_)).resolve_left nt
  unfold u v at h
  linear_combination a * ha + b * hb + c * hc + (8*x-y) * n - h

private theorem square_zero {a : ℂ} (h : a^2=0) : a=0 := by
  rw [pow_two] at h
  exact (mul_eq_zero.mp h).elim id id

theorem spinor_alignment (a b c d x y t : ℂ) (nt : t ≠ 0)
    (circle : normSq (6*x+y) = normSq (2*x+5*y))
    (ha : t*mX c d=(8*x-y)*mX a b) (hb : t*mY c d=(8*x-y)*mY a b)
    (hc : t*mZ c d=(9*y-2*x)*mZ a b) : a*d=b*c := by
  have h := paired_null x y (mX a b) (mY a b) (mZ a b)
    (mX c d) (mY c d) (mZ c d) t nt circle (null_sum a b) (null_sum c d) ha hb hc
  rw [polar_sum] at h
  have p := (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact sub_eq_zero.mp (square_zero p)

/-- An algebraic circle-line intersection identity. Primes denote the
conjugate coordinates. -/
theorem circle_product (x y z x' y' z' : ℂ)
    (hx : x*x'=z*z') (hy : y*y'=z*z')
    (area : (x-z)*(y'-z')=(y-z)*(x'-z')) :
    z'*(x-y)*(x-z)*(y-z) = 0 := by
  linear_combination x*(x-z) * hy - y*(y-z) * hx - x*y * area

theorem repeated_point (x y z x' y' z' : ℂ)
    (hx : x*x'=z*z') (hy : y*y'=z*z')
    (xx : x'=0 → x=0) (zz : z'=0 → z=0)
    (area : (x-z)*(y'-z')=(y-z)*(x'-z')) :
    x=y ∨ x=z ∨ y=z := by
  have h := circle_product x y z x' y' z' hx hy area
  simp only [mul_eq_zero, sub_eq_zero] at h
  rcases h with ((h|h)|h)|h
  · rw [h,mul_zero] at hx
    have e : x=0 := (mul_eq_zero.mp hx).elim id xx
    exact Or.inr (Or.inl (e.trans (zz h).symm))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Two independent coefficient vectors would force full row rank by
the cubic determinant certificate. -/
theorem independent_chart (a b c d z : ℂ) (hne : a*d ≠ b*c)
    (row : (a*d-b*c)^3*z=0) : z=0 := by
  exact (mul_eq_zero.mp row).resolve_left (pow_ne_zero 3 (sub_ne_zero.mpr hne))

theorem aligned_chart (u t : ℂ) (ht : t ≠ 0)
    (first : (t-2*t^2+t^3)=0) (second : t*(u^5-u)=0) :
    t=1 ∧ (u=0 ∨ u^4=1) := by
  have A : t*(t-1)^2=0 := by linear_combination first
  have B : u*(u^4-1)=0 := by
    rw [show u*(u^4-1)=u^5-u by ring]
    exact (mul_eq_zero.mp second).resolve_left ht
  refine ⟨sub_eq_zero.mp (square_zero ((mul_eq_zero.mp A).resolve_left ht)), ?_⟩
  exact (mul_eq_zero.mp B).imp_right sub_eq_zero.mp

theorem axis_masses (x y : ℝ) (single : 8*x-1=1-8*y)
    (pair : 48*x+1=48*y+1) : x=1/8 ∧ y=1/8 := by
  constructor <;> linarith

theorem phase_from_mass (q : ℝ) (positive : 0 < 60+140*q)
    (mass : 25/(60+140*q)=1/8) : q=1 := by
  have h := (div_eq_iff positive.ne').mp mass
  linarith

theorem reciprocal_weights (q : ℝ) (positive : 0 < q)
    (swap : (21*60+6*140*q)/(60+140*q) = (21*60*q+6*140)/(60*q+140)) :
    q=1 := by
  have u : (60+140*q : ℝ) ≠ 0 := by linarith
  have v : (60*q+140 : ℝ) ≠ 0 := by linarith
  have h := (div_eq_div_iff u v).mp swap
  have p : (q-1)*(q+1)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (by linarith))

theorem extra_companions (D forced k m n : ℕ)
    (fit : forced + (k-m)*n ≤ D) (gap : D-forced < (k-m)*n) : False := by
  exact (not_lt_of_ge (Nat.le_sub_of_add_le' fit)) gap

end
end Q733.FanoLines
