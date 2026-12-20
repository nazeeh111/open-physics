import Q733.Tomography

/-! Linear identities for tomography on a retained five-set.
The inputs are the reduction and overlap identities in the paper. -/
namespace Q733.FiveRead
noncomputable section
set_option maxHeartbeats 650000

/-- Counting supports in the five reductions and taking the odd part. -/
theorem single (q f b t c a₃ a₄ a₅ h : ℝ)
    (whole : 1+f+b+a₃+a₄+a₅ = 8*(1+q))
    (erased : 5+4*f+3*b+2*a₃+a₄ = 10*(1+q)+2*(f+t+c))
    (spin : 1-f+b-a₃+a₄-a₅ = 8*h) :
    f+a₃+a₅ = 4*(1+q)-4*h ∧ a₃+2*h = 1+3*q-f-b+t+c := by
  constructor <;> linarith

/-- Orthogonality eliminates the sum of the three cross terms. -/
theorem compare (f b a₃ a₄ a₅ b₃ b₄ b₅ m₃ m₄ m₅ h k : ℝ)
    (s : 1-f+b-a₃+a₄-a₅ = 8*h)
    (t : 1-f+b-b₃+b₄-b₅ = 8*k)
    (r : 1+f+b+m₃+m₄+m₅ = 0) :
    (a₃+b₃-2*m₃)+(a₄+b₄-2*m₄) =
      2*a₃+2*b₃+4*f+8*h+8*k+(a₅+b₅+2*m₅) := by
  linarith

theorem three_four (q f b t c a₃ b₃ h k d₃ d₄ plus w : ℝ)
    (r : a₃+2*h = 1+3*q-f-b+t+c)
    (e : d₃+d₄ = 2*a₃+2*b₃+4*f+8*h+8*k+plus)
    (q0 : 0 ≤ q) (f0 : 0 ≤ f) (t0 : 0 ≤ t) (c0 : 0 ≤ c)
    (b0 : 0 ≤ b₃) (h0 : 0 ≤ h) (k0 : 0 ≤ k) (p0 : 0 ≤ plus)
    (w0 : 1/2 ≤ w) (m : 2*b < 1411/1000) :
    1-b ≤ w*d₃+w*d₄ ∧ 589/2000 < w*d₃+w*d₄ := by
  have u : 2*(1-b) ≤ d₃+d₄ := by linarith
  have v : 0 ≤ d₃+d₄ := by linarith
  have i : 1-b ≤ w*d₃+w*d₄ := by
    linarith only [u,mul_le_mul_of_nonneg_right w0 v]
  exact ⟨i, by linarith only [i,m]⟩

/-- Order the three eigenvalues so that only the last two can
have a positive product. A simultaneous sign reversal is harmless. -/
theorem shadow_estimate (a b c A B C D E F q s : ℝ)
    (tr : a+b+c = 0) (unit : a^2+b^2+c^2 = 1)
    (ab : a*b ≤ 0) (ac : a*c ≤ 0)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hf : 0 ≤ F)
    (total : A+B+C ≤ 3*s) (top : F ≤ 1+q) :
    a^2*A + b^2*B + c^2*C + 2*(a*b*D+a*c*E+b*c*F) ≤ 2*s + (1+q)/3 := by
  obtain ⟨x,_,y,_⟩ := Q733.Tomography.eigenvalue_bounds a b c tr unit
  have v := (Q733.Tomography.eigenvalue_bounds b a c (by linarith) (by linarith)).1
  have w := (Q733.Tomography.eigenvalue_bounds c a b (by linarith) (by linarith)).1
  linarith only [mul_le_mul_of_nonneg_right x ha, mul_le_mul_of_nonneg_right v hb,
    mul_le_mul_of_nonneg_right w hc, mul_le_mul_of_nonneg_right ab hd,
    mul_le_mul_of_nonneg_right ac he, mul_le_mul_of_nonneg_right y hf,total,top]

theorem three_five (q s z r₃ r₅ : ℝ) (q0 : 0 ≤ q) (m : s ≤ 1/4)
    (spin : r₃+r₅ = 4*(1+q-z)) (bound : z ≤ 2*s+(1+q)/3) :
    8/3*(1+q)-8*s ≤ r₃+r₅ ∧ 2/3 ≤ r₃+r₅ := by
  constructor <;> linarith

end
end Q733.FiveRead
