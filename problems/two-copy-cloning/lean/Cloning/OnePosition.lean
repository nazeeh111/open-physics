import Cloning.Matching

/-!
# One position on either one of the two players

Fourier and shifted-cell identities, the omitted coordinates in the
one-sided certificate, and the comparison following its assembly.
All character and transpose hypotheses used here are explicit.
-/
namespace Cloning.OnePosition
noncomputable section
open scoped RealInnerProductSpace

variable {G E : Type*} [Fintype G] [AddCommGroup G]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def wave (h : G → G → ℝ) (R : G → G → E) (b n : G) : E :=
  ∑ i, (h b i / 4) • R i (i+n)

theorem pooled [DecidableEq G] (h : G → G → ℝ) (R : G → G → E)
    (had : ∀ i j, ∑ b, h b i * h b j = if i = j then 4 else 0) (n m : G) :
    ∑ b, ⟪wave h R b n, wave h R b m⟫ =
      (∑ i, ⟪R i (i+n), R i (i+m)⟫) / 4 := by
  simp only [wave, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have line (j : G) : (∑ b, h b i / 4 * (h b j / 4 * ⟪R j (j+n), R i (i+m)⟫)) =
      (if i = j then 4 else 0) * (⟪R j (j+n), R i (i+m)⟫/16) := by
    rw [← had, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [line]
  simp [ite_mul]
  ring

theorem flipped (h : G → G → ℝ) (R : G → G → E) (S : G → G → G → E)
    (self : ∀ i : G, i+i = 0) (char : ∀ b i j, h b (i+j) = h b i * h b j)
    (sign : ∀ b i, h b i * h b i = 1)
    (same : ∀ b i j k l, ⟪R i j, S b k l⟫ = ⟪R j i, S b l k⟫)
    (b n j l : G) :
    ⟪wave h R b n, S b j l⟫ = h b n * ⟪wave h R b n, S b l j⟫ := by
  simp only [wave, sum_inner, real_inner_smul_left, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight n) _ _ fun i => ?_
  simp only [Equiv.coe_addRight, add_assoc, self, add_zero, char]
  rw [same b i (i+n) j l]
  linear_combination -(h b i * ⟪R (i+n) i, S b l j⟫ / 4) * sign b n

/-- Moving the Alice gate to the first argument reverses the order of its
indices. In particular the surviving outer character has k, not i. -/
theorem shifted (h : G → G → ℝ) (R : G → G → E) (S : G → E)
    (self : ∀ i : G, i+i = 0) (char : ∀ b i j, h b (i+j) = h b i * h b j)
    (sign : ∀ b i, h b i * h b i = 1) (i k : G) :
    (∑ d, ⟪R (k+d) (i+d), ∑ b, (h b d/4) • S b⟫) =
      ∑ b, h b k * ⟪wave h R b (i+k), S b⟫ := by
  simp only [wave, sum_inner, inner_sum, real_inner_smul_right, real_inner_smul_left,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft k) _ _ fun d => ?_
  have add : (k+d)+(i+k)=i+d := by
    rw [show (k+d)+(i+k) = i+d+(k+k) by abel, self, add_zero]
  simp only [Equiv.coe_addLeft, add, char]
  linear_combination -(h b d * ⟪R (k+d) (i+d), S b⟫ / 4) * sign b k

/-- Pointwise cancellation of the skew part after summing both orders. -/
theorem skew (s u v x y : ℝ) (h : s*s = 1) (hu : u = -s*v) (hx : x = s*y) :
    u*x+v*y=0 := by
  rw [hu,hx]
  linear_combination -v*y*h

/-- The six stationarity and transpose equations on the omitted coordinates.
The term from the first coordinate has already been removed using symmetry. -/
theorem residuals (a b c d e f c₁ c₂ b₁ b₂ : ℝ)
    (hb : 0 < b₂) (hc : 0 < c₁) (unit : c₂^2+b₂^2 = 1)
    (s₀ : b₂*a = 0) (s₁ : b₂*b+c₁*c+c₂*d = 0)
    (value : 6*(c₂*b-b₁*c-b₂*d+c₂*e)+3*b₁*f = 0)
    (alpha : 6*(b₂*b+c₁*c+c₂*d+b₂*e)-3*c₁*f = 0)
    (left : -6*b₂*e=0)
    (right : 6*(-2*b₂*b-c₁*c-2*c₂*d)-6*b₂*e+3*c₁*f=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have ha := (mul_eq_zero.mp s₀).resolve_left hb.ne'
  have he : e=0 := (mul_eq_zero.mp (show b₂*e=0 by linarith only [left])).resolve_left hb.ne'
  have hf : f=0 := (mul_eq_zero.mp (show c₁*f=0 by
    linarith only [alpha,s₁,left])).resolve_left hc.ne'
  have h : c=0 := (mul_eq_zero.mp (show c₁*c=0 by
    linarith only [right,left,alpha,s₁])).resolve_left hc.ne'
  subst e f c
  have k : c₂*b-b₂*d = 0 := by linarith only [value]
  have l : b₂*b+c₂*d = 0 := by linarith only [s₁]
  refine ⟨ha,?_,rfl,?_,rfl,rfl⟩
  · linear_combination c₂*k + b₂*l - b*unit
  · linear_combination -b₂*k + c₂*l - d*unit

theorem comparison (p μ t g u r s a b k x y : ℝ)
    (read : u = g/2+r/16+s/64)
    (diag : a+x = 1-p*(1-μ/2)*g)
    (cross : b+y = -(t*k+p*μ*(r/16+s/64)))
    (first : 0 ≤ a+b) (second : 0 ≤ x+y) :
    t*k+p*(g-μ*(g-u)) ≤ 1 := by
  rw [read]
  linarith only [diag,cross,first,second]

end
end Cloning.OnePosition
