import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Equality cases in the commuting-plane bounds and the matrix
identities for a site untouched by the five checks. -/
namespace Q733.NullityFactors
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 1600000

theorem missing_product (a b c d e f : ℝ)
    (s : a^2+b^2+c^2=1) (t : d^2+e^2+f^2=1)
    (h : 1+a*d+b*e+c*f=0) : a= -d ∧ b= -e ∧ c= -f := by
  have p : (a+d)^2+(b+e)^2+(c+f)^2=0 := by linear_combination s + t + 2*h
  have q : (a+d)^2=0 := by
    linarith [sq_nonneg (a+d),sq_nonneg (b+e),sq_nonneg (c+f)]
  have r : (b+e)^2=0 := by
    linarith [sq_nonneg (b+e),sq_nonneg (c+f)]
  have u : (c+f)^2=0 := by linarith
  exact ⟨eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp q),
    eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp r),
    eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp u)⟩

theorem opposite_sectors (p q r : ℝ)
    (s : p+q=1) (d : p-q=r) : 1 ≤ r^2 + 2*p^2 + 2*q^2 := by
  rw [← d]
  nlinarith [sq_nonneg (p-q), congrArg (fun a : ℝ => a^2) s]

theorem scalar_cost (a b c d : ℝ) (s : a+b+c+d=1)
    (h : 0 ≤ a) (k : 0 ≤ b) (m : 0 ≤ c) (n : 0 ≤ d) :
    a^2+b^2+c^2+d^2 ≤ 1 := by
  nlinarith [mul_nonneg h k,mul_nonneg h m,mul_nonneg h n,
    mul_nonneg k m,mul_nonneg k n,mul_nonneg m n,congrArg (fun x : ℝ => x^2) s]

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

theorem transport (Y Z D : Two) (c : ℂ) (h : Yᴴ * Z = c • (Dᴴ * D)) :
    (Y * Dᴴ)ᴴ * (Z * Dᴴ) = c • ((D * Dᴴ) * (D * Dᴴ)) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = D * (Yᴴ * Z) * Dᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

theorem transported_sum {ι : Type*} [Fintype ι] (Y Z : ι → Two)
    (D : Two) (c : ℂ) (h : ∑ i, (Y i)ᴴ * Z i = c • (Dᴴ * D)) :
    ∑ i, (Y i * Dᴴ)ᴴ * (Z i * Dᴴ) = c • ((D * Dᴴ) * (D * Dᴴ)) := by
  calc
    _ = D * (∑ i, (Y i)ᴴ * Z i) * Dᴴ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

theorem square_components (u v w r : ℂ) (h : u^2+v*w=r) :
    (1+u)^2+v*w=1+r+2*u ∧
    (1+u)*v+v*(1-u)=2*v ∧
    w*(1+u)+(1-u)*w=2*w ∧
    (1-u)^2+w*v=1+r-2*u := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination h
  · ring
  · ring
  · linear_combination h

theorem inverse_components (u v w r : ℂ) (h : u^2+v*w=r) :
    (1+u)*(1-u)-v*w=1-r ∧
    -(1+u)*v+v*(1+u)=0 ∧
    w*(1-u)-(1-u)*w=0 ∧
    (1-u)*(1+u)-w*v=1-r := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

theorem moment_relations (g a b x y t c : ℂ)
    (h : 4*g=(1+t)*c) (u : 2*a=x*c) (v : 2*b=y*c) :
    y*a=x*b ∧ (1+t)*a=2*x*g ∧ 4*(a-x*g)=(1-t)*x*c := by
  refine ⟨?_,?_,?_⟩
  · linear_combination y*u/2-x*v/2
  · linear_combination (1+t)*u/2-x*h/2
  · linear_combination 2*u-x*h

end
end Q733.NullityFactors
