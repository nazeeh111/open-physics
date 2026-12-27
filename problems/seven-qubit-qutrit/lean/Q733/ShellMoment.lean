import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A two-sided lower bound for the fourth trace from two Rayleigh
estimates. The two subspaces need not be orthogonal. -/
namespace Q733.ShellMoment
open Matrix Finset
open scoped Matrix
noncomputable section
set_option maxHeartbeats 2200000

variable {ι : Type*} [Fintype ι]

theorem tangent (x c : ℝ) :
    4*c^3*x - 3*c^4 ≤ x^4 := by
  have q := mul_nonneg (sq_nonneg (x-c))
    (add_nonneg (sq_nonneg (x+c)) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sq_nonneg c)))
  linarith only [q]

theorem signed_tangents (x c p r : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) :
    4*c^3*(p*x)-4*c^3*(r*x)-3*c^4*(p+r) ≤ x^4 := by
  have e := mul_le_mul_of_nonneg_right hp.2 (pow_nonneg (sq_nonneg (x^2)) 1)
  have f := mul_le_mul_of_nonneg_right hr.2 (pow_nonneg (sq_nonneg (x^2)) 1)
  by_cases h : 0 ≤ 4*c^3*x
  · have a := mul_le_mul_of_nonneg_left (tangent x c) hp.1
    have b := mul_nonneg hr.1 (add_nonneg h
      (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (by positivity : 0 ≤ c^4)))
    linarith only [a,b,e]
  · have a := mul_le_mul_of_nonneg_left (tangent (-x) c) hr.1
    have b := mul_nonneg hp.1 (add_nonneg (neg_nonneg.mpr (le_of_not_ge h))
      (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) (by positivity : 0 ≤ c^4)))
    linarith only [a,b,f]

theorem sum_lower (x p r : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (sp : ∑ i, p i = 2) (sr : ∑ i, r i = 2)
    (bp : 2*(199/100) ≤ ∑ i, p i*x i)
    (br : ∑ i, r i*x i ≤ -2*(199/100)) :
    125/2 < ∑ i, (x i)^4 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    signed_tangents (x i) (199/100) (p i) (r i) (hp i) (hr i))
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_add_distrib, sp, sr] at h
  linarith

variable [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

omit [DecidableEq ι] in
theorem diagonal_nonneg (P : Mat ι) (hp : Pᴴ = P) (ep : P*P = P) (i : ι) :
    0 ≤ (P i i).re := by
  have e : P*Pᴴ=P := by rw [hp,ep]
  calc
    _ ≤ ((P*Pᴴ) i i).re := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
      exact sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    _ = _ := by rw [e]

theorem diagonal_interval (P : Mat ι) (hp : Pᴴ = P) (ep : P*P = P) (i : ι) :
    0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  have hc : (1-P)ᴴ=1-P := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp]
  have ec : (1-P)*(1-P)=1-P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ep, sub_self, sub_zero]
  have bound := diagonal_nonneg (1-P) hc ec i
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at bound
  exact ⟨diagonal_nonneg P hp ep i,sub_nonneg.mp bound⟩

theorem rotate_projection (P U : Mat ι) (hp : Pᴴ=P) (ep : P*P=P)
    (unit : U*Uᴴ=1) (i : ι) :
    0 ≤ ((Uᴴ*P*U) i i).re ∧ ((Uᴴ*P*U) i i).re ≤ 1 := by
  apply diagonal_interval
  · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hp,Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᴴ*P) U Uᴴ, unit,
      Matrix.mul_one, Matrix.mul_assoc Uᴴ P P, ep]

theorem rotate_trace (P U : Mat ι) (unit : U*Uᴴ=1) :
    ∑ i, ((Uᴴ*P*U) i i).re = (trace P).re := by
  rw [← Complex.re_sum]
  change (trace (Uᴴ*P*U)).re = _
  rw [trace_mul_cycle, unit, Matrix.one_mul]

theorem rotate_test (P U : Mat ι) (x : ι → ℝ) :
    ∑ i, ((Uᴴ*P*U) i i).re * x i =
    (trace (P*(U*diagonal (fun i => (x i : ℂ))*Uᴴ))).re := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc P, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  simp only [trace,diag_apply, Matrix.mul_diagonal, Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem fourth [Nonempty ι] (T : Mat ι) (h : T.IsHermitian) :
    (trace ((T*T)*(T*T))).re = ∑ i, (h.eigenvalues i)^4 := by
  let U : Mat ι := h.eigenvectorUnitary
  let D : Mat ι := diagonal (fun i => (h.eigenvalues i : ℂ))
  have unit : star U * U = 1 := mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
  have diag : T = U * D * star U := h.spectral_theorem
  have squ (X : Mat ι) : (U*X*star U)*(U*X*star U) = U*(X*X)*star U := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U*X) (star U) U,
      unit, Matrix.mul_one, Matrix.mul_assoc U X X]
  have eq : (T*T)*(T*T) = U*((D*D)*(D*D))*star U := by
    rw [diag,squ,squ]
  rw [eq, trace_mul_cycle, unit, Matrix.one_mul]
  unfold D
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  exact sum_congr rfl fun i _ => by ring

theorem obstruction (P R T : Mat (Fin 21))
    (hp : Pᴴ=P) (ep : P*P=P) (hr : Rᴴ=R) (er : R*R=R)
    (tp : (trace P).re = 2) (tr : (trace R).re = 2)
    (ht : T.IsHermitian)
    (bp : 2*(199/100) ≤ (trace (P*T)).re)
    (br : (trace (R*T)).re ≤ -2*(199/100))
    (cap : (trace ((T*T)*(T*T))).re < 125/2) : False := by
  let U : Mat (Fin 21) := ht.eigenvectorUnitary
  have unit : U*Uᴴ=1 := (mem_unitaryGroup_iff.mp ht.eigenvectorUnitary.property)
  have spect : T = U*diagonal (fun i => (ht.eigenvalues i : ℂ))*Uᴴ := ht.spectral_theorem
  rw [fourth T ht] at cap
  have u := sum_lower ht.eigenvalues _ _ (rotate_projection P U hp ep unit)
    (rotate_projection R U hr er unit) ((rotate_trace P U unit).trans tp)
    ((rotate_trace R U unit).trans tr)
  rw [rotate_test,rotate_test,← spect] at u
  exact (not_lt_of_ge cap.le) (u bp br)

end
end Q733.ShellMoment
