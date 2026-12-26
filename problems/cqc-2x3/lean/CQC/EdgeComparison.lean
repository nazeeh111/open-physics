import CQC.TrialCap
import CQC.EdgePayment

/-! Reduction to the two qutrit inequalities in Appendix C. -/

noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

/-- Data used by the two fixed comparisons. T is Hermitian with
Hilbert--Schmidt norm one. Both readouts are centered at T². -/
def admissible (T U V : Mat B) : Prop :=
  T.IsHermitian ∧ (trace (T*T)).re = 1 ∧
    expect (T*T) U = 0 ∧ expect (T*T) V = 0 ∧
    ∃ (D E : Frame B) (a b : B → ℝ), unbiased D E ∧
      Resolves U D a ∧ Resolves V E b ∧ ∀ i, -2 ≤ b i ∧ b i ≤ 1/100

def squareTrace (U : Mat B) := (trace (U*U)).re/3

def mixScore (U V : Mat B) :=
  U - (Edge.lam/2) • (U*V+V*U) - V

def comparisonAt (d : ℝ) (T U V : Mat B) : Prop :=
  gamma (T*T) T (mixScore U V) ≤
    1114/1000*expect (T*T) (U*U) + 30*expect (T*T) (V*V) +
      d*expect (T*T) (U*V+V*U) + 15/1000*squareTrace U*skew (T*T) T V

def endpoint (d : ℝ) := ∀ T U V, admissible T U V → comparisonAt d T U V

structure CapTests : Prop where
  high : endpoint (1/20)
  low : endpoint 0

theorem CapTests.interpolate (h : CapTests) {d : ℝ} (hd : 0 ≤ d) (ht : d ≤ 1/20)
    {T U V : Mat B} (a : admissible T U V) : comparisonAt d T U V := by
  have x := h.high T U V a
  have y := h.low T U V a
  unfold comparisonAt at x y ⊢
  rcases le_total 0 (expect (T*T) (U*V+V*U)) with e|e
  · linarith only [y,mul_nonneg hd e]
  linarith only [x,mul_le_mul_of_nonpos_right ht e]

theorem tr_scale (U : Mat B) (r : ℝ) : squareTrace (r • U) = r^2*squareTrace U := by
  simp only [squareTrace,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem skew_scale (C T V : Mat B) (r : ℝ) : skew C T (r • V) = r^2*skew C T V := by
  simp only [skew,Matrix.mul_smul,Matrix.smul_mul,exp_scale,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem scale_square (C U : Mat B) (r : ℝ) :
    expect C ((r • U)*(r • U)) = r^2*expect C (U*U) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,exp_scale,exp_scale,sq,mul_assoc]

theorem scale_jordan (C U V : Mat B) (r s : ℝ) :
    expect C ((r • U)*(s • V)+(s • V)*(r • U)) =
      r*s*expect C (V*U+U*V) := by
  rw [show (r • U)*(s • V)+(s • V)*(r • U) = (r*s) • (V*U+U*V) by
    simp only [Matrix.smul_mul,Matrix.mul_smul]
    module]
  exact exp_scale _ _ _

theorem mix_scale (U V : Mat B) {m q e : ℝ} (hq : q ≠ 0) :
    q • mixScore ((m/q) • V) (e • U) =
      m • V + (-q*e) • U + (-(Edge.lam*m*e)/2) • (U*V+V*U) := by
  have f : q • ((m/q) • V) = m • V := by rw [smul_smul,mul_div_cancel₀ _ hq]
  rw [mixScore,smul_sub,smul_sub,smul_comm q (Edge.lam/2),smul_add,
    ← Matrix.smul_mul,← Matrix.mul_smul,f,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul]
  module

end CQC.Cover.Physical.Bloch
