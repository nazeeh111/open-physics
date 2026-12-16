import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Algebraic components of the timelike-boundary argument. The relation on
the quotient and the symmetry identities enter as explicit hypotheses.
No convergence or Hilbert-space domain assertion is built into the file.
-/
namespace CasimirBoundary

/-- Algebra of the two commuting idempotents in the real quotient.
The ambient operator ring need not be commutative. -/
theorem idempotents {R : Type*} [Ring R] (D K : R)
    (hk : K = -D - 4) (h : (D - 5) * (D - 4) = 0) :
    let E₄ := K + 9
    let E₅ := -(K + 8)
    E₄ + E₅ = 1 ∧ E₄ * E₅ = 0 ∧ E₅ * E₄ = 0 ∧
    E₄ * E₄ = E₄ ∧ E₅ * E₅ = E₅ ∧
    D * E₄ = 4 * E₄ ∧ D * E₅ = 5 * E₅ ∧
    K * E₄ = -8 * E₄ ∧ K * E₅ = -9 * E₅ := by
  subst K
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · noncomm_ring; norm_num [zsmul_eq_mul]
  · calc
      _ = -((D - 5) * (D - 4)) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = 0 := by rw [h, neg_zero]
  · calc
      _ = -((D - 5) * (D - 4)) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = 0 := by rw [h, neg_zero]
  · calc
      _ = (-D - 4 + 9) + (D - 5) * (D - 4) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = _ := by rw [h, add_zero]
  · calc
      _ = -(-D - 4 + 8) + (D - 5) * (D - 4) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = _ := by rw [h, add_zero]
  · calc
      _ = 4 * (-D - 4 + 9) - (D - 5) * (D - 4) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = _ := by rw [h, sub_zero]
  · calc
      _ = 5 * (-(-D - 4 + 8)) + (D - 5) * (D - 4) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = _ := by rw [h, add_zero]
  · calc
      _ = -8 * (-D - 4 + 9) + (D - 5) * (D - 4) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = _ := by rw [h, add_zero]
  · calc
      _ = -9 * (-(-D - 4 + 8)) - (D - 5) * (D - 4) := by noncomm_ring; norm_num [zsmul_eq_mul]
      _ = _ := by rw [h, sub_zero]

/-- The first derivative of the Gram pairing in logarithmic time. -/
def nextPair {M : Type*} [AddCommGroup M] [Module ℝ M]
    (g : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (A : M → M) (u v : M) : ℝ :=
  -g (A u) v - g u (A v)

/-- The radial cancellation uses neither an A,K commutator nor
symmetry of A on a single shell. -/
theorem radial {M : Type*} [AddCommGroup M] [Module ℝ M]
    (g : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (A K : M → M)
    (h : ∀ u v, g u v = g v u)
    (hk : ∀ u v, g (K u) v = g u (K v))
    (z : M) (b c : ℝ) :
    let F := fun x => K x + c • x + (4 : ℝ) • A (A x) + b • A x
    let T := g (A z) (A z) - g z (A (A z))
    let T' := nextPair g A (A z) (A z) - nextPair g A z (A (A z))
    g (F z) (A z) - g z (F (A z)) = -4 * T' + b * T := by
  dsimp only [nextPair]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hk z (A z), h (A (A z)) (A z)]
  ring

/-- Three shifts used in the iteration across tensor ranks. -/
theorem shifts (A : ℝ) :
    let D := 2 * A + 5
    (D - 2) * (D - 6) = 4 * A^2 + 4 * A - 3 ∧
    (D - 1) * (D - 5) = 4 * A^2 + 8 * A ∧
    8 + (D - 4)^2 = 9 + 4 * A^2 + 4 * A := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- A strictly positive weight remains after integration by parts
against a polynomially weighted, exponentially damped cutoff. -/
theorem coercive (b w e wp : ℝ) (hw : 0 ≤ w) (he : 8 * e ≤ b)
    (hd : -e * w ≤ wp) : (b / 2) * w ≤ b * w + 4 * wp := by
  linarith only [hd, mul_le_mul_of_nonneg_right he hw]

def boundaryPolynomial (m : ℕ) (z : ℝ) : ℝ :=
  (z + 8) * (z + 9)^(5*m+1) * (z + 5)^(4*m) * (z + 15)^(2*m)

/-- Multiplication of the three stage polynomials and the
two initial factors, valid for every log order. -/
theorem factorization (m : ℕ) (z : ℝ) :
    (z + 8) * (z + 9) *
        ((z + 9)^m * ((z + 15)^(2*m) * ((z + 5) * (z + 9))^(4*m))) =
      boundaryPolynomial m z := by
  unfold boundaryPolynomial
  rw [show 5*m+1 = m+4*m+1 by omega, pow_succ, pow_add, mul_pow]
  ring

theorem maxwell (m : ℕ) :
    boundaryPolynomial m (-8) = 0 ∧ boundaryPolynomial m (-12) ≠ 0 := by
  unfold boundaryPolynomial
  constructor
  · simp
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))

theorem chirality (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    let d := 3 + a
    let k := d * (4 - d) - 12
    k = -8 - (1 + a)^2 ∧ -12 < k ∧ k < -9 := by
  dsimp only
  exact ⟨by ring, by nlinarith, by nlinarith⟩

#print axioms idempotents
#print axioms radial
#print axioms shifts
#print axioms coercive
#print axioms factorization
#print axioms maxwell
#print axioms chirality

end CasimirBoundary

