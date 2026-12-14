import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.BigOperators

/-! # Finite two-copy cloning scores

We follow the register order and the score in the public problem statement
by @paramshah10, open-math-agents pull request 279130. The proof in this
library uses just the set of scores. -/

namespace Cloning.Game

open scoped ComplexOrder
noncomputable section

abbrev Q := Fin 2
abbrev X := Q × Q
abbrev Player (n : ℕ) := Q × Q × Fin n
abbrev World (n m : ℕ) := X × Player n × Player m
abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Hermiticity, a nonnegative complex quadratic form and trace one.
The first two conjuncts unfold Matrix.PosSemidef in mathlib 4.19. -/
def density {I : Type*} [Fintype I] (d : Mat I) :=
  (d.conjTranspose = d ∧
    ∀ z : I → ℂ, 0 ≤ dotProduct (star z) (Matrix.mulVec d z)) ∧ d.trace = 1

def reversible {I : Type*} [Fintype I] [DecidableEq I] (U : Mat I) :=
  U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1

def phi (r t : Q) : ℂ := if r = t then (↑(1 / Real.sqrt 2 : ℝ) : ℂ) else 0

def test (x r a b s c d : Q) : ℂ :=
  if x = 0 then phi r a * star (phi s c) * (if b = d then 1 else 0)
  else phi r b * star (phi s d) * (if a = c then 1 else 0)

def check {n m : ℕ} (x : X) : Mat (World n m) :=
  fun i j =>
    test x.1 i.1.1 i.2.1.1 i.2.2.1 j.1.1 j.2.1.1 j.2.2.1 *
    test x.2 i.1.2 i.2.1.2.1 i.2.2.2.1 j.1.2 j.2.1.2.1 j.2.2.2.1 *
    (if i.2.1.2.2 = j.2.1.2.2 then 1 else 0) *
    (if i.2.2.2.2 = j.2.2.2.2 then 1 else 0)

def both {n m : ℕ} (A : Mat (Player n)) (B : Mat (Player m)) : Mat (World n m) :=
  fun i j => (if i.1 = j.1 then 1 else 0) * A i.2.1 j.2.1 * B i.2.2 j.2.2

def score {n m : ℕ} (d : Mat (World n m))
    (A : X → Mat (Player n)) (B : X → Mat (Player m)) : ℝ :=
  (1/4 : ℝ) * ∑ x, (Matrix.trace (check x * both (A x) (B x) * d *
    (both (A x) (B x)).conjTranspose)).re

def attainable : Set ℝ :=
  { p | ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
    ∃ (d : Mat (World n m)) (A : X → Mat (Player n)) (B : X → Mat (Player m)),
    density d ∧ (∀ x, reversible (A x)) ∧ (∀ x, reversible (B x)) ∧ p = score d A B }

/-- A permutation acts on an output vector by reading the pulled address. -/
def matrix {I : Type*} [DecidableEq I] (p : Equiv.Perm I) : Mat I :=
  fun i j => if p i = j then 1 else 0

theorem reversible_matrix {I : Type*} [Fintype I] [DecidableEq I] (p : Equiv.Perm I) :
    reversible (matrix p) := by
  have adj : (matrix p).conjTranspose = matrix p.symm := by
    ext i j
    simp [matrix, p.symm_apply_eq, eq_comm]
  have prod (q : Equiv.Perm I) : matrix q * matrix q.symm = 1 := by
    ext i j
    simp only [matrix, Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Equiv.symm_apply_apply]
  rw [reversible, adj]
  exact ⟨prod p, prod p.symm⟩

theorem both_matrix {n m : ℕ} (p : Equiv.Perm (Player n)) (q : Equiv.Perm (Player m)) :
    both (matrix p) (matrix q) = matrix (Equiv.prodCongr (Equiv.refl X) (Equiv.prodCongr p q)) := by
  ext ⟨r,a,b⟩ ⟨s,c,d⟩
  simp only [both, matrix, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The real vector of amplitudes is normalized before forming a density matrix. -/
def pure {I : Type*} (w : I → ℝ) : Mat I :=
  fun i j => ↑(w i) * ↑(w j)

theorem pure_density {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∑ i, w i * w i = 1) :
    density (pure w) := by
  let V : Matrix I Unit ℂ := fun i _ => ↑(w i)
  have hv : pure w = V * V.conjTranspose := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pure, V]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro z
    rw [hv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have link : Matrix.vecMul (star z) V = star (Matrix.mulVec V.conjTranspose z) := by
      simpa only [Matrix.conjTranspose_conjTranspose, star_star] using
        Matrix.vecMul_conjTranspose V.conjTranspose (star z)
    rw [link]
    exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg _
  · simpa [Matrix.trace, Matrix.diag, pure] using congrArg Complex.ofReal hw

theorem permute_trace {I : Type*} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) (w : I → ℝ) (P : Mat I) :
    (P * matrix p * pure w * (matrix p).conjTranspose).trace =
      ∑ i, (∑ j, P i j * ↑(w (p j))) * ↑(w (p i)) := by
  have h : matrix p * pure w * (matrix p).conjTranspose = pure (w ∘ p) := by
    have u : matrix p * pure w = (fun i j => (↑(w (p i)) : ℂ) * ↑(w j) : Mat I) := by
      ext i j
      simp [matrix, Matrix.mul_apply, pure]
    rw [u]
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, matrix, pure]
  rw [Matrix.mul_assoc P, Matrix.mul_assoc P, h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pure,
    Function.comp_apply, Finset.sum_mul, mul_assoc]

end
end Cloning.Game
