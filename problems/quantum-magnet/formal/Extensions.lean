import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Further checked implications used in the manuscripts.
The plane-ring lemma isolates the finite-support convolution step.
Existence of the plane, the regular annihilator and the free embedding
come from the commutative algebra argument in the paper.
-/
namespace Screening
section Recurrence
variable {k : Type*} [CommRing k] {G : Type*} [CommGroup G] {ι : Type*}

/-- A fixed row of a finite propagation map has finite support in the
input translation. No translation invariance of the map is assumed.
The coefficient ring can have zero divisors. -/
theorem planeZero (r : MonoidAlgebra k G)
    (reg : ∀ a : MonoidAlgebra k G, r * a = 0 → a = 0)
    (f : G → ι → k)
    (locality : ∀ j : ι, ∃ a : MonoidAlgebra k G, ∀ t : G, a t = f t⁻¹ j)
    (relation : ∀ t j, ∑ s ∈ r.support, r s * f (s * t) j = 0) :
    ∀ t j, f t j = 0 := by
  intro t j
  obtain ⟨a, ha⟩ := locality j
  have hz : r * a = 0 := by
    ext x
    rw [MonoidAlgebra.mul_apply_left]
    simpa only [Finsupp.sum, ha, mul_inv_rev, inv_inv, mul_comm, Finsupp.zero_apply] using
      relation x⁻¹ j
  have az := reg a hz
  have h := ha t⁻¹
  rw [inv_inv, az] at h
  exact h.symm
end Recurrence

section Tetrahedron
abbrev Col := ℝ × ℝ × ℝ

/-- M + 6I for the four-face Fourier dynamics, with v = 1-u. -/
def centered (u : ℝ) (c : Col) : Col :=
  ((6-12*u)*c.1+4*(1-u)*c.2.1,
   2*u*c.1+2*(1-u)*c.2.2, 4*u*c.2.1+(12*u-6)*c.2.2)

def score (c : Col) : ℝ := 3*c.1+6*c.2.1+c.2.2

/-- Cubic reduction on arbitrary columns, including out-of-equilibrium ones. -/
theorem centeredCube (u : ℝ) (c : Col) :
    let v := centered u c
    let q₂ := 36-128*u*(1-u)
    centered u (centered u v) =
      (q₂*v.1, q₂*v.2.1, q₂*v.2.2) := by
  dsimp [centered]
  ext <;> ring

/-- These three moments determine the three scalar exponentials. -/
theorem centeredMoments (u : ℝ) :
    let v : Col := (1,0,0)
    score v = 3 ∧ score (centered u v) = 18 - 24*u ∧
      score (centered u (centered u v)) = 108 - 336*u + 272*u^2 := by
  dsimp [centered,score]
  constructor
  · ring
  constructor <;> ring

theorem discriminant (u : ℝ) : 4 ≤ 36-128*u*(1-u) := by
  nlinarith [sq_nonneg (2*u-1)]

/-- A cancellation-safe slow rate. -/
theorem slowRate (u q : ℝ) (hq : q^2 = 36-128*u*(1-u)) (hp : 0 < q) :
    6-q = 128*u*(1-u)/(6+q) := by
  apply (eq_div_iff (by linarith : 6+q ≠ 0)).2
  nlinarith

/-- The best correction at the all-violated syndrome retains one
of three characters. The third sign is necessarily opposite. -/
theorem fullSector (d s t : ℝ) (hd : 0 ≤ d)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    d*(s+t-s*t) ≤ d := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith

/-- Ordering the highest eigenvalues of the spin-zero and spin-one
blocks of the exchange readout. -/
theorem exchangeTop (p₀ p₁ p₂ p₃ p₄ p₅ : ℝ)
    (tr : p₀ + p₁ + p₂ + p₃ + p₄ + p₅ = 1)
    (hx : 0 ≤ p₀-p₁) (hy : 0 ≤ p₃-p₄) (hz : 0 ≤ p₀+p₁-p₂) :
    p₁ ≤ p₀ ∧ p₂/2 ≤ p₀ ∧ p₄ ≤ p₃ ∧
    p₀ + p₃/2 + p₅/4 =
      (1 + 2*(p₀-p₁) + (p₃-p₄) + (p₀+p₁-p₂))/4 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Tetrahedron
#print axioms planeZero
#print axioms centeredCube
#print axioms centeredMoments
#print axioms discriminant
#print axioms slowRate
#print axioms fullSector
#print axioms exchangeTop
end Screening
