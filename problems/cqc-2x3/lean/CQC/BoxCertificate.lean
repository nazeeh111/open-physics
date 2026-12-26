import CQC.PriceComparison

/-! A coefficient witness for a qutrit comparison. The same
bordered rule handles two orders with an auxiliary square, two
orders without it, and a single reverse trial. A zero auxiliary
column and positive unit pivot implement the case with no border. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing
open CQC.Rotation
open scoped Matrix ComplexOrder

abbrev Coeff := Fin 7 → Fin 7 → ℝ

structure Certificate (r : ℕ) where
  E : Coeff
  F : Coeff
  N : Coeff
  D : Coeff
  m : Fin r → Fin 7 → ℝ
  h : Fin r → ℝ
  k : Fin 7 → ℝ
  pivot : ℝ

namespace Certificate

variable {r : ℕ} (b : Certificate r)

structure Valid : Prop where
  weights : ∀ j, 0 < b.h j
  pivot : 0 < b.pivot
  small : ∀ v t, 0 ≤ quadratic b.E v - quadratic b.N v +
    2*t*row b.k v + b.pivot*t^2
  large : ∀ v t y, 0 ≤ quadratic b.E v - quadratic b.N v +
    quadratic b.F v + quadratic b.D v + border b.m b.h v y +
    2*t*row b.k v + b.pivot*t^2

def test (C : Mat B) (Z : Fin 7 → Mat B) (θ : ℝ) :=
  0 ≤ Price.arithmetic C Z b.N - Price.priced C Z b.D + θ

def value (C : Mat B) (Z : Fin 7 → Mat B) (θ : ℝ) :=
  Price.arithmetic C Z b.E + Price.priced C Z b.F + θ -
    square C (Price.linear Z b.k) / b.pivot - Price.charges C Z b.m b.h

theorem nonnegative (hv : b.Valid) {C : Mat B} (hc : C.PosSemidef) {Z : Fin 7 → Mat B}
    (hz : ∀ i, (Z i).IsHermitian) {θ : ℝ} (ht : b.test C Z θ) :
    0 ≤ b.value C Z θ := by
  have ha := Price.compare hc hz b.E b.F b.N b.D b.m b.h b.k b.pivot θ hv.weights
    hv.pivot ht hv.small hv.large
  unfold value
  linarith only [ha]

end Certificate

def features (U V : Mat B) : Fin 7 → Mat B :=
  ![U,V,U*U,V*V,symmProd U V,symmProd U (symmProd U V),symmProd V (symmProd U V)]

theorem features_star {U V : Mat B} (hu : U.IsHermitian) (hv : V.IsHermitian) :
    ∀ i, (features U V i).IsHermitian := by
  have hC := prod_star hu hv
  have hU : (U*U).IsHermitian := by rw [IsHermitian,conjTranspose_mul,hu.eq]
  have hV : (V*V).IsHermitian := by rw [IsHermitian,conjTranspose_mul,hv.eq]
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact hU
  · exact hV
  · exact hC
  · exact prod_star hu hC
  exact prod_star hv hC

end CQC.Cover.Boxes
