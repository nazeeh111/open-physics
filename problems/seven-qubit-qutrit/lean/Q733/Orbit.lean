import Q733.Physical
import Mathlib.Tactic.Group

/-! Consequences of scalar error compression for the finite-rank
obstruction with permutations. The coset and modular computations
are checked independently. -/

namespace Q733.Orbit
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxHeartbeats 1000000

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
abbrev Ket (ι : Type*) := Matrix ι Unit ℂ
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

lemma between (V : Matrix ι κ ℂ) (E : Mat ι) (x y : Ket κ)
    (r : ℂ) (he : Vᴴ * E * V = r • (1 : Mat κ)) :
    (V * x)ᴴ * E * (V * y) = r • (xᴴ * y) := by
  calc
    _ = xᴴ * (Vᴴ * E * V) * y := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [he, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

theorem translate (V : Matrix ι κ ℂ) (E U T : Mat ι) (v : Ket ι)
    (x y : Ket κ) (r a : ℂ)
    (he : Vᴴ * E * V = r • (1 : Mat κ))
    (hv : vᴴ * E * v = r • (1 : Mat Unit))
    (hu : U * v = V * x) (ht : T * v = V * y)
    (hxy : xᴴ * y = a • (1 : Mat Unit)) :
    vᴴ * (Uᴴ * E * T - a • E) * v = 0 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hv, sub_eq_zero]
  calc
    _ = (U * v)ᴴ * E * (T * v) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hu, ht, between V E x y r he, hxy, smul_comm r a]

/-- A weighted sum of projected compression differences cannot reproduce
the projector containing a normalized logical vector. -/
theorem no_span {ι' : Type*} [Fintype ι'] (Y : Mat ι) (v : Ket ι)
    (B : ι' → Mat ι) (d : ι' → ℂ)
    (hv : vᴴ * v = (1 : Mat Unit)) (hy : Y * v = v)
    (hz : ∀ j, vᴴ * B j * v = 0) :
    ∑ j, d j • (Yᴴ * B j * Y) ≠ Yᴴ * Y := by
  intro h
  have hbr (A : Mat ι) : vᴴ * (Yᴴ * A * Y) * v = vᴴ * A * v := by
    calc
      _ = (Y * v)ᴴ * A * (Y * v) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hy]
  have w : (1 : Mat Unit) = 0 := by
    calc
      _ = (Y * v)ᴴ * (Y * v) := by rw [hy, hv]
      _ = vᴴ * (Yᴴ * Y) * v := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
        rw [← h, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hbr, hz, smul_zero]
  exact one_ne_zero w
end

/-- If the distance from an odd six-bit word to another odd word is
2k, the antipodal-pair indicator is a quadratic in the sign sum. -/
theorem antipodes (k : ℕ) (hk : k ≤ 3) :
    ((6 - 4 * (k : ℤ))^2 - 4) = if k = 0 ∨ k = 3 then 32 else 0 := by
  have u : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> decide

/-- A central commutator map on a perfect group is trivial.
Perfectness is used via the absence of nontrivial homomorphisms
with commuting range. -/
theorem central_lift {G : Type*} [Group G] (k : G)
    (perfect : ∀ f : G → G, (∀ a b, f (a*b) = f a * f b) →
      (∀ a b, f a * f b = f b * f a) → ∀ a, f a = 1)
    (central : ∀ a b : G, (a*k*a⁻¹*k⁻¹)*b = b*(a*k*a⁻¹*k⁻¹)) :
    ∀ a, a*k = k*a := by
  let f := fun a : G => a*k*a⁻¹*k⁻¹
  have m (a b : G) : f (a*b) = f a * f b := by
    calc
      _ = a * f b * k * a⁻¹ * k⁻¹ := by dsimp [f]; group
      _ = f b * f a := by rw [← central b a]; dsimp [f]; group
      _ = _ := central b (f a)
  intro a
  have h := perfect f m (fun u v => central u (f v)) a
  calc
    _ = f a * k * a := by dsimp [f]; group
    _ = _ := by rw [h, one_mul]

end
end Q733.Orbit
