import Q733.ErrorSpan
import Q733.Code
import Q733.Weights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The three-projector calculation uses the single-error space. These lemmas
establish the Pauli multiplication step, the triangle test on the remaining
coefficients, and the dimension and norm consequences. The rows and their
coefficient bounds are verified by a separate integer calculation. -/

namespace Q733.Binary.ErrorSupport
open Matrix Finset Module
open scoped Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem wt_add (p q : Label) : wt (p+q) ≤ wt p + wt q := by
  rw [wt, wt, wt, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [cell, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  split_ifs with a b c
  all_goals first | omega | simp_all

/-- Orthogonality to all products of two errors at most one site each. -/
theorem transitions (v x : Col)
    (h : ∀ r, wt r ≤ 2 → vᴴ * W r * x = 0)
    (p q : Label) (hp : wt p ≤ 1) (hq : wt q ≤ 1) :
    (W p * v)ᴴ * (W q * x) = 0 := by
  have e : wt (p+q) ≤ 2 := (wt_add _ _).trans (Nat.add_le_add hp hq)
  rw [Matrix.conjTranspose_mul, adj, trans, ← Matrix.mul_assoc,
      Matrix.mul_assoc vᴴ, Matrix.smul_mul, product, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, h (p+q) e,
      smul_zero, smul_zero]

abbrev Space := EuclideanSpace ℂ Ket
abbrev Small := {p : Label // wt p ≤ 2}

def column (v : Space) : Col := Matrix.of fun r _ => v r

def analysisMap (V : Encoding) : Space →ₗ[ℂ] (Small → Fin 3 → ℂ) where
  toFun x p i := ((V i)ᴴ * W p.val * column x) () ()
  map_add' x y := by
    have a : column (x+y) = column x + column y := by ext; rfl
    ext p i
    simp only [a, Matrix.mul_add, Matrix.add_apply, Pi.add_apply]
  map_smul' z x := by
    have a : column (z • x) = z • column x := by ext; rfl
    ext p i
    simp only [a, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

theorem vanishing (V : Encoding) (x : Space)
    (hx : x ∈ LinearMap.ker (analysisMap V)) (i : Fin 3)
    (r : Label) (hr : wt r ≤ 2) :
    (V i)ᴴ * W r * column x = 0 := by
  ext a b
  cases a
  cases b
  exact congrFun (congrFun (LinearMap.mem_ker.mp hx) ⟨r,hr⟩) i

theorem dim : finrank ℂ Space = 128 := by
  simp [Space, Ket, Site, Bit, Fintype.card_fun, ZMod.card]

theorem rank (V : Encoding)
    (exclude : ∀ x : Fin 5 → Space, Orthonormal ℂ x →
      (∀ j i r, wt r ≤ 2 → (V i)ᴴ * W r * column (x j) = 0) →
      (∀ j i p q, wt p ≤ 1 → wt q ≤ 1 → (W p * V i)ᴴ * (W q * column (x j)) = 0) →
      False) :
    124 ≤ finrank ℂ (LinearMap.range (analysisMap V)) := by
  have hk : finrank ℂ (LinearMap.ker (analysisMap V)) < 5 := by
    by_contra! h
    obtain ⟨x,hx,hk⟩ := ErrorSpan.orthogonal_family _ h
    have low := fun j => vanishing V (x j) (hk j)
    exact exclude x hx low fun j i => transitions (V i) (column (x j)) (low j i)
  have b := (analysisMap V).finrank_range_add_finrank_ker
  rw [dim] at b
  omega

theorem remainder {ι : Type} (s : Finset ι) (x r : ι → ℝ) (h : ∀ i ∈ s, |x i| ≤ 1) :
    ∑ i ∈ s, r i * x i ≤ ∑ i ∈ s, |r i| := by
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    _ ≤ |r i * x i| := le_abs_self _
    _ = |r i| * |x i| := abs_mul _ _
    _ ≤ |r i| * 1 := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
    _ = |r i| := mul_one _

theorem certify {ι : Type} (s : Finset ι) (x r : ι → ℝ)
    (q D C : ℝ) (h : ∀ i ∈ s, |x i| ≤ 1) (hp : 0 < D)
    (forms : 0 ≤ D*q + C + ∑ i ∈ s, r i * x i)
    (margin : D + 20000 * (C + ∑ i ∈ s, |r i|) < 0) :
    1/20000 < q := by
  by_contra! hq
  have ht := mul_le_mul_of_nonneg_left hq hp.le
  linarith only [remainder s x r h,forms,margin,ht]

theorem spectral (a b e t : ℝ)
    (hu : a ≤ 10000*e) (ht : b/20000 < t^2)
    (hb : t^2 ≤ 2*(210000*e + 210*a)) (he : 0 ≤ e) :
    (a+b) / 100000000000 < e := by
  linarith only [hu,ht,hb,he]

/-- The ordered products of a single error with either the identity or
another single error, evaluated on an arbitrary physical operator. -/
theorem two_steps (P : Op) :
    singles (P + singles P) =
        (21:ℂ) • P + (3:ℂ) • singles P + (2:ℂ) • pairs P := by
  let L := singles.comp ((LinearMap.id : Op →ₗ[ℂ] Op) + singles)
  let R := (21:ℂ) • (LinearMap.id : Op →ₗ[ℂ] Op) + (3:ℂ) • singles + (2:ℂ) • pairs
  have e (p : Label) : L (W p) = R (W p) := by
    simp only [L,R,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,map_add,pairs_W,singles_W,map_smul,smul_smul,← add_smul]
    congr 1
    rw [aggregate_eval]
    ring
  change L P = R P
  apply smul_right_injective _ (by norm_num : (128:ℂ) ≠ 0)
  change (128:ℂ) • L P = (128:ℂ) • R P
  rw [← map_smul, ← map_smul, ← inverse P, map_sum, map_sum]
  exact sum_congr rfl fun p _ => by rw [map_smul,map_smul,e]

/-- The exact scale is 128 times the scale field of the data. -/
theorem recorded_margin :
    (10:ℤ)^80 + 20000 *
     (-5202687339536710928892446013660781382862324396367405101072365922854594023211
       + 20706763676111216410225376501753871325869205089673402418190557355674019241) < 0 := by
  decide +kernel

/-- Comparison of the projected and unprojected transition sums with
the energy of P plus the low-weight error projectors. -/
theorem comparison (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d ≤ 10000 * (21*a + 3*b + 2*c)) :
    c + d ≤ 210000 * (a + b + c) := by
  linarith only [hb,hc,hd]


end
end Q733.Binary.ErrorSupport
