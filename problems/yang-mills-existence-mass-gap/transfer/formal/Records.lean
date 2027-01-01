import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Finite estimates for reading a thermal spectrum from two records.
The comparison uses decreasing singular lists, specified by nonnegative
increments of nested initial segments. The existence of the Wilson
history and the simulation estimates are separate analytic inputs. -/
noncomputable section
open Finset Real

namespace YangMills.Records

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A sorted nonnegative list given by the sizes of its drops. -/
def levels [LinearOrder ι] (a : ι → ℝ) (i : ι) : ℝ :=
  ∑ k, if i ≤ k then a k else 0

structure Budget (C : ι → ι → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ C i j
  row : ∀ i, ∑ j, C i j ≤ 1
  col : ∀ j, ∑ i, C i j ≤ 1

/-- The product of the two overlaps of singular bases.
Bounds on the two sums of squares on either side are Bessel bounds. -/
theorem overlaps (L R : ι → ι → ℝ)
    (lr : ∀ i, ∑ j, L i j ^ 2 ≤ 1) (lc : ∀ j, ∑ i, L i j ^ 2 ≤ 1)
    (rr : ∀ i, ∑ j, R i j ^ 2 ≤ 1) (rc : ∀ j, ∑ i, R i j ^ 2 ≤ 1) :
    Budget (fun i j => |L i j * R i j|) := by
  have aux (u v : ι → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1) (hv : ∑ i, v i ^ 2 ≤ 1) :
      ∑ i, |u i * v i| ≤ 1 := by
    have h : ∑ i, 2 * |u i * v i| ≤ ∑ i, (u i ^ 2 + v i ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      rcases le_total 0 (u i * v i) with hp|hp
      · rw [abs_of_nonneg hp]; nlinarith only [sq_nonneg (u i - v i)]
      · rw [abs_of_nonpos hp]; nlinarith only [sq_nonneg (u i + v i)]
    rw [← mul_sum, sum_add_distrib] at h
    linarith only [hu,hv,h]
  exact ⟨fun _ _ => abs_nonneg _, fun i => aux (L i) (R i) (lr i) (rr i),
    fun j => aux (fun i => L i j) (fun i => R i j) (lc j) (rc j)⟩

section Order
variable [LinearOrder ι] {C : ι → ι → ℝ}

def start (k : ι) := univ.filter (· ≤ k)

theorem rectangle (h : Budget C) (k l : ι) :
    ∑ i ∈ start k, ∑ j ∈ start l, C i j ≤ ∑ _i ∈ start (min k l), (1 : ℝ) := by
  rcases le_total k l with hkl|hlk
  · rw [min_eq_left hkl]
    refine sum_le_sum fun i _ => le_trans ?_ (h.row i)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => h.nn i j)
  · rw [min_eq_right hlk, sum_comm]
    refine sum_le_sum fun j _ => le_trans ?_ (h.col j)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h.nn i j)

lemma expand (a f : ι → ℝ) :
    (∑ i, levels a i * f i) = ∑ k, a k * ∑ i ∈ start k, f i := by
  unfold levels start
  simp only [sum_mul, mul_sum, sum_filter, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [sum_comm]

theorem sorted (h : Budget C) (a b : ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    ∑ i, levels a i * (∑ j, levels b j * C i j) ≤ ∑ i, levels a i * levels b i := by
  rw [expand, expand a (levels b)]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha k)
  have e : ∑ i ∈ start k, levels b i =
      ∑ l, b l * (∑ _i ∈ start (min k l), (1 : ℝ)) := by
    unfold levels
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    unfold start
    simp only [sum_filter, le_min_iff, mul_one, ← ite_and]
  simp_rw [expand b]
  rw [sum_comm, e]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (rectangle h k l) (hb l)

/-- A conditional finite singular-value estimate. Input is the
Hilbert-Schmidt scalar product in two singular bases. -/
theorem contract (a b : ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (L R : ι → ι → ℝ) (budget : Budget (fun i j => |L i j * R i j|))
    (x y : κ → ℝ)
    (normX : ∑ k, x k ^ 2 = ∑ i, levels a i ^ 2)
    (normY : ∑ k, y k ^ 2 = ∑ i, levels b i ^ 2)
    (pair : ∑ k, x k * y k =
     ∑ i, levels a i * (∑ j, levels b j * (L i j * R i j))) :
    ∑ i, (levels a i - levels b i)^2 ≤ ∑ k, (x k - y k)^2 := by
  have pos (v : ι → ℝ) (hv : ∀ k, 0 ≤ v k) (i : ι) : 0 ≤ levels v i := by
    refine sum_nonneg fun k _ => ?_
    split
    · exact hv k
    · exact le_rfl
  have hit : ∑ k, x k * y k ≤ ∑ i, levels a i * levels b i := by
    rw [pair]
    refine le_trans ?_ (sorted budget a b ha hb)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pos a ha i)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) (pos b hb j)
  simp only [sub_sq, mul_assoc (2 : ℝ), sum_add_distrib, sum_sub_distrib, ← mul_sum,
             normX, normY]
  linarith only [hit]
end Order

theorem weights (p q : ι → ℝ)
    (one : ∑ i, p i ^ 2 = 1) (two : ∑ i, q i ^ 2 = 1) :
    (∑ i, |p i ^ 2 - q i ^ 2|)^2 ≤ 4 * ∑ i, (p i - q i)^2 := by
  have a : ∑ i, (p i + q i)^2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * p i ^ 2 + 2 * q i ^ 2) :=
        sum_le_sum fun i _ => by nlinarith only [sq_nonneg (p i - q i)]
      _ ≤ 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, one, two]; norm_num
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |p i - q i|) (fun i => |p i + q i|)
  simp only [sq_abs, ← abs_mul, mul_comm (_ - _ : ℝ) (_ + _), ← sq_sub_sq] at h
  exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right a (by positivity))

/-- Conditional moments m, c, k and v of z, z², z³ and z⁴ satisfy
two Cauchy inequalities. Hence m² v dominates c³. -/
theorem interpolate (m c k v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (h : c^2 ≤ m*k) (g : k^2 ≤ c*v) : c^3 ≤ m^2*v := by
  rcases hc.eq_or_lt with hz|hp
  · subst c
    simpa using mul_nonneg (sq_nonneg m) hv
  apply le_of_mul_le_mul_left _ hp
  calc
    c*c^3 = (c^2)^2 := by ring
    _ ≤ (m*k)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = m^2*k^2 := by ring
    _ ≤ m^2*(c*v) := mul_le_mul_of_nonneg_left g (sq_nonneg _)
    _ = c*(m^2*v) := by ring

#print axioms overlaps
#print axioms rectangle
#print axioms expand
#print axioms sorted
#print axioms contract
#print axioms weights
#print axioms interpolate


namespace Binary

omit [Fintype ι] in
/-- On the traceless subspace the first g-1 eigenvalues have total
at most g-1. At least one unit of trace must remain. -/
theorem trace (s t : Finset ι) (e : ι → ℝ) (b : ℝ)
    (hs : ∀ i ∈ s, e i ≤ 1) (ht : ∀ i ∈ t, e i ≤ b)
    (supply : (s.card : ℝ) + 1 ≤ (∑ i ∈ s, e i) + ∑ i ∈ t, e i) :
    1 ≤ (t.card : ℝ) * b := by
  have a : ∑ i ∈ s, e i ≤ (s.card : ℝ) := by
    simpa using (sum_le_sum hs : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1:ℝ))
  have c : ∑ i ∈ t, e i ≤ (t.card : ℝ) * b := by
    simpa using (sum_le_sum ht : ∑ i ∈ t, e i ≤ ∑ _i ∈ t, b)
  linarith only [a,c,supply]

/-- An error in a mixed moment and in its two marginal means. -/
theorem cov (x y x' y' m m' η : ℝ) (hx : |x'| ≤ 1) (hy : |y| ≤ 1)
    (hm : |m-m'| ≤ 2*η) (dx : |x-x'| ≤ 2*η) (dy : |y-y'| ≤ 2*η) :
    |(m-x*y)-(m'-x'*y')| ≤ 6*η := by
  have a : |(x-x')*y| ≤ 2*η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans dx
  have b : |x'*(y-y')| ≤ 2*η := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans dy
  rw [show (m-x*y)-(m'-x'*y') = (m-m')-((x-x')*y+x'*(y-y')) by ring]
  exact (abs_sub _ _).trans (by linarith only [hm,a,b,abs_add_le ((x-x')*y) (x'*(y-y'))])

def quad (u : ι → ℝ) (A : ι → ι → ℝ) := ∑ i, ∑ j, u i * u j * A i j

/-- Entrywise simulation errors for the covariance need not be symmetric. -/
theorem perturb (u : ι → ℝ) (A B : ι → ι → ℝ) (δ : ℝ)
    (unit : ∑ i, u i ^ 2 = 1)
    (close : ∀ i j, |A i j - B i j| ≤ δ) :
    quad u A ≤ quad u B + (Fintype.card ι : ℝ) * δ := by
  have h : quad u A - quad u B ≤ ∑ i, ∑ j, (u i ^ 2 + u j ^ 2) * (δ/2) := by
    unfold quad
    simp only [← sum_sub_distrib, ← mul_sub]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have b : |u i * u j| ≤ (u i ^ 2 + u j ^ 2)/2 := by
      apply abs_le.mpr
      constructor
      · nlinarith only [sq_nonneg (u i + u j)]
      · nlinarith only [sq_nonneg (u i - u j)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul b (close i j) (abs_nonneg _) (by positivity)).trans (by linarith)
  simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, unit, ← mul_sum] at h
  linarith only [h]

/-- Fixed unit combination of tests. The input is the expansion of the
fine covariance over weighted transfer pairs, the selected block of
pairs, and the pairing of the compressed reading against a traceless
unit combination of eigenmatrices. All indices are finite here. -/
theorem detect (u b : ι → ℝ) (A B : ι → ι → ℝ)
    (s : Finset κ) (w D I C : κ → ℝ) (p δ a c : ℝ)
    (unit : ∑ i, u i ^ 2 = 1) (cb : ∀ i, c ≤ b i)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hw : ∀ k, 0 ≤ w k)
    (low : ∀ k ∈ s, p ≤ w k)
    (decomp : quad u A = ∑ k, w k * (D k - a * I k)^2)
    (frame : ∑ k ∈ s, C k * D k = ∑ i, u i ^ 2 * b i)
    (traceless : ∑ k ∈ s, C k * I k = 0)
    (norm : ∑ k ∈ s, C k ^ 2 = 1)
    (close : ∀ i j, |A i j - B i j| ≤ δ) :
    p * c ^ 2 ≤ quad u B + (Fintype.card ι : ℝ) * δ := by
  have l : c ≤ ∑ k ∈ s, C k * (D k - a * I k) := by
    have h : (∑ i, u i ^ 2 * c) ≤ ∑ i, u i ^ 2 * b i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cb i) (sq_nonneg _)
    rw [← sum_mul, unit, one_mul] at h
    simp_rw [mul_sub, mul_left_comm (C _) a, sum_sub_distrib, ← mul_sum, traceless,
      mul_zero, sub_zero, frame]
    exact h
  have cs := sum_mul_sq_le_sq_mul_sq s C (fun k => D k - a * I k)
  rw [norm, one_mul] at cs
  refine le_trans ?_ (perturb u A B δ unit close)
  rw [decomp]
  calc
    _ ≤ p * ∑ k ∈ s, (D k - a * I k)^2 :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hc l 2).trans cs) hp
    _ ≤ ∑ k ∈ s, w k * (D k - a * I k)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (low k hk) (sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => mul_nonneg (hw k) (sq_nonneg _))

#print axioms trace
#print axioms cov
#print axioms perturb
#print axioms detect

end Binary
end YangMills.Records
