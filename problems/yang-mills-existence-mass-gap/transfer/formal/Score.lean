import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The finite four-wall score identity, before passing to any
regulator limits. The magnitude of a score and the mixing of its two
time bands are separate inputs to the final bound. -/

noncomputable section
open Finset
namespace YangMills.Score
variable {I : Type*} [Fintype I]

abbrev Mat (I : Type*) := I → I → ℝ

def mul (A B : Mat I) : Mat I := fun i j => ∑ t, A i t * B t j
def tr (A : Mat I) : ℝ := ∑ i, A i i

/-- The four kernels in cyclic order. -/
def cycle (A B C D : Mat I) := tr (mul (mul (mul A B) C) D)

/-- Two functions on opposite pairs of walls, integrated with the
unnormalized measure K(i,j) F(j,k) K(k,l) F(l,i). -/
def pair (K F u v : Mat I) :=
  cycle (fun i j => K i j * u i j) F (fun i j => K i j * v i j) F

def plain (I : Type*) : Mat I := fun _ _ => 1

def kernel (U : Mat I) (d : I → ℝ) : Mat I :=
  fun i j => ∑ k, U i k * d k * U j k

open Classical in
def orth (U : Mat I) : Prop :=
  ∀ k l, (∑ i, U i k * U i l) = if k = l then (1:ℝ) else 0

theorem kernel_mul (U : Mat I) (o : orth U) (a b : I → ℝ) :
    mul (kernel U a) (kernel U b) = kernel U (fun i => a i * b i) := by
  classical
  funext i j
  unfold mul kernel
  simp only [Finset.sum_mul, Finset.mul_sum]
  -- Put the sum over the middle wall inside the two spectral sums.
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, (U i l * a l * b k * U j k) * (∑ t, U t l * U t k) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      rw [Finset.sum_eq_single k]
      · rw [o k k, if_pos rfl]
        ring
      · intro l _ hl
        rw [o l k, if_neg hl, mul_zero]
      · intro hn
        exact (hn (Finset.mem_univ k)).elim

theorem kernel_trace (U : Mat I) (o : orth U) (d : I → ℝ) :
    tr (kernel U d) = ∑ i, d i := by
  classical
  unfold tr kernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hw : (∑ i, U i k * U i k) = 1 := by simpa using o k k
  calc
    _ = d k * (∑ i, U i k * U i k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [hw,mul_one]

theorem diagonal_cycle (U : Mat I) (o : orth U) (a b c d : I → ℝ) :
    cycle (kernel U a) (kernel U b) (kernel U c) (kernel U d) =
      ∑ i, a i * b i * c i * d i := by
  unfold cycle
  rw [kernel_mul U o,kernel_mul U o,kernel_mul U o,kernel_trace U o]

def weight (k f : I → ℝ) (i : I) : ℝ := k i * f i * k i * f i

/-- A ratio of the derivative kernel to the positive short kernel. -/
def score (U : Mat I) (k E : I → ℝ) : Mat I :=
  fun i j => kernel U (fun t => -E t * k t) i j / kernel U k i j

theorem score_product (U : Mat I) (k E : I → ℝ) (hp : ∀ i j, 0 < kernel U k i j) :
    (fun i j => kernel U k i j * score U k E i j) = kernel U (fun i => -E i * k i) := by
  funext i j
  exact mul_div_cancel₀ _ (hp i j).ne'

def centered (w e : I → ℝ) : ℝ :=
  (∑ i, w i) * (∑ i, w i * e i ^ 2) - (∑ i, w i * e i)^2

def covariance (K F u v : Mat I) :=
  pair K F (plain I) (plain I) * pair K F u v -
    pair K F u (plain I) * pair K F (plain I) v

theorem thermal_identity (U : Mat I) (k f E : I → ℝ) (o : orth U)
    (hp : ∀ i j, 0 < kernel U k i j) :
    covariance (kernel U k) (kernel U f) (score U k E) (score U k E) =
      centered (weight k f) E := by
  have h1 : (fun i j => kernel U k i j * plain I i j) = kernel U k := by
    simp only [plain, mul_one]
  unfold covariance pair
  rw [score_product U k E hp, h1]
  simp only [diagonal_cycle U o]
  have left : (∑ i, -E i * k i * f i * k i * f i) =
      -(∑ i, weight k f i * E i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    ring
  have right : (∑ i, k i * f i * (-E i * k i) * f i) =
      -(∑ i, weight k f i * E i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    ring
  have both : (∑ i, -E i * k i * f i * (-E i * k i) * f i) =
      ∑ i, weight k f i * E i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    ring
  rw [left,right,both]
  unfold centered weight
  ring

/-- The scalar thermal variance is the mean squared dispersion, multiplied
by the square of the total weight. -/
theorem centered_eq (w E : I → ℝ) (c : ℝ)
    (hc : ∑ i, w i * E i = c * ∑ i, w i) :
    centered w E = (∑ i, w i) * ∑ i, w i * (E i - c)^2 := by
  have h : (∑ i, w i * (E i - c)^2) =
      (∑ i, w i * E i^2) - 2*c * (∑ i, w i * E i) + c^2 * (∑ i, w i) := by
    rw [Finset.mul_sum,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [centered,h,hc]
  ring

/-- Normalizer-free maximal correlation hypothesis using endpoint
second moments instead of centered norms. -/
def Mix (K F : Mat I) (δ : ℝ) : Prop :=
  ∀ u v : Mat I, covariance K F u v ^ 2 ≤ δ ^ 2 * pair K F (plain I) (plain I) ^ 2 *
    pair K F (fun i j => u i j ^ 2) (plain I) *
    pair K F (plain I) (fun i j => v i j ^ 2)

/-- With two score second moments bounded by B and normalized mixing δ,
the square of the normalized thermal variance is at most δ² B². -/
theorem dispersion (U : Mat I) (k f E : I → ℝ) (o : orth U)
    (hp : ∀ i j, 0 < kernel U k i j)
    {δ B : ℝ} (mix : Mix (kernel U k) (kernel U f) δ)
    (h1 : pair (kernel U k) (kernel U f) (fun i j => score U k E i j ^ 2) (plain I)
      ∈ Set.Icc 0 (B * ∑ i, weight k f i))
    (h2 : pair (kernel U k) (kernel U f) (plain I) (fun i j => score U k E i j ^ 2)
      ∈ Set.Icc 0 (B * ∑ i, weight k f i)) :
    (centered (weight k f) E)^2 ≤ δ^2 * B^2 * (∑ i, weight k f i)^4 := by
  have h := mix (score U k E) (score U k E)
  have hZ : pair (kernel U k) (kernel U f) (plain I) (plain I) =
      ∑ i, weight k f i := by
    unfold pair
    simp only [plain, mul_one, diagonal_cycle U o, weight]
  rw [thermal_identity U k f E o hp,hZ,mul_assoc (δ^2*_)] at h
  have hw := mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
  exact (h.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq (by ring)

end YangMills.Score
end
