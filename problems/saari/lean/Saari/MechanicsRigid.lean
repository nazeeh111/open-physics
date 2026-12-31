import Saari.MechanicsDistances
import Saari.MechanicsGenerator
import Saari.MechanicsGram

/-!
# Fixed distances imply constant angular velocity

For collision-free Newtonian trajectories in a finite-dimensional real inner
product space, constancy of every mutual distance is equivalent to rotation
in a barycentric frame by one constant skew-symmetric generator. This
includes motions whose configurations do not span the ambient space.

The line and plane criteria apply this equivalence under additional hypotheses
on the squared-distance arrays, including two classes of varying distances. The general constant-inertia question remains.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def FixedDistances (S : Set ℝ) (q : ℝ → ι → E) : Prop :=
  ∀ t ∈ S, ∀ u ∈ S, ∀ i j, ‖q t i - q t j‖ = ‖q u i - q u j‖

theorem difference_inner {x y : ι → E}
    (hd : ∀ i j, ‖x i - x j‖ = ‖y i - y j‖) (i j k l : ι) :
    ⟪x i - x j, x k - x l⟫ = ⟪y i - y j, y k - y l⟫ := by
  have h (z : ι → E) : 2 * ⟪z i - z j, z k - z l⟫ =
      ‖z i - z l‖ ^ 2 + ‖z j - z k‖ ^ 2 - ‖z i - z k‖ ^ 2 - ‖z j - z l‖ ^ 2 := by
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]
    ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [h x, h y, hd, hd, hd, hd]

variable [Fintype ι] {m : ι → ℝ} {c : ι → ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → E} {G I : ℝ}

theorem fixed_gram_of_distances [Nonempty ι] (hm : ∀ i, 0 < m i)
    (hd : FixedDistances S q) : FixedGram S (fun r => centered m (q r)) := by
  have hM : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hw (x : ι → E) (i : ι) :
      centered m x i = (∑ k, m k)⁻¹ • ∑ k, m k • (x i - x k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, inv_mul_cancel₀ hM.ne', one_smul]
    rfl
  intro t ht u hu i j
  simp only [hw, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    difference_inner (hd t ht u hu)]

/-- A fixed angular velocity. In three dimensions a skew-symmetric map
acts by cross product with a single vector. -/
def Rotating (m : ι → ℝ) (S : Set ℝ) (q v : ℝ → ι → E) : Prop :=
  ∃ A : E →L[ℝ] E, (∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) ∧
    ∀ t ∈ S, ∀ i, A (centered m (q t) i) = centered m (v t) i

theorem SpringOn.generator [FiniteDimensional ℝ E] (sol : SpringOn m c S q v)
    (hg : FixedGram S q) :
    ∃ A : E →L[ℝ] E, (∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫) ∧
      ∀ t ∈ S, ∀ i, A (q t i) = v t i := by
  obtain ⟨u, h⟩ := sol.interior_nonempty
  have hu : u ∈ S := interior_subset h
  let R : ι ⊕ ι → E := Sum.elim (q u) (v u)
  let W : ι ⊕ ι → E := Sum.elim (v u) (spring m c (q u))
  let K := Submodule.span ℝ (Set.range R)
  have hq (i : ι) : q u i ∈ K := Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hw (k : ι ⊕ ι) : W k ∈ K := by
    rcases k with i | i
    · exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
    · change spring m c (q u) i ∈ K
      exact K.sum_mem fun j _ => K.smul_mem _ (K.sub_mem (hq j) (hq i))
  have hp := sol.phase_gram_derivatives hg hu
  have hsk (k l : ι ⊕ ι) : ⟪W k, R l⟫ + ⟪R k, W l⟫ = 0 := by
    rcases k with i | i <;> rcases l with j | j
    · rw [add_comm]
      exact (hp i j).1
    · rw [add_comm]
      exact (hp i j).2.1
    · change ⟪spring m c (q u) i, q u j⟫ + ⟪v u i, v u j⟫ = 0
      rw [real_inner_comm (q u j), real_inner_comm (v u j)]
      exact (hp j i).2.1
    · rw [add_comm]
      exact (hp i j).2.2
  obtain ⟨A, hA, hW⟩ := exists_skew_extension R W hw hsk
  exact ⟨A, hA, fun _ ht i =>
    sol.propagate A hu (fun k => hW (Sum.inl k)) (fun k => hW (Sum.inr k)) ht i⟩

namespace SolutionOn
variable (sol : SolutionOn G m S q v)
include sol

theorem fixed_distances_of_rotating (h : Rotating m S q v) : FixedDistances S q := by
  obtain ⟨A, hA, he⟩ := h
  intro t ht u hu i j
  have hd (r : ℝ) (hr : r ∈ S) :
      HasDerivWithinAt (fun z => ‖q z i - q z j‖ ^ 2) 0 S r := by
    refine ((sol.dq r hr i).sub (sol.dq r hr j)).norm_sq.congr_deriv ?_
    have hv : v r i - v r j = A (q r i - q r j) := by
      rw [← centered_sub m (v r) i j, ← centered_sub m (q r) i j, map_sub, he r hr, he r hr]
    rw [hv]
    have hz := hA (q r i - q r j) (q r i - q r j)
    rw [real_inner_comm (q r i - q r j)] at hz
    linarith only [hz]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (constant_of_zero_derivative sol.interval hd ht hu)

variable [Nonempty ι] [FiniteDimensional ℝ E]

theorem rotating_of_fixed_distances (hd : FixedDistances S q) : Rotating m S q v := by
  obtain ⟨u, h⟩ := sol.nondegenerate
  have hu : u ∈ S := interior_subset h
  let x := fun t => centered m (q t)
  let w := fun t => centered m (v t)
  let k (i j : ι) := G / ‖x u i - x u j‖ ^ 3
  have hs : SpringOn m k S x w := by
    refine ⟨sol.mass, ?_, ?_, sol.interval, sol.nondegenerate, sol.toCentered.dq, ?_⟩
    · intro i j
      unfold k
      rw [norm_sub_rev]
    · intro i j
      exact div_nonneg sol.gravity.le (pow_nonneg (norm_nonneg _) _)
    · intro r hr i
      refine (sol.toCentered.dv r hr i).congr_deriv ?_
      change acceleration G m (x r) i = spring m k (x r) i
      unfold acceleration spring
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd' : ‖x r i - x r j‖ = ‖x u i - x u j‖ := by
        simp only [x, centered_sub, hd r hr u hu]
      unfold k
      rw [hd', ← neg_sub (x r i) (x r j), smul_neg, ← neg_smul]
      congr 1
      ring
  exact hs.generator (fixed_gram_of_distances sol.mass hd)

theorem rotating_iff_fixed_distances : Rotating m S q v ↔ FixedDistances S q :=
  ⟨sol.fixed_distances_of_rotating, sol.rotating_of_fixed_distances⟩

variable (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I)
include hC

theorem rotating_of_line (a b : ι → ι → ℝ)
    (hline : ∀ r ∈ S, ∃ α : ℝ, ∀ i j, ‖q r i - q r j‖ ^ 2 = a i j + α * b i j) :
    Rotating m S q v :=
  sol.rotating_of_fixed_distances fun _ ht _ hu =>
    sol.fixed_distances_of_line hC a b hline ht hu

theorem rotating_of_plane (a b c : ι → ι → ℝ) (hb : weightedSum m b ≠ 0)
    (hplane : ∀ r ∈ S, ∃ α β : ℝ, ∀ i j,
      ‖q r i - q r j‖ ^ 2 = a i j + α * b i j + β * c i j) :
    Rotating m S q v :=
  sol.rotating_of_fixed_distances fun _ ht _ hu =>
    sol.fixed_distances_of_plane hC a b c hb hplane ht hu

/-- Two prescribed classes of pairs may each share one varying distance.
All other pairs may have their own fixed distances. Under constant inertia
this still forces rotation. The first class must be nonempty. -/
theorem rotating_of_two_classes (P Q : ι → ι → Prop) (hp : ∃ i j, P i j) (a : ι → ι → ℝ)
    (hclasses : ∀ t ∈ S, ∃ x y : ℝ, ∀ i j,
      (P i j → ‖q t i - q t j‖ ^ 2 = x) ∧
      (Q i j → ‖q t i - q t j‖ ^ 2 = y) ∧
      (¬P i j → ¬Q i j → ‖q t i - q t j‖ ^ 2 = a i j)) :
    Rotating m S q v := by
  classical
  let b (i j : ι) : ℝ := if P i j then 1 else 0
  have hb : 0 < weightedSum m b := by
    obtain ⟨i, j, hij⟩ := hp
    have hn (k l : ι) : 0 ≤ m k * m l * b k l := by
      apply mul_nonneg (mul_pos (sol.mass k) (sol.mass l)).le
      unfold b
      split <;> norm_num
    have hi : 0 < m i * m j * b i j := by
      simpa only [b, if_pos hij, mul_one] using mul_pos (sol.mass i) (sol.mass j)
    have h1 : m i * m j * b i j ≤ ∑ l, m i * m l * b i l :=
      Finset.single_le_sum (f := fun l => m i * m l * b i l)
        (fun l _ => hn i l) (Finset.mem_univ j)
    exact (hi.trans_le h1).trans_le (Finset.single_le_sum
      (f := fun k => ∑ l, m k * m l * b k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hn k l) (Finset.mem_univ i))
  refine sol.rotating_of_plane hC (fun i j => if P i j ∨ Q i j then 0 else a i j) b
    (fun i j => if ¬P i j ∧ Q i j then 1 else 0) hb.ne' ?_
  intro r hr
  obtain ⟨x, y, h⟩ := hclasses r hr
  refine ⟨x, y, fun i j => ?_⟩
  by_cases hP : P i j
  · simp [b, hP, (h i j).1 hP]
  by_cases hQ : Q i j
  · simp [b, hP, hQ, (h i j).2.1 hQ]
  · simp [b, hP, hQ, (h i j).2.2 hP hQ]

end SolutionOn

/-- The two-body conclusion follows because a single squared distance
parametrizes the whole distance array. -/
theorem SolutionOn.rotating_two [FiniteDimensional ℝ E] {m : Fin 2 → ℝ}
    {q v : ℝ → Fin 2 → E} (sol : SolutionOn G m S q v)
    (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I) : Rotating m S q v := by
  apply sol.rotating_of_line hC (fun _ _ => 0) (fun i j => if i = j then 0 else 1)
  intro r _
  refine ⟨‖q r 0 - q r 1‖ ^ 2, fun i j => ?_⟩
  have labels : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases labels i with rfl | rfl <;> rcases labels j with rfl | rfl <;> simp
  rw [norm_sub_rev]


/-- The constant generator in three dimensions is cross product by one vector.
The equations below are its three Cartesian components. -/
theorem Rotating.angular_velocity {q v : ℝ → ι → EuclideanSpace ℝ (Fin 3)}
    (h : Rotating m S q v) :
    ∃ ω : Fin 3 → ℝ, ∀ t ∈ S, ∀ k,
      let x := centered m (q t) k
      let w := centered m (v t) k
      w 0 = ω 1 * x 2 - ω 2 * x 1 ∧
      w 1 = ω 2 * x 0 - ω 0 * x 2 ∧
      w 2 = ω 0 * x 1 - ω 1 * x 0 := by
  obtain ⟨A, hA, he⟩ := h
  let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have axis (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ⟪e i, x⟫ = x i := by
    simp [e, EuclideanSpace.inner_single_left]
  have dot (x y : EuclideanSpace ℝ (Fin 3)) :
      ⟪x, y⟫ = y 0 * x 0 + (y 1 * x 1 + y 2 * x 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    rfl
  have key (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : A x i = -⟪A (e i), x⟫ := by
    rw [hA, neg_neg, axis]
  have hsk (i j : Fin 3) : A (e i) j = -A (e j) i := by
    rw [key _ j, real_inner_comm (e i), axis]
  have hd (i : Fin 3) : A (e i) i = 0 := by linarith only [hsk i i]
  refine ⟨![A (e 1) 2, A (e 2) 0, A (e 0) 1], ?_⟩
  intro t ht k
  dsimp only
  rw [← he t ht k]
  let x := centered m (q t) k
  change A x 0 = A (e 2) 0 * x 2 - A (e 0) 1 * x 1 ∧
    A x 1 = A (e 0) 1 * x 0 - A (e 1) 2 * x 2 ∧
    A x 2 = A (e 1) 2 * x 1 - A (e 2) 0 * x 0
  refine ⟨?_, ?_, ?_⟩
  · rw [key x, dot, hd, hsk 0 2]
    ring
  · rw [key x, dot, hd, hsk 1 0]
    ring
  · rw [key x, dot, hd, hsk 2 1]
    ring

end Saari.Mechanics
