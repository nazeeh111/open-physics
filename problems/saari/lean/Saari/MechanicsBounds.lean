import Saari.Mechanics
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bounds from constant barycentric inertia

The reference time belongs to the given interval. No lower bound on any mass
other than strict positivity is imposed. Each distinct pair has its own lower
distance bound. All these inequalities pass to the closure of the centered
position and velocity states.
-/

noncomputable section
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : ℝ} {m : ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → E} {t u I : ℝ} {i j : ι}

omit [InnerProductSpace ℝ E] in
theorem norm_le_inertia (hm : ∀ i, 0 < m i) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ Real.sqrt (inertia m x / m i) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (hm i), mul_comm]
  exact Finset.single_le_sum (f := fun k => m k * ‖x k‖ ^ 2)
    (fun k _ => mul_nonneg (hm k).le (sq_nonneg _)) (Finset.mem_univ i)

omit [Fintype ι] [InnerProductSpace ℝ E] in
theorem pairPotential_swap (G : ℝ) (m : ι → ℝ) (x : ι → E) (i j : ι) :
    pairPotential G m x j i = pairPotential G m x i j := by
  unfold pairPotential
  rw [norm_sub_rev (x j), mul_right_comm G (m j) (m i)]

omit [InnerProductSpace ℝ E] in
/-- Both orientations occur in the double sum, so a single unordered pair is
bounded by the full potential with no factor of two. -/
theorem pairPotential_le (hG : 0 < G) (hm : ∀ i, 0 < m i) (x : ι → E) (hij : i ≠ j) :
    pairPotential G m x i j ≤ potential G m x := by
  classical
  let row := fun a => ∑ b, pairPotential G m x a b
  have nn (a b : ι) : 0 ≤ pairPotential G m x a b :=
    div_nonneg (mul_pos (mul_pos hG (hm a)) (hm b)).le (norm_nonneg _)
  have single (a b : ι) : pairPotential G m x a b ≤ row a :=
    Finset.single_le_sum (f := pairPotential G m x a) (fun k _ => nn a k) (Finset.mem_univ b)
  have both : row i + row j ≤ ∑ k, row k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ => Finset.sum_nonneg fun b _ => nn a b
  have h := single j i
  rw [pairPotential_swap G m x i j] at h
  change _ ≤ (∑ k, row k) / 2
  linarith only [single i j, h, both]

omit [InnerProductSpace ℝ E] in
theorem potential_pos_of_pair (hG : 0 < G) (hm : ∀ i, 0 < m i) {x : ι → E}
    (hf : Function.Injective x) (hij : i ≠ j) : 0 < potential G m x := by
  have hn : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne hij))
  exact (div_pos (mul_pos (mul_pos hG (hm i)) (hm j)) hn).trans_le
    (pairPotential_le hG hm x hij)

omit [InnerProductSpace ℝ E] in
theorem distance_bound (hG : 0 < G) (hm : ∀ i, 0 < m i) {x : ι → E}
    (hf : Function.Injective x) (hij : i ≠ j) :
    0 < G * m i * m j / potential G m x ∧
    G * m i * m j / potential G m x ≤ ‖x i - x j‖ := by
  have hp := potential_pos_of_pair hG hm hf hij
  have hn : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne hij))
  refine ⟨div_pos (mul_pos (mul_pos hG (hm i)) (hm j)) hp, ?_⟩
  rw [div_le_iff₀ hp, mul_comm ‖x i - x j‖]
  exact (div_le_iff₀ hn).mp (pairPotential_le hG hm x hij)

/-- Centered positions and velocities at one time, in a single inertial frame. -/
def phase (m : ι → ℝ) (q v : ℝ → ι → E) (t : ℝ) : (ι → E) × (ι → E) :=
  (centered m (q t), centered m (v t))

namespace SolutionOn

variable (sol : SolutionOn G m S q v) (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I)
include sol hC

theorem pair_separation (hu : u ∈ S) (ht : t ∈ S) (hij : i ≠ j) :
    0 < G * m i * m j / potential G m (q u) ∧
    G * m i * m j / potential G m (q u) ≤ ‖q t i - q t j‖ := by
  rw [sol.potential_eq_of_centered_inertia hC hu ht]
  exact distance_bound sol.gravity sol.mass (sol.free t ht) hij

theorem position_bound (ht : t ∈ S) (i : ι) :
    ‖centered m (q t) i‖ ≤ Real.sqrt (I / m i) := by
  rw [← hC t ht]
  exact norm_le_inertia sol.mass _ _

theorem velocity_bound (hu : u ∈ S) (ht : t ∈ S) (i : ι) :
    ‖centered m (v t) i‖ ≤ Real.sqrt (potential G m (q u) / m i) := by
  have hv : inertia m (centered m (v t)) = potential G m (q u) := by
    rw [sol.potential_eq_of_centered_inertia hC hu ht, ← sol.centered_virial hC ht, kinetic]
    ring
  rw [← hv]
  exact norm_le_inertia sol.mass _ _

theorem closure_separation (hu : u ∈ S) {p : (ι → E) × (ι → E)}
    (hp : p ∈ closure (phase m q v '' S)) (hij : i ≠ j) :
    0 < G * m i * m j / potential G m (q u) ∧
    G * m i * m j / potential G m (q u) ≤ ‖p.1 i - p.1 j‖ := by
  let A := {z : (ι → E) × (ι → E) |
    G * m i * m j / potential G m (q u) ≤ ‖z.1 i - z.1 j‖}
  have hc : IsClosed A := isClosed_le continuous_const
    (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply j).comp continuous_fst)).norm
  have hs : phase m q v '' S ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    change _ ≤ ‖centered m (q t) i - centered m (q t) j‖
    rw [centered_sub]
    exact (sol.pair_separation hC hu ht hij).2
  exact ⟨(sol.pair_separation hC hu hu hij).1, closure_minimal hs hc hp⟩

theorem closure_free {p : (ι → E) × (ι → E)}
    (hp : p ∈ closure (phase m q v '' S)) : Function.Injective p.1 := by
  obtain ⟨u, hu⟩ := sol.nondegenerate
  intro i j h
  by_contra hij
  obtain ⟨ha, hb⟩ := sol.closure_separation hC (interior_subset hu) hp hij
  exact (sub_ne_zero.mp (norm_pos_iff.mp (ha.trans_le hb))) h

/-- One positive distance bound suffices for every pair, even on the orbit
closure. Its value is allowed to depend on the masses and the particular orbit. -/
theorem uniform_separation [Nontrivial ι] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closure (phase m q v '' S),
      ∀ i j, i ≠ j → δ ≤ ‖p.1 i - p.1 j‖ := by
  obtain ⟨u, h⟩ := sol.nondegenerate
  have hu : u ∈ S := interior_subset h
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  obtain ⟨l, hl⟩ := exists_ne k
  have hU := potential_pos_of_pair sol.gravity sol.mass (sol.free u hu) hl
  refine ⟨G * m k * m k / potential G m (q u),
    div_pos (mul_pos (mul_pos sol.gravity (sol.mass k)) (sol.mass k)) hU, ?_⟩
  intro p hp i j hij
  refine le_trans ?_ (sol.closure_separation hC hu hp hij).2
  apply div_le_div_of_nonneg_right _ hU.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ i)) sol.gravity.le)
    (hk j (Finset.mem_univ j)) (sol.mass k).le (mul_pos sol.gravity (sol.mass i)).le

theorem centered_energy_negative [Nontrivial ι] (ht : t ∈ S) :
    kinetic m (centered m (v t)) - potential G m (q t) < 0 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hu := potential_pos_of_pair sol.gravity sol.mass (sol.free t ht) hij
  linarith only [sol.centered_virial hC ht, hu]

theorem compact_closure [FiniteDimensional ℝ E] :
    IsCompact (closure (phase m q v '' S)) := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨u, h⟩ := sol.nondegenerate
  have hu : u ∈ S := interior_subset h
  let B := fun (a : ℝ) => Set.univ.pi fun i => Metric.closedBall (0 : E) (Real.sqrt (a / m i))
  have hc (a : ℝ) : IsCompact (B a) := isCompact_univ_pi fun i => isCompact_closedBall _ _
  have hbox := (hc I).prod (hc (potential G m (q u)))
  refine hbox.of_isClosed_subset isClosed_closure (closure_minimal ?_ hbox.isClosed)
  rintro _ ⟨t, ht, rfl⟩
  constructor
  · apply Set.mem_univ_pi.mpr
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact sol.position_bound hC ht i
  · apply Set.mem_univ_pi.mpr
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact sol.velocity_bound hC hu ht i

end SolutionOn
end Saari.Mechanics
