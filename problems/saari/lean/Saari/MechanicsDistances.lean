import Saari.MechanicsMoments
import Mathlib.Analysis.Convex.Topology

/-!
# A restriction on the variation of pair distances

If the squared pair distances trace a subset of an affine line, they are
constant. The parameter along the line need not be continuous. Continuity of
the actual distances gives a midpoint, and the positive potential is strictly
convex as a function of the squared distances.

The last theorem gives a version for an affine plane when the mass-weighted
sum is nonconstant on that plane. These are conditional criteria. They do
not show that all motions with constant inertia satisfy the extra hypotheses.
-/

noncomputable section
namespace Saari.Mechanics

private theorem reciprocal_midpoint {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : 2 * z ^ 2 = x ^ 2 + y ^ 2) :
    0 ≤ 1 / x + 1 / y - 2 / z ∧ (1 / x + 1 / y - 2 / z = 0 → x = y) := by
  have hs : x + y ≤ 2 * z := by
    by_contra! h
    have ht := mul_pos (sub_pos.mpr h) (show 0 < x + y + 2 * z by linarith)
    nlinarith only [ht, he, sq_nonneg (x - y)]
  have hd : (x - y) ^ 2 ≤ 2 * (y * z + x * z - 2 * x * y) := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (add_pos hx hy).le]
  have hp : (1 / x + 1 / y - 2 / z) * (x * y * z) = y * z + x * z - 2 * x * y := by
    field_simp
    ring
  constructor
  · apply nonneg_of_mul_nonneg_left _ (mul_pos (mul_pos hx hy) hz)
    rw [hp]
    nlinarith only [hd, sq_nonneg (x - y)]
  · intro h
    rw [h, zero_mul] at hp
    nlinarith only [hd, hp]

variable {ι E : Type*} [NormedAddCommGroup E]
  {G : ℝ} {m : ι → ℝ} {x y z : ι → E}

private theorem pair_midpoint (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (i j : ι) (he : 2 * ‖z i - z j‖ ^ 2 = ‖x i - x j‖ ^ 2 + ‖y i - y j‖ ^ 2) :
    0 ≤ pairPotential G m x i j + pairPotential G m y i j - 2 * pairPotential G m z i j ∧
    (pairPotential G m x i j + pairPotential G m y i j - 2 * pairPotential G m z i j = 0 →
      ‖x i - x j‖ = ‖y i - y j‖) := by
  by_cases hij : i = j
  · subst j
    simp [pairPotential]
  have hc := mul_pos (mul_pos hG (hm i)) (hm j)
  have h := reciprocal_midpoint
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.ne hij)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hij))) he
  have e : pairPotential G m x i j + pairPotential G m y i j - 2 * pairPotential G m z i j =
      (G * m i * m j) * (1 / ‖x i - x j‖ + 1 / ‖y i - y j‖ - 2 / ‖z i - z j‖) := by
    unfold pairPotential
    ring
  rw [e]
  exact ⟨mul_nonneg hc.le h.1, fun h0 => h.2 ((mul_eq_zero.mp h0).resolve_left hc.ne')⟩

variable [Fintype ι]

/-- Three collision-free configurations cannot have equal potentials and
distinct squared-distance arrays with one array midway between the other two. -/
theorem fixed_distances_of_midpoint (hG : 0 < G) (hm : ∀ i, 0 < m i)
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (hU : potential G m x + potential G m y = 2 * potential G m z)
    (he : ∀ i j, 2 * ‖z i - z j‖ ^ 2 = ‖x i - x j‖ ^ 2 + ‖y i - y j‖ ^ 2)
    (i j : ι) : ‖x i - x j‖ = ‖y i - y j‖ := by
  let gap (k l : ι) :=
    pairPotential G m x k l + pairPotential G m y k l - 2 * pairPotential G m z k l
  have hn (k l : ι) : 0 ≤ gap k l := (pair_midpoint hG hm hx hy hz k l (he k l)).1
  have hs : (∑ k, ∑ l, gap k l) = 0 := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold potential at hU
    linarith only [hU]
  have h1 : gap i j ≤ ∑ l, gap i l :=
    Finset.single_le_sum (f := gap i) (fun l _ => hn i l) (Finset.mem_univ j)
  have h2 : (∑ l, gap i l) ≤ ∑ k, ∑ l, gap k l :=
    Finset.single_le_sum (f := fun k => ∑ l, gap k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hn k l) (Finset.mem_univ i)
  rw [hs] at h2
  exact (pair_midpoint hG hm hx hy hz i j (he i j)).2 (le_antisymm (h1.trans h2) (hn i j))

variable {S : Set ℝ} {t u I : ℝ}

private theorem midpoint_time (hs : Convex ℝ S) {f : ℝ → ℝ} (hf : ContinuousOn f S)
    (ht : t ∈ S) (hu : u ∈ S) : ∃ r ∈ S, 2 * f r = f t + f u := by
  have hm : (f t + f u) / 2 ∈ f '' S := by
    rcases le_total (f t) (f u) with h | h
    · exact hs.isPreconnected.intermediate_value ht hu hf ⟨by linarith, by linarith⟩
    · exact hs.isPreconnected.intermediate_value hu ht hf ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, he⟩ := hm
  exact ⟨r, hr, by linarith only [he]⟩

/-- The linear functional on squared-distance arrays that gives twice
the pair inertia. -/
def weightedSum (m : ι → ℝ) (a : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, m i * m j * a i j

namespace SolutionOn
variable [InnerProductSpace ℝ E] {q v : ℝ → ι → E}
    (sol : SolutionOn G m S q v) (hC : ∀ r ∈ S, inertia m (centered m (q r)) = I)
include sol hC

/-- An affine line cannot carry a nonconstant squared-distance trajectory. -/
theorem fixed_distances_of_line (a b : ι → ι → ℝ)
    (hline : ∀ r ∈ S, ∃ α : ℝ, ∀ i j, ‖q r i - q r j‖ ^ 2 = a i j + α * b i j)
    (ht : t ∈ S) (hu : u ∈ S) (i j : ι) : ‖q t i - q t j‖ = ‖q u i - q u j‖ := by
  obtain ⟨α, hα⟩ := hline t ht
  obtain ⟨β, hβ⟩ := hline u hu
  by_cases hb : b i j = 0
  · have hsq : ‖q t i - q t j‖ ^ 2 = ‖q u i - q u j‖ ^ 2 := by
      rw [hα, hβ, hb, mul_zero, mul_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hf : ContinuousOn (fun r => ‖q r i - q r j‖ ^ 2) S := fun r hr =>
    (((sol.dq r hr i).continuousWithinAt.sub (sol.dq r hr j).continuousWithinAt).norm).pow 2
  obtain ⟨r, hr, hmid⟩ := midpoint_time sol.interval hf ht hu
  obtain ⟨γ, hγ⟩ := hline r hr
  have hmean : γ = (α + β) / 2 := by
    rw [hγ, hα, hβ] at hmid
    have he : (2 * γ - α - β) * b i j = 0 := by linarith only [hmid]
    have hh := (mul_eq_zero.mp he).resolve_right hb
    linarith only [hh]
  refine fixed_distances_of_midpoint sol.gravity sol.mass (sol.free t ht) (sol.free u hu)
    (sol.free r hr) ?_ ?_ i j
  · rw [sol.potential_eq_of_centered_inertia hC ht hr,
        sol.potential_eq_of_centered_inertia hC hu hr]
    ring
  · intro k l
    rw [hγ, hα, hβ, hmean]
    ring

/-- If the squared distances depend affinely on two parameters, and changing
the first changes their mass-weighted sum, constant inertia eliminates that
parameter. The remaining line criterion forces all distances to be fixed. -/
theorem fixed_distances_of_plane [Nonempty ι] (a b c : ι → ι → ℝ)
    (hb : weightedSum m b ≠ 0)
    (hplane : ∀ r ∈ S, ∃ α β : ℝ, ∀ i j,
      ‖q r i - q r j‖ ^ 2 = a i j + α * b i j + β * c i j)
    (ht : t ∈ S) (hu : u ∈ S) (i j : ι) : ‖q t i - q t j‖ = ‖q u i - q u j‖ := by
  let T := 2 * ((∑ i, m i) * I)
  refine sol.fixed_distances_of_line hC
    (fun i j => a i j + (T - weightedSum m a) / weightedSum m b * b i j)
    (fun i j => c i j - weightedSum m c / weightedSum m b * b i j) ?_ ht hu i j
  intro r hr
  obtain ⟨α, β, h⟩ := hplane r hr
  have hw : weightedSum m a + α * weightedSum m b + β * weightedSum m c = T := by
    calc
      _ = ∑ i, ∑ j, m i * m j * ‖q r i - q r j‖ ^ 2 := by
        simp only [weightedSum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [h]
        ring
      _ = T := by
        have hi := sol.pairInertia_constant hC hr
        unfold pairInertia at hi
        unfold T
        linarith only [hi]
  have he : α = (T - weightedSum m a - β * weightedSum m c) / weightedSum m b :=
    (eq_div_iff hb).mpr (by linarith only [hw])
  refine ⟨β, fun k l => ?_⟩
  rw [h, he]
  ring

end SolutionOn
end Saari.Mechanics
