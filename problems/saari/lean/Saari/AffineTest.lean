import Saari.Secants

/-!
# Fixed affine relations, with a linear test at one time

In addition to the Newtonian hypotheses, the positions are affine images
of a fixed template with injective linear parts. No differentiability of
the affine maps is assumed. The rank test uses only the template, masses,
relations and one set of actual distances.
-/

noncomputable section
namespace Saari.Mechanics

open Saari.Secants

variable {ι E γ : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace AffineTest

abbrev Edges (ι : Type*) := ι × ι

def lengths (b : ι → E) : Edges ι → ℝ := fun e => ‖b e.1 - b e.2‖

def traceMap (m : ι → ℝ) : (Edges ι → ℝ) →ₗ[ℝ] ℝ where
  toFun d := ∑ i, ∑ j, m i * m j * d (i,j)
  map_add' := by
    intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- In space the span has dimension at most six. Imposing the trace
condition removes the scale direction. -/
def allowed (m : ι → ℝ) (b : ι → E) : Submodule ℝ (Edges ι → ℝ) :=
  Submodule.span ℝ (Set.range fun A : E →ₗ[ℝ] E => squares (lengths (A ∘ b))) ⊓
    LinearMap.ker (traceMap m)

/-- Each row of R specifies one preserved affine relation. -/
def measure (G : ℝ) (m : ι → ℝ) (b : ι → E) (R : γ → ι → ℝ) :
    (Edges ι → ℝ) →ₗ[ℝ] (γ → E) where
  toFun d k := ∑ i, R k i • ∑ j, (-(G * m j) * d (i,j)) • (b i - b j)
  map_add' := by
    intro x y
    funext k
    simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' := by
    intro c x
    funext k
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul, smul_smul]
    congr 1
    ring

variable {m : ι → ℝ} {G I : ℝ} {b : ι → E} {S : Set ℝ} {q v : ℝ → ι → E}

theorem rel_acceleration (sol : SolutionOn G m S q v) (r : ι → ℝ)
    (h : ∀ t ∈ S, (∑ i, r i • q t i) = 0) {t : ℝ} (ht : t ∈ S) :
    (∑ i, r i • acceleration G m (q t) i) = 0 := by
  have hv (u : ℝ) (hu : u ∈ S) : (∑ i, r i • v u i) = 0 := by
    have hd : HasDerivWithinAt (fun s => ∑ i, r i • q s i) (∑ i, r i • v u i) S u :=
      HasDerivWithinAt.sum fun i _ => (sol.dq u hu i).const_smul (r i)
    have hc := (hasDerivWithinAt_const u S (0 : E)).congr_of_mem h hu
    exact (hd.derivWithin (uniqueDiffOn_convex sol.interval sol.nondegenerate u hu)).symm.trans
      (hc.derivWithin (uniqueDiffOn_convex sol.interval sol.nondegenerate u hu))
  have hd : HasDerivWithinAt (fun s => ∑ i, r i • v s i)
      (∑ i, r i • acceleration G m (q t) i) S t :=
    HasDerivWithinAt.sum fun i _ => (sol.dv t ht i).const_smul (r i)
  have hc := (hasDerivWithinAt_const t S (0 : E)).congr_of_mem hv ht
  exact (hd.derivWithin (uniqueDiffOn_convex sol.interval sol.nondegenerate t ht)).symm.trans
    (hc.derivWithin (uniqueDiffOn_convex sol.interval sol.nondegenerate t ht))

theorem measure_zero (sol : SolutionOn G m S q v) (R : γ → ι → ℝ)
    (hR : ∀ k, (∑ i, R k i) = 0 ∧ (∑ i, R k i • b i) = 0)
    (hA : ∀ s ∈ S, ∃ (A : E →ₗ[ℝ] E) (z : E), Function.Injective A ∧
      ∀ i, q s i = A (b i) + z)
    {t : ℝ} (ht : t ∈ S) : measure G m b R (invCube (lengths (q t))) = 0 := by
  funext k
  have hr (s : ℝ) (hs : s ∈ S) : (∑ i, R k i • q s i) = 0 := by
    obtain ⟨A,z,_,he⟩ := hA s hs
    simp only [he, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum,
      ← Finset.sum_smul, (hR k).1, (hR k).2, map_zero, zero_smul, add_zero]
  obtain ⟨A,z,ha,he⟩ := hA t ht
  apply ha
  change A (∑ i, R k i • ∑ j, (-(G * m j) * invCube (lengths (q t)) (i,j)) •
    (b i - b j)) = A 0
  rw [map_zero, ← rel_acceleration sol (R k) hr ht]
  simp only [map_sum, map_smul, map_sub, invCube, lengths, acceleration, he,
    add_sub_add_right_eq_sub, div_eq_mul_inv, one_mul]

theorem squares_mem (m : ι → ℝ) (b x y : ι → E)
    (hx : ∃ (A : E →ₗ[ℝ] E) (z : E), Function.Injective A ∧ ∀ i, x i = A (b i) + z)
    (hy : ∃ (A : E →ₗ[ℝ] E) (z : E), Function.Injective A ∧ ∀ i, y i = A (b i) + z)
    (h : pairInertia m x = pairInertia m y) :
    squares (lengths x) - squares (lengths y) ∈ allowed m b := by
  constructor
  · obtain ⟨A,z,_,he⟩ := hx
    obtain ⟨B,w,_,hf⟩ := hy
    apply Submodule.sub_mem
    · apply Submodule.subset_span
      exact ⟨A, funext fun e => by simp only [squares, lengths, Function.comp_apply,
        he, add_sub_add_right_eq_sub]⟩
    · apply Submodule.subset_span
      exact ⟨B, funext fun e => by simp only [squares, lengths, Function.comp_apply,
        hf, add_sub_add_right_eq_sub]⟩
  · change traceMap m (squares (lengths x) - squares (lengths y)) = 0
    rw [map_sub]
    change (∑ i, ∑ j, m i * m j * ‖x i - x j‖^2) -
      (∑ i, ∑ j, m i * m j * ‖y i - y j‖^2) = 0
    unfold pairInertia at h
    linarith only [h]

end AffineTest

open AffineTest

/-- The injectivity hypothesis is a single finite linear test.
Its input space is the space of trace-free quadratic measurements on b. -/
theorem SolutionOn.rotating_of_affine_test [Nonempty ι] [Fintype γ]
    [FiniteDimensional ℝ E] {m : ι → ℝ} {G I t : ℝ} {S : Set ℝ} {q v : ℝ → ι → E}
    (sol : SolutionOn G m S q v)
    (hC : ∀ u ∈ S, inertia m (centered m (q u)) = I)
    (b : ι → E) (R : γ → ι → ℝ)
    (hR : ∀ k, (∑ i, R k i) = 0 ∧ (∑ i, R k i • b i) = 0)
    (hA : ∀ s ∈ S, ∃ (A : E →ₗ[ℝ] E) (z : E), Function.Injective A ∧
      ∀ i, q s i = A (b i) + z)
    (ht : t ∈ S)
    (hI : Function.Injective (weight (allowed m b) (measure G m b R)
      (diagonal (lengths (q t))))) :
    Rotating m S q v := by
  letI : PreconnectedSpace S := Subtype.preconnectedSpace sol.interval.isPreconnected
  let r (s : S) := lengths (q s.val)
  have hc : Continuous r := by
    have hq (i : ι) : ContinuousOn (fun s => q s i) S :=
      fun s hs => (sol.dq s hs i).continuousWithinAt
    refine continuous_pi fun e => ?_
    exact ((continuousOn_iff_continuous_restrict.mp (hq e.1)).sub
      (continuousOn_iff_continuous_restrict.mp (hq e.2))).norm
  have hp (e : Edges ι) : (∀ s, r s e = 0) ∨ (∀ s, 0 < r s e) := by
    rcases e with ⟨i,j⟩
    by_cases hij : i = j
    · left
      intro s
      simp [r, lengths, hij]
    right
    exact fun s => norm_pos_iff.mpr (sub_ne_zero.mpr ((sol.free s.val s.property).ne hij))
  have hD (s : S) : squares (r s) - squares (r ⟨t,ht⟩) ∈ allowed m b := by
    refine squares_mem m b _ _ (hA s.val s.property) (hA t ht) ?_
    rw [sol.pairInertia_constant hC s.property, sol.pairInertia_constant hC ht]
  have hm (s : S) : measure G m b R (invCube (r ⟨t,ht⟩)) =
      measure G m b R (invCube (r s)) :=
    (measure_zero sol R hR hA ht).trans (measure_zero sol R hR hA s.property).symm
  have hh := Saari.Secants.constant _ _ r ⟨t,ht⟩ hc hp hD hm hI
  apply sol.rotating_of_fixed_distances
  intro s hs u hu i j
  exact congrFun ((hh ⟨s,hs⟩).trans (hh ⟨u,hu⟩).symm) (i,j)

end Saari.Mechanics
