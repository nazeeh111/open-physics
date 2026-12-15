import Battery.Degree
import Battery.MomentComposition
import Battery.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The operator compression supplies the analytic input to the two-regime estimate. -/
noncomputable section
open Finset
namespace Battery.Flags

variable {J T ι E : Type*} [DecidableEq J] [DecidableEq ι] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "Op" => (E →L[ℂ] E)

lemma analytic_entry (s : J → ℝ) (y : ℝ) (M N A : Finset J)
    {z : ℂ} (hn : ∀ j ∈ A, denominator s y z j ≠ 0) :
    DifferentiableAt ℂ (fun w => entry s y w A M N) z := by
  unfold entry
  apply DifferentiableAt.div
  · simp only [← eval_numPoly]
    exact (numPoly s y A M N).differentiableAt
  · unfold den
    apply DifferentiableAt.finset_prod
    intro i _
    unfold u v
    fun_prop
  · exact Finset.prod_ne_zero_iff.mpr hn

/-- Conjugate a single exact support component by the flag model. -/
def part (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → Op) (D : Op) (y : ℝ) (A : T → Finset J) (V : T → Op)
    (z : ℂ) (i : T) : Op :=
  D * block L s d P y z (A i) (V i) * D

def rawPart (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → Op) (D : Op) (y : ℝ) (A : T → Finset J) (V : T → Op)
    (z : ℂ) (i : T) : Op :=
  D * clearedBlock L s d P y z (A i) (V i) * D

lemma raw_poly (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → Op) (D : Op) (y : ℝ) (A : T → Finset J) (V : T → Op) (i : T)
    {q : ℕ} (h : ∀ M ∈ L, (M ∩ A i).card ≤ q) (f : Op →L[ℂ] ℂ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2*q ∧
    ∀ z, f (rawPart L s d P D y A V z i) = p.eval z := by
  classical
  have hi : ∀ b ∈ ({i} : Finset T), ∀ M ∈ L, (M ∩ A b).card ≤ q := by simpa
  simpa only [cleared, Finset.sum_singleton, rawPart] using
    poly_cleared L s d P D y {i} A V hi f

lemma raw_eq (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → Op) (D : Op) (y : ℝ) (A : T → Finset J) (V : T → Op)
    (z : ℂ) (i : T) (hne : den s y z (A i) ≠ 0) :
    rawPart L s d P D y A V z i = den s y z (A i) • part L s d P D y A V z i := by
  unfold rawPart part clearedBlock block
  rw [← smul_mul_assoc, ← mul_smul_comm, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [smul_smul, mul_left_comm, entry, mul_div_cancel₀ _ hne]

lemma part_diff (L : Finset (Finset J)) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → Op) (D : Op) (y : ℝ) (A : T → Finset J) (V : T → Op)
    (i : T) {z : ℂ} (hn : ∀ j ∈ A i, denominator s y z j ≠ 0) :
    DifferentiableAt ℂ (fun w => part L s d P D y A V w i) z := by
  unfold part block
  refine DifferentiableAt.mul_const (DifferentiableAt.const_mul ?_ _) _
  refine DifferentiableAt.sum fun M hM => ?_
  refine DifferentiableAt.sum fun N hN => ?_
  exact ((analytic_entry s y M N (A i) hn).const_mul _).smul (differentiableAt_const _)

variable [CompleteSpace E]

structure Frame (L : Finset (Finset J)) (T₀ : Finset J)
    (U : J → Finset ι) (s : J → ℝ) (d : Finset J → ℝ)
    (P : Finset J → Op) (D : Op) (y : ℝ) : Prop where
  labels : ∀ M ∈ L, M ⊆ T₀
  sites : ∀ j ∈ T₀, (U j).Nonempty
  packing : ∀ M ∈ L, (M : Set J).PairwiseDisjoint U
  nonnegative : ∀ M ∈ L, 0 ≤ d M
  hermitian : ∀ M ∈ L, IsSelfAdjoint (P M)
  adjoint : IsSelfAdjoint D
  idem : ∀ M ∈ L, P M * P M = P M
  unital : D * resolution L s d P * D = 1
  pos : 0 < y
  small : y ≤ 1/2
  load : ∀ i, ∑ j ∈ T₀ with i ∈ U j, (s j)^2 ≤ y^2

namespace Frame
variable {L : Finset (Finset J)} {T₀ : Finset J} {U : J → Finset ι}
    {s : J → ℝ} {d : Finset J → ℝ} {P : Finset J → E →L[ℂ] E} {D : E →L[ℂ] E} {y : ℝ}
    (h : Frame L T₀ U s d P D y)

include h

omit [DecidableEq J] [Fintype ι] in
theorem no_poles {z : ℂ} (hz : ‖z‖ ≤ 1) (j : J) (hj : j ∈ T₀) :
    denominator s y z j ≠ 0 := by
  obtain ⟨i, hi⟩ := h.sites j hj
  exact denominator_ne_zero s h.pos h.small hz (h.load i) (Finset.mem_filter.mpr ⟨hj,hi⟩)

theorem diameter (S : Finset T) (Y : T → Finset ι) (V : T → Op)
    (hc : ∀ A, ‖retained S Y V A‖ ≤ 1) (x : ℝ) :
    ‖∑ i ∈ S, part L s d P D y (fun i => touched T₀ U (Y i)) V x i‖ ≤ 1 :=
  real_contraction L T₀ s d P D y x h.labels h.nonnegative h.hermitian h.adjoint
    h.idem h.unital U S Y V zero_le_one hc

theorem diameter_sub (S : Finset T) (Y : T → Finset ι) (V : T → Op)
    (hc : ∀ A, ‖retained S Y V A‖ ≤ 1) (x : ℝ) (B : Finset ι) :
    ‖∑ i ∈ S with Y i ⊆ B, part L s d P D y (fun i => touched T₀ U (Y i)) V x i‖ ≤ 1 := by
  apply h.diameter
  intro A
  simpa only [retained, filter_filter, Finset.subset_inter_iff] using hc (B ∩ A)

theorem bound_disk (S : Finset T) (Y : T → Finset ι) (V : T → Op)
    {q : ℕ} (hq : ∀ i ∈ S, (Y i).card ≤ q)
    (hc : ∀ A, ‖retained S Y V A‖ ≤ 1) :
    DiskBounds (20*(q:ℝ)) (fun z => ∑ i ∈ S,
      part L s d P D y (fun i => touched T₀ U (Y i)) V z i) := by
  let A := fun i => touched T₀ U (Y i)
  let F := part L s d P D y A V
  let G := rawPart L s d P D y A V
  have hl : ∀ i ∈ S, ∀ M ∈ L, (M ∩ A i).card ≤ q := by
    intro i hi M hM
    refine (occupied_le U M (A i) (Y i) ?_ (h.packing M hM)).trans (hq i hi)
    intro j hj
    exact Finset.not_disjoint_iff.mp (mem_filter.mp hj).2
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hb : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    apply DifferentiableAt.differentiableWithinAt
    refine DifferentiableAt.sum fun i _ => ?_
    exact part_diff L s d P D y A V i (fun j hj => h.no_poles hb j (mem_filter.mp hj).1)
  · intro z hz
    have hmul := Moment.compose_disk S Y T₀ U (denominator s y) F G hq
      (fun x _ B => h.diameter_sub S Y V hc x B)
      (fun i hi f => raw_poly L s d P D y A V i (hl i hi) f)
      (by
        intro w hw i _
        have e : Moment.cover T₀ U (denominator s y w) (Y i) = den s y w (A i) :=
          Moment.cover_eq_prod _ _ _ _
        rw [e]
        exact raw_eq L s d P D y A V w i (e ▸
          Moment.cover_ne_zero T₀ U (denominator s y w) (h.no_poles hw) (Y i)))
      (fun _ hw => h.no_poles hw)
      (fun _ hw i => (forward_load s h.pos h.small hw (h.load i)).trans (by norm_num))
      (fun _ hw i => (inverse_load s h.pos h.small hw (h.load i)).trans (by norm_num))
      hz
    rw [mul_one] at hmul
    exact hmul.trans (Moment.growth_le_exp q)
  · intro z _ hz
    have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
    rw [← he]
    exact h.diameter S Y V hc z.re

end Frame
end Battery.Flags
