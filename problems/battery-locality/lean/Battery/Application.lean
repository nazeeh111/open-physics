import Battery.Disk
import Battery.PositiveSeries

/-!
# From the positive expansion to the norm bound

We first allow a charger written in exact support components.  Its only norm
hypothesis is contractivity of the restrictions retaining all subsets of a
given set of sites.  The site twirls and finite subset inversion supply this
hypothesis for the supplied charging terms in the next modules.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Battery

variable {E ι J β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [DecidableEq ι]
local notation "Op" => (E →L[ℂ] E)

theorem selfAdjoint_sum (S : Finset β) (C : β → Op)
    (hc : ∀ i ∈ S, IsSelfAdjoint (C i)) : IsSelfAdjoint (∑ i ∈ S, C i) := by
  rw [isSelfAdjoint_iff, star_sum]
  exact sum_congr rfl fun i hi => (hc i hi).star_eq

namespace Positive.Represents

variable [DecidableEq J] {Ω : Finset ι} {k : ℝ} {T : Finset J} {U : J → Finset ι}
    {R : E →L[ℂ] E} {P : J → E →L[ℂ] E} {p : J → ℝ} {c d : Finset J → ℝ}
    (h : Represents Ω k R T U P p c d)

include h

omit [DecidableEq J] in
theorem flag_resolution :
    Flags.resolution (packings T U Ω) (fun j => Real.sqrt (p j)) d (opProd P) = R := by
  rw [h.expansion]
  refine sum_congr rfl fun M hm => ?_
  have hs := (mem_packings.mp hm).1
  have he : Flags.weight (fun j => Real.sqrt (p j)) d M = c M := by
    rw [Flags.weight, Flags.amp, ← Finset.prod_pow, ← h.factor hs]
    exact congrArg (d M * ·) (prod_congr rfl fun j hj =>
      Real.sq_sqrt (h.label_pos j (hs hj)).le)
  rw [he]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (c M) (opProd P M)).symm

omit [DecidableEq J] in
theorem absorb {M N : Finset J} (hm : M ∈ packings T U Ω) (hn : N ⊆ M) :
    opProd P M * opProd P N = opProd P M :=
  opProd_absorb (h.commutes.on_packing hm)
    (fun j hj => h.idempotent j ((mem_packings.mp hm).1 hj)) hn

omit [DecidableEq J] in
theorem frame (hk : 1 ≤ k) {D : E →L[ℂ] E} (hd : IsSelfAdjoint D) (hu : D * R * D = 1) :
    Flags.Frame (packings T U Ω) T U (fun j => Real.sqrt (p j)) d
      (opProd P) D (1 / (2 * Real.sqrt k)) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  refine ⟨fun _ hm => (mem_packings.mp hm).1, fun j hj => (h.fits j hj).2,
    fun _ hm => (mem_packings.mp hm).2.2, fun M _ => (h.length_pos M).le, ?_, hd,
    fun _ hm => h.absorb hm (Subset.refl _), ?_, by positivity, ?_, ?_⟩
  · intro M hm
    exact opProd_selfAdjoint (h.commutes.on_packing hm)
      fun j hj => h.selfAdjoint j ((mem_packings.mp hm).1 hj)
  · rwa [h.flag_resolution]
  · exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.one_le_sqrt.mpr hk])
  · intro i
    have he : (1 / (2 * Real.sqrt k)) ^ 2 = 1 / (4 * k) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]
      norm_num
    rw [he]
    refine le_trans (le_of_eq ?_) (h.site i)
    exact sum_congr rfl fun j hj => Real.sq_sqrt (h.label_pos j (mem_filter.mp hj).1).le

/-- With the selected exponential split as D R = X, evaluation is exact. -/
theorem endpoint (S : Finset β) (Y : β → Finset ι) (V : β → Op)
    {y : ℝ} (hy : 0 < y)
    (hl : ∀ i ∈ S, ∀ j ∈ T, Disjoint (Y i) (U j) → Commute (V i) (P j))
    (D X : Op) (hr : D * R = X) :
    (∑ i ∈ S, Flags.part (packings T U Ω) (fun j => Real.sqrt (p j)) d
      (opProd P) D y (fun i => Flags.touched T U (Y i)) V (Complex.I * y) i) =
        X * (∑ i ∈ S, V i) * D := by
  unfold Flags.part
  rw [← sum_mul, ← mul_sum]
  refine Flags.normalized_plus _ _ _ _ hy S _ V
    (fun _ _ _ hm => subpacking hm sdiff_subset)
    (fun _ _ _ _ => h.decreasing sdiff_subset)
    (fun _ _ _ hm => h.absorb hm sdiff_subset) ?_ D X (by rwa [h.flag_resolution])
  intro i hi M hm
  refine commute_opProd (h.commutes.on_packing (subpacking hm sdiff_subset)) ?_
  intro j hj
  obtain ⟨hjM, hjA⟩ := mem_sdiff.mp hj
  have hjT := (mem_packings.mp hm).1 hjM
  apply hl i hi j hjT
  by_contra hn
  exact hjA (mem_filter.mpr ⟨hjT, hn⟩)

end Positive.Represents

/-- Split the thermal exponential into a product of two equal factors. -/
theorem split_exp (H : Op) (hH : IsSelfAdjoint H) (g k : ℝ) :
    let G := (↑(g⁻¹) : ℂ) • H
    let u := (↑((1 / (128 * k)) / 2 : ℝ) : ℂ)
    let R := NormedSpace.exp ℝ ((1 / (128 * k * g)) • H)
    let D := NormedSpace.exp ℂ (u • (-G))
    let X := NormedSpace.exp ℂ (u • G)
    IsSelfAdjoint D ∧ D * R = X ∧ X * D = 1 := by
  intro G u R D X
  have hs : IsSelfAdjoint D := by
    simp only [D, G, u, isSelfAdjoint_iff, NormedSpace.star_exp, star_smul, star_neg,
      Complex.star_def, Complex.conj_ofReal, hH.star_eq]
  have he : R = X * X := by
    unfold R X
    rw [NormedSpace.exp_eq_exp ℝ ℂ (E →L[ℂ] E), RCLike.real_smul_eq_coe_smul (K := ℂ),
      ← NormedSpace.exp_add_of_commute (Commute.refl (u • G))]
    unfold u G
    rw [← add_smul, smul_smul]
    have hscl : (↑(1 / (128 * k * g) : ℝ) : ℂ) =
        ((↑((1 / (128 * k)) / 2 : ℝ) : ℂ) + ↑((1 / (128 * k)) / 2 : ℝ)) * ↑(g⁻¹) := by
      push_cast
      ring
    exact congrArg (fun t : ℂ => NormedSpace.exp ℂ (t • H)) hscl
  have he' : D * X = 1 := by
    unfold D X
    rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (u • G)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  refine ⟨hs, by rw [he, ← mul_assoc, he', one_mul], ?_⟩
  unfold D X
  rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl (u • G)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

variable [Fintype ι] [Fintype J] [DecidableEq J] [FiniteDimensional ℂ E]

/-- Upper bound for exact charging components with contractive restrictions.
All packing, spectral, compression and analytic data are constructed here. -/
theorem exact_support_bound (U : J → Finset ι) (H : J → Op)
    (S : Finset β) (Y : β → Finset ι) (V : β → Op) {k g : ℝ} {q : ℕ}
    (hk : 1 ≤ k) (hg : 0 < g) (hq : 1 ≤ q) (hn : 0 < ‖∑ i ∈ S, V i‖)
    (hcard : ∀ j, ((U j).card : ℝ) ≤ k)
    (hsite : ∀ a, (∑ j with a ∈ U j, ‖H j‖) ≤ g)
    (h0 : ∀ j, U j = ∅ → ∃ s : ℝ, H j = s • (1 : E →L[ℂ] E))
    (hh : ∀ j, IsSelfAdjoint (H j)) (hc : Positive.LocalCommute univ U H)
    (hv : ∀ i ∈ S, IsSelfAdjoint (V i)) (hy : ∀ i ∈ S, (Y i).card ≤ q)
    (hl : ∀ i ∈ S, ∀ j, Disjoint (Y i) (U j) → Commute (V i) (H j))
    (ha : ∀ A, ‖Flags.retained S Y V A‖ ≤ ‖∑ i ∈ S, V i‖) :
    let B := ∑ j, H j
    let C := ∑ i ∈ S, V i
    ‖B * C - C * B‖ / ((q : ℝ) * g * ‖C‖) ≤ 30720 * Real.sqrt k := by
  intro B C
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hb : IsSelfAdjoint B := selfAdjoint_sum univ H fun j _ => hh j
  have hc' : IsSelfAdjoint C := selfAdjoint_sum S V hv
  have hn' : 0 < ‖C‖ := hn
  have hr : |1 / (128 * k * g)| ≤ 1 / (128 * k * g) := by
    rw [abs_of_pos (by positivity)]
  obtain ⟨T, P, p, c, d, h, hp⟩ :=
    Positive.positive_representation_at_time hk hg hr hcard hsite h0
      (fun j => subset_univ (U j)) hh hc
  obtain ⟨hD, hR, hX⟩ := split_exp B hb g k
  have hf := h.frame hk hD (by rw [hR, hX])
  let a := (↑(‖C‖⁻¹) : ℂ)
  let W := fun i => a • V i
  have hw : ∀ i ∈ S, IsSelfAdjoint (W i) := by
    intro i hi
    simp only [W, a, isSelfAdjoint_iff, star_smul, Complex.star_def,
      Complex.conj_ofReal, (hv i hi).star_eq]
  have hw' : ∀ A, ‖Flags.retained S Y W A‖ ≤ 1 := by
    intro A
    have he : ‖a‖ = ‖C‖⁻¹ := Complex.norm_of_nonneg (by positivity)
    unfold Flags.retained W
    rw [← smul_sum, norm_smul, he]
    exact (mul_le_mul_of_nonneg_left (ha A) (by positivity : 0 ≤ ‖C‖⁻¹)).trans
      (inv_mul_cancel₀ hn'.ne').le
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  refine battery_ratio_bound hb hc' hn' hg hq' hk (hf.bound_disk S Y W hy hw') ?_ ?_
  · intro x _
    exact Flags.real_selfAdjoint _ _ _ _ _ _ _ x hf.labels hf.nonnegative
      hf.hermitian hf.adjoint _ S Y W hw
  · have hl' : ∀ i ∈ S, ∀ j ∈ T, Disjoint (Y i) j.1 → Commute (W i) (P j) := by
      intro i hi j hj hdis
      apply hp j hj
      exact fun l hsub => (hl i hi l (Disjoint.mono_right hsub hdis)).smul_left a
    rw [h.endpoint S Y W hf.pos hl' _ _ hR]
    unfold W
    rw [← smul_sum]
    rfl

end Battery
