import Battery.PositiveActivity
import Battery.PositiveComponents
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Choose

/-!
# Positive representation of the operator exponential

The argument groups Taylor words by the set of interaction labels they use.
Subset inversion, the finite component decomposition and the connected-word bound
give the scalar activities. Spectral interpolation gives local projections. The
result also includes finite label restriction and the nested unit-vector formula.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J R : Type*} [DecidableEq J] [Ring R] [Fintype J] [DecidableEq ι]
  {U : J → Finset ι} {B : Finset J → R} {V : Finset ι}

private theorem group_components {Ω : Finset ι} (hv : V ⊆ Ω)
    (i : ι) (U : J → Finset ι) (B : Finset J → R) (F : Finset ι → R) :
    (∑ C ∈ (allowed U V).powerset with Joined U C ∧ i ∈ C.biUnion U,
      B C * F (V \ C.biUnion U)) =
    ∑ W ∈ through (supports Ω) id V i, grouped U B W * F (V \ W) := by
  have hmap : ∀ C ∈ (allowed U V).powerset.filter (fun C => Joined U C ∧ i ∈ C.biUnion U),
      C.biUnion U ∈ through (supports Ω) id V i := by
    intro C hC
    obtain ⟨hsc, -, hi⟩ := mem_filter.mp hC
    have hcv := subset_allowed.mp (mem_powerset.mp hsc)
    exact mem_through.mpr ⟨mem_supports.mpr ⟨hcv.trans hv, i, hi⟩, hi, hcv⟩
  rw [← sum_fiberwise_of_maps_to (g := fun C : Finset J => C.biUnion U) hmap
    (fun C => B C * F (V \ C.biUnion U))]
  refine sum_congr rfl fun W hW => ?_
  unfold grouped
  rw [sum_mul]
  refine sum_congr ?_ ?_
  · ext C
    simp only [mem_filter, mem_powerset, subset_allowed, subset_univ, true_and]
    constructor
    · exact fun h => ⟨h.1.2.1, h.2⟩
    · rintro ⟨hc, he⟩
      obtain ⟨-, hi, hwv⟩ := mem_through.mp hW
      rw [he]
      exact ⟨⟨hwv, hc, hi⟩, rfl⟩
  · intro C hC
    rw [(mem_filter.mp hC).2.2]

/-- Reconstruct the disjoint-family sum from multiplicative exact-label coefficients. -/
theorem subsetSum_eq_opSum (hne : ∀ j, (U j).Nonempty) (h0 : B ∅ = 1)
    (hmul : ∀ C D : Finset J, Disjoint (C.biUnion U) (D.biUnion U) → B (C ∪ D) = B C * B D)
    {Ω : Finset ι} {Y : Finset ι → R} (hc : LocalCommute (supports Ω) id Y)
    (hy : ∀ W ∈ supports Ω, grouped U B W = Y W) (hv : V ⊆ Ω) :
    subsetSum B (allowed U V) = opSum (supports Ω) id Y V := by
  let F := fun V => subsetSum B (allowed U V)
  have recF : ∀ V ⊆ Ω, ∀ i, F V = F (V.erase i) +
      ∑ W ∈ through (supports Ω) id V i, grouped U B W * F (V \ W) := by
    intro V hV i
    change subsetSum B (allowed U V) = _ + _
    rw [component_sum hne V i B, ← group_components hV i U B F]
    congr 1
    refine sum_congr rfl fun C _ => ?_
    unfold F subsetSum
    rw [mul_sum]
    exact sum_congr rfl fun D hD => hmul C D
      (subset_sdiff.mp (subset_allowed.mp (mem_powerset.mp hD))).2.symm
  change F V = _
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have he : allowed U ∅ = ∅ := by
        apply eq_empty_of_forall_not_mem
        intro j hj
        obtain ⟨u, hu⟩ := hne j
        exact not_mem_empty u ((mem_filter.mp hj).2 hu)
      rw [opSum_empty (S := supports Ω) (U := id) Y (fun W hW => (mem_supports.mp hW).2)]
      simp [F, subsetSum, he, h0]
    · rw [recF V hv i, hc.opSum_recurrence V i, ih _ (erase_ssubset hi)
        ((erase_subset _ _).trans hv)]
      congr 1
      refine sum_congr rfl fun W hW => ?_
      obtain ⟨hΩ, -, hwv⟩ := mem_through.mp hW
      rw [hy W hΩ]
      exact congrArg (fun X : R => Y W * X)
        (ih (V \ W) (sdiff_ssubset hwv (mem_supports.mp hΩ).2) (sdiff_subset.trans hv))

end Battery.Positive

end

/-! # Self-adjointness by reversing connected words -/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive
variable {ι J R : Type*} [NormedRing R] {H : J → R} [Fintype J] [DecidableEq ι]
  {U : J → Finset ι} [NormedAlgebra ℝ R] [DecidableEq J]

omit [Fintype J] in
theorem labels_biUnion {L : Type*} [Fintype L] (U : J → Finset ι) (w : L → J) :
    (labels w).biUnion U = wordSupport U w := by
  exact Finset.image_biUnion

omit [Fintype J] in
private theorem labels_reverse {n : ℕ} (w : Fin n → J) :
    labels (w ∘ Fin.rev) = labels w := by
  ext j
  simp only [labels, mem_image, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.rev, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.rev, by rw [Fin.rev_rev]⟩

theorem level_selfAdjoint [StarRing R] [StarModule ℝ R] (hh : ∀ j, IsSelfAdjoint (H j))
    (hne : ∀ j, (U j).Nonempty) (k : ℝ) (W : Finset ι) (n : ℕ) :
    IsSelfAdjoint (level U H k W n) := by
  have hrev : ∀ w : Fin (n + 1) → J, (Connected U w ∧ wordSupport U w = W) →
      Connected U (w ∘ Fin.rev) ∧ wordSupport U (w ∘ Fin.rev) = W := by
    intro w hw
    simpa only [connected_iff_joined hne, ← labels_biUnion, labels_reverse] using hw
  rw [isSelfAdjoint_iff, level, star_sum]
  refine sum_bij' (fun w _ => w ∘ Fin.rev) (fun w _ => w ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
  · exact fun w hw => mem_filter.mpr ⟨mem_univ _, hrev w (mem_filter.mp hw).2⟩
  · exact fun w hw => mem_filter.mpr ⟨mem_univ _, hrev w (mem_filter.mp hw).2⟩
  · exact fun w _ => funext fun x => by simp
  · exact fun w _ => funext fun x => by simp
  · intro w _
    rw [star_smul, star_trivial, star_wordProduct hh]

theorem activity_selfAdjoint [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (hh : ∀ j, IsSelfAdjoint (H j)) (hne : ∀ j, (U j).Nonempty) (k : ℝ) (W : Finset ι) :
    IsSelfAdjoint (activity U H k W) := by
  rw [isSelfAdjoint_iff, activity, tsum_star]
  exact tsum_congr fun n => (level_selfAdjoint hh hne k W n).star_eq

end Battery.Positive

end

/-!
# Exact regrouping of the operator exponential
-/
noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [Fintype J] [DecidableEq J] [DecidableEq ι] {H : J → R} {U : J → Finset ι}

theorem subsetSum_exactValue (H : J → R) (k : ℝ) (D : Finset J) :
    subsetSum (exactValue H k) D =
      NormedSpace.exp ℝ ((1 / (128 * k)) • ∑ j ∈ D, H j) := by
  have h : HasSum (fun n => ∑ E ∈ D.powerset, exactTerm H k E n)
      (subsetSum (exactValue H k) D) :=
    hasSum_sum fun E _ => (exactTerm_summable H k E).hasSum
  exact h.unique (exactTerm_hasSum H k D)

/-- Commuting disjoint families multiply after summing all powers on the two
sides separately.  Subset inversion gives the identity also for the exact families. -/
theorem exactValue_mul (hne : ∀ j, (U j).Nonempty) (hc : LocalCommute univ U H)
    (k : ℝ) (C D : Finset J) (hd : Disjoint (C.biUnion U) (D.biUnion U)) :
    exactValue H k (C ∪ D) = exactValue H k C * exactValue H k D := by
  have hcd := label_disjoint hne hd
  refine mul_of_subsetSum hcd fun E he F hf => ?_
  rw [subsetSum_exactValue, subsetSum_exactValue, subsetSum_exactValue, sum_union (hcd.mono he hf),
    smul_add]
  apply NormedSpace.exp_add_of_commute
  apply Commute.smul_left
  apply Commute.smul_right
  refine Commute.sum_left _ _ _ fun j hj => Commute.sum_right _ _ _ fun l hl => ?_
  refine hc j (mem_univ _) l (mem_univ _) (hd.mono ?_ ?_)
  · exact fun _ h => mem_biUnion.mpr ⟨j, he hj, h⟩
  · exact fun _ h => mem_biUnion.mpr ⟨l, hf hl, h⟩

omit [CompleteSpace R] in
private theorem grouped_term (h : ∀ j, (U j).Nonempty) (H : J → R) (k : ℝ)
    (W : Finset ι) (n : ℕ) :
    (∑ C ∈ (univ : Finset J).powerset with Joined U C ∧ C.biUnion U = W,
      exactTerm H k C n) =
    ∑ w : Fin n → J with Connected U w ∧ wordSupport U w = W,
      coeff k n • wordProduct H w := by
  let D := (univ : Finset J).powerset.filter fun C => Joined U C ∧ C.biUnion U = W
  let F := (univ : Finset (Fin n → J)).filter fun w => Connected U w ∧ wordSupport U w = W
  have hmap : ∀ w ∈ F, labels w ∈ D := by
    intro w hw
    obtain ⟨-, hc, hw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), (connected_iff_joined h w).mp hc,
      (labels_biUnion U w).trans hw⟩
  rw [← sum_fiberwise_of_maps_to hmap (fun w => coeff k n • wordProduct H w)]
  refine sum_congr rfl fun C hC => ?_
  change (∑ w : Fin n → J with labels w = C, coeff k n • wordProduct H w) = _
  refine sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp only [F, mem_filter, mem_univ, true_and, connected_iff_joined h, ← labels_biUnion]
  exact ⟨fun he => ⟨by rw [he]; exact (mem_filter.mp hC).2, he⟩, fun hw => hw.2⟩

/-- For nonempty supports the grouped coefficient is precisely the connected activity. -/
theorem grouped_eq_activity (h : ∀ j, (U j).Nonempty) (H : J → R) (k : ℝ)
    {W : Finset ι} (hw : W.Nonempty) :
    grouped U (exactValue H k) W = activity U H k W := by
  let D := (univ : Finset J).powerset.filter fun C => Joined U C ∧ C.biUnion U = W
  have hs : HasSum (fun n => ∑ C ∈ D, exactTerm H k C n)
      (grouped U (exactValue H k) W) :=
    hasSum_sum fun C _ => (exactTerm_summable H k C).hasSum
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  have hz : (∑ C ∈ D, exactTerm H k C 0) = 0 := by
    unfold D
    rw [grouped_term h H k W 0]
    refine sum_eq_zero fun w h' => ?_
    have hem : wordSupport U w = ∅ := by simp [wordSupport]
    exact (hw.ne_empty ((mem_filter.mp h').2.2.symm.trans hem)).elim
  rw [hz, zero_add]
  exact tsum_congr fun n => grouped_term h H k W (n + 1)

/-- Exact disjoint-family formula for exp(t H), t = 1/(128k).  No scalar activity
smallness is needed for this algebraic identity in a complete normed algebra. -/
theorem exp_eq_opSum (hne : ∀ j, (U j).Nonempty) (hc : LocalCommute univ U H)
    (k : ℝ) {Ω : Finset ι} (hv : ∀ j, U j ⊆ Ω) :
    NormedSpace.exp ℝ ((1 / (128 * k)) • ∑ j, H j) =
      opSum (supports Ω) id (activity U H k) Ω := by
  have h0 : exactValue H k ∅ = 1 := by
    simpa [subsetSum, NormedSpace.exp_zero] using subsetSum_exactValue H k ∅
  have hall : allowed U Ω = univ := eq_univ_of_forall fun j =>
    mem_filter.mpr ⟨mem_univ _, hv j⟩
  have he := subsetSum_eq_opSum hne h0 (exactValue_mul hne hc k)
    (hc.activity (supports Ω) k)
    (fun W hW => grouped_eq_activity hne H k (mem_supports.mp hW).2) (Subset.refl Ω)
  rw [hall, subsetSum_exactValue] at he
  exact he

end Battery.Positive

end

/-!
# Real spectral steps for a positive projection expansion

A self-adjoint operator A with norm a becomes positive after adding a times the
identity.  At each distinct strictly positive eigenvalue s of this shifted operator
use the spectral projection onto the eigenvalues at least s.  Its scalar coefficient
is the gap from the preceding level.  All projections are polynomials in A, so every
operator commuting with A also commutes with the projections.
-/

noncomputable section
open Finset
open scoped Classical Function
namespace Battery.Positive

/-- The positive levels among a finite set of nonnegative spectral values. -/
def positiveLevels (L : Finset ℝ) : Finset ℝ := L.filter (0 < ·)

/-- Gap above the preceding value, taking the preceding value to be zero at the bottom. -/
def gap (D : Finset ℝ) (s : ℝ) : ℝ :=
  if h : (D.filter (· < s)).Nonempty then s - (D.filter (· < s)).max' h else s

theorem gap_pos {D : Finset ℝ} {s : ℝ} (hs : 0 < s) : 0 < gap D s := by
  unfold gap
  split
  · rename_i h
    exact sub_pos.mpr (mem_filter.mp (max'_mem _ h)).2
  · exact hs

/-- Telescoping remains valid with repeated eigenvalues removed. -/
theorem sum_gap {D : Finset ℝ} {s : ℝ} (hs : s ∈ D) :
    (∑ t ∈ D with t ≤ s, gap D t) = s := by
  suffices ∀ n : ℕ, ∀ u ∈ D, (D.filter (· ≤ u)).card = n →
      (∑ t ∈ D with t ≤ u, gap D t) = u from this _ s hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    have hmem : u ∈ D.filter (· ≤ u) := mem_filter.mpr ⟨hu, le_rfl⟩
    have he : (D.filter (· ≤ u)).erase u = D.filter (· < u) := by
      ext t
      simp only [mem_erase, mem_filter]
      exact ⟨fun h => ⟨h.2.1, lt_of_le_of_ne h.2.2 h.1⟩,
        fun h => ⟨h.2.ne, h.1, h.2.le⟩⟩
    rw [← sum_erase_add _ _ hmem, he]
    by_cases h : (D.filter (· < u)).Nonempty
    · let v := (D.filter (· < u)).max' h
      have hv : v ∈ D.filter (· < u) := max'_mem _ h
      have hvD := (mem_filter.mp hv).1
      have hlt := (mem_filter.mp hv).2
      have hvE : D.filter (· ≤ v) = D.filter (· < u) := by
        ext t
        constructor
        · intro ht
          obtain ⟨htD, htv⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨htD, htv.trans_lt hlt⟩
        · exact fun ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, le_max' _ t ht⟩
      have hm : (D.filter (· ≤ v)).card < n := by
        rw [hvE, ← he, ← hn]
        exact card_lt_card (erase_ssubset hmem)
      rw [← hvE, ih _ hm v hvD rfl]
      have hg : gap D u = u - v := dif_pos h
      rw [hg]
      ring
    · have hg : gap D u = u := dif_neg h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty, hg, zero_add]

theorem sum_gap_le {L : Finset ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ s ∈ L, s ≤ 2 * a) :
    (∑ s ∈ positiveLevels L, gap (positiveLevels L) s) ≤ 2 * a := by
  let D := positiveLevels L
  rcases D.eq_empty_or_nonempty with he | hne
  · change (∑ s ∈ D, gap D s) ≤ _
    rw [he, sum_empty]
    exact mul_nonneg (by norm_num) ha
  · let v := D.max' hne
    have hv : v ∈ D := max'_mem _ hne
    have he : D.filter (· ≤ v) = D := filter_true_of_mem (fun t ht => le_max' _ t ht)
    have hs := sum_gap hv
    rw [he] at hs
    exact hs.le.trans (hb v (mem_filter.mp hv).1)

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Spectral data stated algebraically.  The right factors of the shifted operator
detect equality, which in finite dimensions follows from an orthonormal eigenbasis. -/
structure Spectral (A : R) (a : ℝ) (L : Finset ℝ) : Prop where
  lower : ∀ s ∈ L, 0 ≤ s
  upper : ∀ s ∈ L, s ≤ 2 * a
  separates : ∀ X Y : R, (∀ s ∈ L, ∀ Z : R, (A + a • (1 : R)) * Z = s • Z →
    X * Z = Y * Z) → X = Y

private def lagrangeFactor (B : R) (t u : ℝ) : R := (t - u)⁻¹ • (B - u • (1 : R))

private theorem comm_factor {X B : R} (h : Commute X B) (t u : ℝ) :
    Commute X (lagrangeFactor B t u) :=
  (h.sub_right ((Commute.one_right _).smul_right _)).smul_right _

private theorem commute_factors (B : R) (t : ℝ) (L : Finset ℝ) :
    (L : Set ℝ).Pairwise (Commute on lagrangeFactor B t) :=
  fun u _ v _ _ => comm_factor (comm_factor (Commute.refl B) t u).symm t v

/-- Projection onto one eigenspace via the Lagrange interpolation polynomial. -/
def spectralPoint (B : R) (L : Finset ℝ) (t : ℝ) : R :=
  opProd (lagrangeFactor B t) (L.erase t)

/-- Projection onto the direct sum of the eigenspaces at or above s. -/
def threshold (B : R) (L : Finset ℝ) (s : ℝ) : R :=
  ∑ t ∈ L with s ≤ t, spectralPoint B L t

theorem commute_spectralPoint {X B : R} (h : Commute X B) (L : Finset ℝ) (t : ℝ) :
    Commute X (spectralPoint B L t) :=
  commute_opProd (commute_factors _ _ _) fun u _ => comm_factor h t u

theorem commute_threshold {X B : R} (h : Commute X B) (L : Finset ℝ) (s : ℝ) :
    Commute X (threshold B L s) :=
  Commute.sum_right _ _ _ fun t _ => commute_spectralPoint h L t

theorem spectralPoint_selfAdjoint [StarRing R] [StarModule ℝ R] {B : R}
    (h : IsSelfAdjoint B) (L : Finset ℝ) (t : ℝ) : IsSelfAdjoint (spectralPoint B L t) := by
  refine opProd_selfAdjoint (commute_factors _ _ _) fun u _ => ?_
  simp only [isSelfAdjoint_iff, lagrangeFactor, star_smul, star_trivial, star_sub, h.star_eq,
    star_one]

theorem threshold_selfAdjoint [StarRing R] [StarModule ℝ R] {B : R}
    (h : IsSelfAdjoint B) (L : Finset ℝ) (s : ℝ) : IsSelfAdjoint (threshold B L s) := by
  rw [isSelfAdjoint_iff, threshold, star_sum]
  exact sum_congr rfl fun t _ => (spectralPoint_selfAdjoint h L t).star_eq

theorem spectralPoint_on {B Z : R} {L : Finset ℝ} {s : ℝ} (hs : s ∈ L)
    (hz : B * Z = s • Z) (t : ℝ) :
    spectralPoint B L t * Z = if t = s then Z else 0 := by
  have hc := commute_factors B t (L.erase t)
  rw [spectralPoint, opProd_eq hc]
  by_cases ht : t = s
  · subst t
    rw [if_pos rfl]
    refine noncommProd_induction (L.erase s) (lagrangeFactor B s) hc
      (fun X => X * Z = Z) ?_ (one_mul _) ?_
    · intro X Y hx hy
      rw [mul_assoc, hy, hx]
    · intro u hu
      have hne : s - u ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hu).1.symm
      rw [lagrangeFactor, smul_mul_assoc, sub_mul, hz, smul_mul_assoc, one_mul,
        ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · have hm : s ∈ L.erase t := mem_erase.mpr ⟨Ne.symm ht, hs⟩
    rw [if_neg ht, ← noncommProd_erase_mul _ hm _ hc, mul_assoc, lagrangeFactor,
      smul_mul_assoc, sub_mul, hz, smul_mul_assoc, one_mul, sub_self, smul_zero, mul_zero]

theorem threshold_on {B Z : R} {L : Finset ℝ} {s : ℝ} (hs : s ∈ L)
    (hz : B * Z = s • Z) (t : ℝ) :
    threshold B L t * Z = if t ≤ s then Z else 0 := by
  rw [threshold, sum_mul]
  simp_rw [spectralPoint_on hs hz]
  rw [sum_ite_eq']
  simp only [mem_filter, hs, true_and]

variable {A : R} {a : ℝ} {L : Finset ℝ}

theorem Spectral.idempotent (h : Spectral A a L) (t : ℝ) :
    threshold (A + a • (1 : R)) L t * threshold (A + a • (1 : R)) L t =
      threshold (A + a • (1 : R)) L t := by
  refine h.separates _ _ fun s hs Z hz => ?_
  rw [mul_assoc, threshold_on hs hz]
  split
  · rename_i ht
    rw [threshold_on hs hz, if_pos ht]
  · exact mul_zero _

theorem Spectral.resolve (h : Spectral A a L) :
    A = (∑ t ∈ positiveLevels L, gap (positiveLevels L) t •
      threshold (A + a • (1 : R)) L t) - a • (1 : R) := by
  refine h.separates _ _ fun s hs Z hz => ?_
  have hgap : (∑ t ∈ positiveLevels L with t ≤ s, gap (positiveLevels L) t) = s := by
    rcases (h.lower s hs).eq_or_lt with he | hpos
    · subst s
      refine sum_eq_zero fun t ht => ?_
      obtain ⟨ht, hle⟩ := mem_filter.mp ht
      exact (not_lt_of_ge hle (mem_filter.mp ht).2).elim
    · exact sum_gap (mem_filter.mpr ⟨hs, hpos⟩)
  rw [sub_mul, sum_mul, smul_mul_assoc a (1 : R) Z, one_mul]
  simp_rw [smul_mul_assoc, threshold_on hs hz, smul_ite_zero]
  rw [← sum_filter, ← sum_smul, hgap, ← hz, add_mul, smul_mul_assoc, one_mul,
    add_sub_cancel_right]

end Battery.Positive

namespace Battery.Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]

/-- Diagonalize an actual finite-dimensional self-adjoint operator. -/
theorem spectral_of_selfAdjoint {A : E →L[ℂ] E} (h : IsSelfAdjoint A) :
    ∃ L : Finset ℝ, Spectral A ‖A‖ L := by
  let n := Module.finrank ℂ E
  let e : OrthonormalBasis (Fin n) ℂ E := h.isSymmetric.eigenvectorBasis rfl
  let l : Fin n → ℝ := h.isSymmetric.eigenvalues rfl
  let t (i : Fin n) := l i + ‖A‖
  have heig : ∀ i, A (e i) = l i • e i := by
    intro i
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact h.isSymmetric.apply_eigenvectorBasis rfl i
  have hbound : ∀ i, |l i| ≤ ‖A‖ := by
    intro i
    have hb := A.le_opNorm (e i)
    rwa [heig, norm_smul, Real.norm_eq_abs, e.norm_eq_one, mul_one, mul_one] at hb
  refine ⟨univ.image t, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    unfold t
    linarith [(abs_le.mp (hbound i)).1]
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    unfold t
    linarith [(abs_le.mp (hbound i)).2]
  · intro X Y hxy
    apply ContinuousLinearMap.ext
    intro x
    rw [← e.sum_repr' x, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    let Z := (innerSL ℂ (e i)).smulRight (e i)
    have hz : (A + ‖A‖ • (1 : E →L[ℂ] E)) * Z = t i • Z := by
      apply ContinuousLinearMap.ext
      intro y
      change A ((innerSL ℂ (e i) y) • e i) + ‖A‖ • ((innerSL ℂ (e i) y) • e i) =
        (l i + ‖A‖) • ((innerSL ℂ (e i) y) • e i)
      rw [map_smul, heig, smul_comm (innerSL ℂ (e i) y) (l i), add_smul]
    exact congrArg (fun P : E →L[ℂ] E => P x)
      (hxy _ (mem_image_of_mem t (mem_univ i)) Z hz)

end Battery.Positive

end

/-!
# Positive operator representation

The finite labels are pairs consisting of a support and a positive spectral level.
The theorem records everything used by the subsequent compression, including the
commutation of each individual projection with operators commuting with the local
interaction terms inside its support.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {I J ι R : Type*}

/-- Positive representation with explicit coefficient, length and label-weight functions. -/
structure Represents [DecidableEq ι] [Ring R] [StarRing R] [Algebra ℝ R]
    (Ω : Finset ι) (k : ℝ) (R₀ : R) (T : Finset J) (U : J → Finset ι)
    (P : J → R) (p : J → ℝ) (c d : Finset J → ℝ) : Prop where
  fits : ∀ j ∈ T, U j ⊆ Ω ∧ (U j).Nonempty
  commutes : LocalCommute T U P
  selfAdjoint : ∀ j ∈ T, IsSelfAdjoint (P j)
  idempotent : ∀ j ∈ T, P j * P j = P j
  label_pos : ∀ j ∈ T, 0 < p j
  site : ∀ i, (∑ j ∈ T with i ∈ U j, p j) ≤ 1 / (4 * k)
  coefficient_pos : ∀ M ⊆ T, 0 < c M
  length_pos : ∀ M, 0 < d M
  decreasing : Antitone d
  ratio : ∀ M ⊆ T, d M = c M / ∏ j ∈ M, p j
  expansion : R₀ = ∑ M ∈ packings T U Ω, c M • opProd P M

section Levels

variable [DecidableEq I]

/-- One label per distinct positive level of each activity. -/
def spectralLabels (S : Finset I) (L : I → Finset ℝ) : Finset (I × ℝ) :=
  S.biUnion fun t => (positiveLevels (L t)).image (Prod.mk t)

theorem mem_spectralLabels {S : Finset I} {L : I → Finset ℝ} {j : I × ℝ} :
    j ∈ spectralLabels S L ↔ j.1 ∈ S ∧ j.2 ∈ positiveLevels (L j.1) := by
  rcases j with ⟨t, s⟩
  simp [spectralLabels]

theorem spectral_fiber {B : Type*} [AddCommMonoid B] {S : Finset I} {t : I}
    (ht : t ∈ S) (L : I → Finset ℝ) (f : I × ℝ → B) :
    (∑ j ∈ spectralLabels S L with j.1 = t, f j) =
      ∑ s ∈ positiveLevels (L t), f (t, s) := by
  symm
  refine sum_bij' (fun s _ => (t, s)) (fun j _ => j.2) ?_ ?_ ?_ ?_ ?_
  · exact fun s hs => mem_filter.mpr ⟨mem_spectralLabels.mpr ⟨ht, hs⟩, rfl⟩
  · rintro ⟨u, s⟩ h
    obtain ⟨hj, he⟩ := mem_filter.mp h
    change u = t at he
    subst u
    exact (mem_spectralLabels.mp hj).2
  · exact fun _ _ => rfl
  · exact fun j hj => Prod.ext (mem_filter.mp hj).2.symm rfl
  · exact fun _ _ => rfl

def spectralMass (L : I → Finset ℝ) (j : I × ℝ) : ℝ := gap (positiveLevels (L j.1)) j.2

theorem spectralMass_pos {S : Finset I} {L : I → Finset ℝ} {j : I × ℝ}
    (hj : j ∈ spectralLabels S L) : 0 < spectralMass L j :=
  gap_pos (mem_filter.mp (mem_spectralLabels.mp hj).2).2

end Levels

section Projections

variable [NormedRing R] [NormedAlgebra ℝ R]

/-- The spectral projection attached to a label. -/
def spectralOperator (A : I → R) (L : I → Finset ℝ) (j : I × ℝ) : R :=
  threshold (A j.1 + ‖A j.1‖ • (1 : R)) (L j.1) j.2

theorem commute_spectralOperator (A : I → R) (L : I → Finset ℝ) (j : I × ℝ)
    {Y : R} (h : Commute Y (A j.1)) : Commute Y (spectralOperator A L j) :=
  commute_threshold (h.add_right ((Commute.one_right _).smul_right _)) _ _

variable [DecidableEq ι] {Ω : Finset ι} {k : ℝ} {A : Finset ι → R}
  {L : Finset ι → Finset ℝ}

/-- The projection expansion of the packing sum of any sufficiently small
family of self-adjoint activities with finite spectral data. -/
theorem represents_opSum [StarRing R] [StarModule ℝ R]
    (h : Small (supports Ω) id (fun W => ‖A W‖) k)
    (hc : LocalCommute (supports Ω) id A)
    (ha : ∀ W, IsSelfAdjoint (A W)) (hl : ∀ W, Spectral (A W) ‖A W‖ (L W)) :
    Represents Ω k (opSum (supports Ω) id A Ω) (spectralLabels (supports Ω) L) Prod.fst
      (spectralOperator A L) (p Prod.fst (spectralMass L) k)
      (c (supports Ω) id (fun W => ‖A W‖) Ω Prod.fst (spectralMass L))
      (d (supports Ω) id (fun W => ‖A W‖) Ω Prod.fst k) := by
  let T := spectralLabels (supports Ω) L
  let P := spectralOperator A L
  let b := spectralMass L
  let a := fun W => ‖A W‖
  have hπ : ∀ j ∈ T, j.1 ∈ supports Ω := fun j hj => (mem_spectralLabels.mp hj).1
  have hb : ∀ j ∈ T, 0 < b j := fun j hj => spectralMass_pos hj
  have hmass : ∀ W ∈ supports Ω, (∑ j ∈ T with j.1 = W, b j) ≤ 2 * a W := by
    intro W hw
    rw [spectral_fiber hw L b]
    exact sum_gap_le (norm_nonneg _) (hl W).upper
  have hresolve : ∀ W ∈ supports Ω, A W = resolved T Prod.fst a b P W := by
    intro W hw
    rw [resolved, spectral_fiber hw L (fun j => b j • P j)]
    exact (hl W).resolve
  have hp : LocalCommute T Prod.fst P := by
    intro j hj l hl' hd
    have hcomm := hc j.1 (hπ j hj) l.1 (hπ l hl') hd
    exact (commute_spectralOperator A L j (commute_spectralOperator A L l hcomm).symm).symm
  refine ⟨fun j hj => mem_supports.mp (hπ j hj), hp, ?_, ?_,
    fun j hj => p_pos Prod.fst k (hb j hj), ?_, ?_, h.d_pos Ω Prod.fst,
    h.d_antitone Ω Prod.fst, ?_, ?_⟩
  · intro j _
    apply threshold_selfAdjoint
    simp only [isSelfAdjoint_iff, star_add, star_smul, star_trivial, star_one, (ha j.1).star_eq]
  · exact fun j _ => (hl j.1).idempotent j.2
  · exact h.p_site T Prod.fst hπ (fun _ _ => rfl) hmass
  · exact fun M hm => h.c_pos Ω Prod.fst fun j hj => hb j (hm hj)
  · exact fun M hm => d_eq_div _ _ _ _ _ _ fun j hj => hb j (hm hj)
  · exact opSum_eq_positiveSum hp hπ (fun _ _ => rfl) h.nonempty hresolve Ω

variable [Fintype J] {U : J → Finset ι} {H : J → R}

theorem commute_activity {Y : R} {W : Finset ι}
    (hy : ∀ j, U j ⊆ W → Commute Y (H j)) (k : ℝ) :
    Commute Y (activity U H k W) := by
  unfold activity
  refine Commute.tsum_right _ fun n => Commute.sum_right _ _ _ fun w hw => ?_
  apply Commute.smul_right
  refine commute_wordProduct fun x => hy (w x) ?_
  rw [← (mem_filter.mp hw).2.2]
  exact fun i hi => mem_biUnion.mpr ⟨x, mem_univ _, hi⟩

end Projections

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]
  [Fintype J] [DecidableEq J] [DecidableEq ι] {U : J → Finset ι}
  {H : J → E →L[ℂ] E} {k : ℝ} {Ω : Finset ι}

/-- Positive representation for a normalized finite system.  The auxiliary space
and tensor factors enter only via commutation on disjoint supports. -/
theorem positive_representation (hload : LocalLoad U (fun j => ‖H j‖) k)
    (hne : ∀ j, (U j).Nonempty) (hv : ∀ j, U j ⊆ Ω)
    (hh : ∀ j, IsSelfAdjoint (H j)) (hc : LocalCommute univ U H) :
    ∃ (T : Finset (Finset ι × ℝ)) (P : Finset ι × ℝ → E →L[ℂ] E)
      (p : Finset ι × ℝ → ℝ) (c d : Finset (Finset ι × ℝ) → ℝ),
      Represents Ω k (NormedSpace.exp ℝ ((1 / (128 * k)) • ∑ j, H j)) T Prod.fst P p c d ∧
      ∀ j ∈ T, ∀ Y : E →L[ℂ] E, (∀ l, U l ⊆ j.1 → Commute Y (H l)) → Commute Y (P j) := by
  let A := activity U H k
  have ha : ∀ W, IsSelfAdjoint (A W) := activity_selfAdjoint hh hne k
  choose L hl using fun W => spectral_of_selfAdjoint (ha W)
  have hsmall := hload.activity_small (supports Ω) (fun W hw => (mem_supports.mp hw).2)
  have hr := represents_opSum hsmall (hc.activity (supports Ω) k) ha hl
  rw [← exp_eq_opSum hne hc k hv] at hr
  exact ⟨_, _, _, _, _, hr, fun j _ Y hy =>
    commute_spectralOperator A L j (commute_activity hy k)⟩

end Main
end Battery.Positive

end

/-!
# Finite Gram realization of the nested intervals

The cells of a finite partition at the distinct endpoints suffice.  The coordinate
of the normalized indicator of [0,t] at a cell ending at x is the square root of
the cell length divided by the square root of t, or zero if x exceeds t.
-/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace Battery.Positive

def intervalEntry (L : Finset ℝ) (t x : ℝ) : ℝ :=
  if x ≤ t then Real.sqrt (gap L x) / Real.sqrt t else 0

theorem interval_dot {L : Finset ℝ} {t s : ℝ} (hL : ∀ x ∈ L, 0 < x)
    (ht : t ∈ L) (hle : t ≤ s) :
    (∑ x ∈ L, intervalEntry L t x * intervalEntry L s x) = Real.sqrt (t / s) := by
  calc
    _ = ∑ x ∈ L, if x ≤ t then gap L x / (Real.sqrt t * Real.sqrt s) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      by_cases h : x ≤ t
      · rw [intervalEntry, intervalEntry, if_pos h, if_pos (h.trans hle), if_pos h,
          div_mul_div_comm, ← sq, Real.sq_sqrt (gap_pos (hL x hx)).le]
      · rw [intervalEntry, if_neg h, if_neg h, zero_mul]
    _ = (∑ x ∈ L with x ≤ t, gap L x) / (Real.sqrt t * Real.sqrt s) := by
      rw [← sum_filter, div_eq_mul_inv (∑ x ∈ L with x ≤ t, gap L x), sum_mul]
      exact sum_congr rfl fun _ _ => div_eq_mul_inv _ _
    _ = _ := by
      rw [sum_gap ht, div_mul_eq_div_div, Real.div_sqrt, Real.sqrt_div (hL t ht).le]

def intervalVector (L : Finset ℝ) (t : ℝ) : EuclideanSpace ℂ L :=
  fun x => (intervalEntry L t x : ℂ)

theorem interval_inner {L : Finset ℝ} {t s : ℝ} (hL : ∀ x ∈ L, 0 < x)
    (ht : t ∈ L) (hle : t ≤ s) :
    ⟪intervalVector L t, intervalVector L s⟫_ℂ = (Real.sqrt (t / s) : ℂ) := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ x : ↥L, ((intervalEntry L t x.val * intervalEntry L s x.val : ℝ) : ℂ) := by
      refine Finset.sum_congr (M := ℂ) rfl fun x _ => ?_
      change ⟪(intervalEntry L t x.val : ℂ), (intervalEntry L s x.val : ℂ)⟫_ℂ = _
      rw [RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]
    _ = ∑ x ∈ L, ((intervalEntry L t x * intervalEntry L s x : ℝ) : ℂ) :=
      Finset.sum_coe_sort L (fun x => ((intervalEntry L t x * intervalEntry L s x : ℝ) : ℂ))
    _ = _ := by rw [← Complex.ofReal_sum, interval_dot hL ht hle]

theorem norm_intervalVector {L : Finset ℝ} {t : ℝ} (hL : ∀ x ∈ L, 0 < x)
    (ht : t ∈ L) : ‖intervalVector L t‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), interval_inner hL ht le_rfl,
    div_self (hL t ht).ne', Real.sqrt_one]
  simp

/-- Finite-dimensional unit vectors for all the prescribed packings. -/
theorem nested_vectors {J : Type*} (D : Finset (Finset J)) {d : Finset J → ℝ}
    (hd : ∀ M ∈ D, 0 < d M) (ha : Antitone d) :
    ∃ v : Finset J → EuclideanSpace ℂ (D.image d),
      (∀ M ∈ D, ‖v M‖ = 1) ∧
      ∀ M ∈ D, ∀ N ⊆ M, ⟪v M, v N⟫_ℂ = (Real.sqrt (d M / d N) : ℂ) := by
  have hL : ∀ x ∈ D.image d, 0 < x := by
    intro x hx
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hx
    exact hd M hm
  exact ⟨fun M => intervalVector (D.image d) (d M),
    fun M hm => norm_intervalVector hL (mem_image_of_mem _ hm),
    fun M hm N hn => interval_inner hL (mem_image_of_mem _ hm) (ha hn)⟩

end Battery.Positive

end

/-!
# Restriction to a finite label type and consequences for compression

The ambient set of possible spectral levels may be infinite.  Only a finite
set T of labels occurs.  Reindexing by its subtype gives genuinely finite
registers.  The coefficient identity and absorption law hold on subpackings.
-/

noncomputable section
open Finset
open scoped Classical Function
namespace Battery.Positive

variable {ι J K R : Type*} [DecidableEq ι] {T : Finset J} {U : J → Finset ι}
  {Ω : Finset ι} {M N : Finset J}

/-- Each label hitting Y in one packing requires a distinct site of Y. -/
theorem packing_hits_le (hm : M ∈ packings T U Ω) (Y : Finset ι) :
    (M.filter fun j => ¬Disjoint (U j) Y).card ≤ Y.card := by
  let D := M.filter fun j => ¬Disjoint (U j) Y
  have hex : ∀ j : D, ∃ i : Y, i.val ∈ U j.val := by
    intro j
    obtain ⟨i, hi, hy⟩ := not_disjoint_iff.mp (mem_filter.mp j.property).2
    exact ⟨⟨i, hy⟩, hi⟩
  choose f hf using hex
  refine card_le_card_of_injective (f := f) ?_
  intro j l he
  have hd := (mem_packings.mp hm).2.2
  apply Subtype.ext
  apply hd.elim (mem_filter.mp j.property).1 (mem_filter.mp l.property).1
  exact not_disjoint_iff.mpr ⟨(f j).val, hf j, he.symm ▸ hf l⟩

theorem subpacking (hm : M ∈ packings T U Ω) (hn : N ⊆ M) :
    N ∈ packings T U Ω := by
  obtain ⟨hs, hf, hd⟩ := mem_packings.mp hm
  exact mem_packings.mpr ⟨hn.trans hs, fun j hj => hf j (hn hj),
    fun _ hj _ hl hne => hd (hn hj) (hn hl) hne⟩

/-- The inclusion of the actual finite labels into the ambient label type. -/
def incl (T : Finset J) : T ↪ J := Function.Embedding.subtype _

theorem map_incl_subset (M : Finset T) : M.map (incl T) ⊆ T :=
  fun _ hj => property_of_mem_map_subtype M hj

theorem map_incl_packing {D : Finset T} :
    D.map (incl T) ∈ packings T U Ω ↔
      D ∈ packings univ (fun j : T => U j.val) Ω := by
  rw [mem_packings, mem_packings]
  constructor
  · rintro ⟨_, hv, hd⟩
    exact ⟨subset_univ _, fun j hj => hv _ (mem_map_of_mem (incl T) hj),
      fun j hj l hl he => hd (mem_map_of_mem (incl T) hj) (mem_map_of_mem (incl T) hl)
        ((incl T).injective.ne he)⟩
  · rintro ⟨_, hv, hd⟩
    refine ⟨map_incl_subset D, ?_, ?_⟩
    · intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      exact hv x hx
    · intro j hj l hl he
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hl
      exact hd hx hy (fun h => he (congrArg (incl T) h))

theorem opProd_map [Ring R] (e : K ↪ J) (P : J → R) (D : Finset K)
    (hc : (↑(D.map e) : Set J).Pairwise (Commute on P)) :
    opProd (fun j => P (e j)) D = opProd P (D.map e) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    have hc' : (↑(insert j D) : Set K).Pairwise (Commute on (fun j => P (e j))) :=
      fun x hx y hy he => hc (mem_map_of_mem e hx) (mem_map_of_mem e hy) (e.injective.ne he)
    rw [map_insert] at hc ⊢
    have hnj : e j ∉ D.map e := by simpa using hj
    rw [opProd_insert hj hc', opProd_insert hnj hc,
      ih (hc.mono fun _ h => mem_insert_of_mem h)]

variable [Ring R] [StarRing R] [Algebra ℝ R] {k : ℝ} {R₀ : R} {P : J → R}
  {p : J → ℝ} {c d : Finset J → ℝ}

/-- A representation over an explicit finite set can be used over a finite type. -/
theorem Represents.finite (h : Represents Ω k R₀ T U P p c d) :
    Represents Ω k R₀ (univ : Finset T) (fun j => U j.val) (fun j => P j.val)
      (fun j => p j.val) (fun M => c (M.map (incl T))) (fun M => d (M.map (incl T))) := by
  refine ⟨fun j _ => h.fits j.val j.property,
    fun j _ l _ hd => h.commutes _ j.property _ l.property hd,
    fun j _ => h.selfAdjoint _ j.property, fun j _ => h.idempotent _ j.property,
    fun j _ => h.label_pos _ j.property, ?_,
    fun M _ => h.coefficient_pos _ (map_incl_subset M), fun M => h.length_pos _,
    fun _ _ hn => h.decreasing (map_subset_map.mpr hn), ?_, ?_⟩
  · intro i
    rw [sum_filter, sum_coe_sort T (fun j => if i ∈ U j then p j else 0), ← sum_filter]
    exact h.site i
  · intro M _
    rw [h.ratio _ (map_incl_subset M), prod_map]
    rfl
  · rw [h.expansion]
    symm
    refine sum_bij (fun M _ => M.map (incl T)) ?_ ?_ ?_ ?_
    · exact fun M hM => map_incl_packing.mpr hM
    · exact fun _ _ _ _ he => map_injective _ he
    · intro M hM
      have he : (M.subtype (· ∈ T)).map (incl T) = M :=
        subtype_map_of_mem (fun _ hm => (mem_packings.mp hM).1 hm)
      refine ⟨_, map_incl_packing.mp ?_, he⟩
      rwa [he]
    · intro M hM
      have he := opProd_map (incl T) P M (h.commutes.on_packing (map_incl_packing.mpr hM))
      exact congrArg (fun X => c (M.map (incl T)) • X) he

theorem Represents.absorption (h : Represents Ω k R₀ T U P p c d)
    (hm : M ∈ packings T U Ω) (hn : N ⊆ M) {Y : R} (hy : ∀ j ∈ N, Commute Y (P j)) :
    opProd P M * Y * opProd P N = opProd P M * Y := by
  have hc := commute_opProd (h.commutes.on_packing (subpacking hm hn)) hy
  have hi : ∀ j ∈ M, P j * P j = P j :=
    fun j hj => h.idempotent j ((mem_packings.mp hm).1 hj)
  rw [mul_assoc, hc.eq, ← mul_assoc, opProd_absorb (h.commutes.on_packing hm) hi hn]

theorem Represents.factor (h : Represents Ω k R₀ T U P p c d) (hm : M ⊆ T) :
    d M * ∏ j ∈ M, p j = c M := by
  have hp : 0 < ∏ j ∈ M, p j := prod_pos fun j hj => h.label_pos _ (hm hj)
  exact (eq_div_iff hp.ne').mp (h.ratio _ hm)

/-- Coefficient of a surviving pair after taking the nested-vector inner product. -/
theorem Represents.coefficient_identity [DecidableEq J] (h : Represents Ω k R₀ T U P p c d)
    (hm : M ⊆ T) (hn : N ⊆ M) :
    Real.sqrt (c M * c N) * Real.sqrt (d M / d N) *
      (∏ j ∈ M \ N, Real.sqrt (p j)) = c M := by
  have hm' := h.coefficient_pos _ hm
  have hn' := h.coefficient_pos _ (hn.trans hm)
  have hd := h.length_pos N
  have hh : 0 ≤ ∏ j ∈ M \ N, Real.sqrt (p j) :=
    prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hprod : (∏ j ∈ M \ N, Real.sqrt (p j)) ^ 2 = ∏ j ∈ M \ N, p j := by
    rw [← prod_pow]
    exact prod_congr rfl fun j hj =>
      Real.sq_sqrt (h.label_pos _ (hm (mem_sdiff.mp hj).1)).le
  apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh)
    hm'.le).mp
  rw [mul_pow, mul_pow, hprod, Real.sq_sqrt (mul_pos hm' hn').le,
    Real.sq_sqrt (div_pos (h.length_pos _) hd).le, ← h.factor hm,
    ← h.factor (hn.trans hm), ← prod_sdiff hn]
  field_simp
  ring

end Battery.Positive

end

/-!
# Arbitrary normalization, scalar terms and both signs of imaginary time

An upper bound g for the supplied site load suffices.  Empty-support scalar
terms are factored out explicitly and rescale all coefficients and lengths.
-/

noncomputable section
open Finset
open scoped Classical
namespace Battery.Positive

variable {ι J R : Type*} [DecidableEq ι] {T : Finset J} {U : J → Finset ι}
  {Ω : Finset ι} {k g r : ℝ}

theorem Represents.scale [Ring R] [StarRing R] [Algebra ℝ R]
    {R₀ : R} {P : J → R} {p : J → ℝ} {c d : Finset J → ℝ}
    (h : Represents Ω k R₀ T U P p c d) {x : ℝ} (hx : 0 < x) :
    Represents Ω k (x • R₀) T U P p (fun M => x * c M) (fun M => x * d M) := by
  refine ⟨h.fits, h.commutes, h.selfAdjoint, h.idempotent, h.label_pos, h.site,
    fun M hm => mul_pos hx (h.coefficient_pos M hm), fun M => mul_pos hx (h.length_pos M),
    fun _ _ hm => mul_le_mul_of_nonneg_left (h.decreasing hm) hx.le, ?_, ?_⟩
  · intro M hm
    rw [h.ratio M hm, mul_div_assoc]
  · rw [h.expansion, Finset.smul_sum]
    exact sum_congr rfl fun M _ => (mul_smul _ _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E]
  [Fintype J] [DecidableEq J] {H : J → E →L[ℂ] E}

omit [DecidableEq ι] [FiniteDimensional ℂ E] [CompleteSpace E] [DecidableEq J] in
private theorem empty_sum_scalar
    (h0 : ∀ j, U j = ∅ → ∃ s : ℝ, H j = s • (1 : E →L[ℂ] E)) :
    ∃ s : ℝ, (∑ j with ¬(U j).Nonempty, H j) = s • (1 : E →L[ℂ] E) := by
  refine sum_induction H (fun X => ∃ s : ℝ, X = s • (1 : E →L[ℂ] E)) ?_ ?_ ?_
  · rintro X Y ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, (add_smul _ _ _).symm⟩
  · exact ⟨0, (zero_smul _ _).symm⟩
  · exact fun j hj => h0 j (not_nonempty_iff_eq_empty.mp (mem_filter.mp hj).2)

omit [FiniteDimensional ℂ E] [CompleteSpace E] [DecidableEq J] in
private theorem remove_empty_site (U : J → Finset ι) (H : J → E →L[ℂ] E) (i : ι) :
    (∑ j : ↥(univ.filter fun j => (U j).Nonempty) with i ∈ U j.val, ‖H j.val‖) =
      ∑ j with i ∈ U j, ‖H j‖ := by
  rw [sum_filter, sum_coe_sort _ (fun j => if i ∈ U j then ‖H j‖ else 0), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun hj => ⟨⟨i, hj⟩, hj⟩⟩

/-- Positive representation on the whole real interval |r| ≤ 1/(128kg),
including negative r.  No adjustment of the supplied support sizes is used. -/
theorem positive_representation_at_time (hk : 1 ≤ k) (hg : 0 < g)
    (hr : |r| ≤ 1 / (128 * k * g))
    (hcard : ∀ j, ((U j).card : ℝ) ≤ k)
    (hsite : ∀ i, (∑ j with i ∈ U j, ‖H j‖) ≤ g)
    (h0 : ∀ j, U j = ∅ → ∃ s : ℝ, H j = s • (1 : E →L[ℂ] E))
    (hv : ∀ j, U j ⊆ Ω) (hh : ∀ j, IsSelfAdjoint (H j)) (hc : LocalCommute univ U H) :
    ∃ (T : Finset (Finset ι × ℝ)) (P : Finset ι × ℝ → E →L[ℂ] E)
      (p : Finset ι × ℝ → ℝ) (c d : Finset (Finset ι × ℝ) → ℝ),
      Represents Ω k (NormedSpace.exp ℝ (r • ∑ j, H j)) T Prod.fst P p c d ∧
      ∀ j ∈ T, ∀ Y : E →L[ℂ] E, (∀ l, U l ⊆ j.1 → Commute Y (H l)) → Commute Y (P j) := by
  let D := univ.filter fun j => (U j).Nonempty
  let q := 128 * k * r
  let U' := fun j : D => U j.val
  let H' := fun j : D => q • H j.val
  have hkp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hq : |q| * g ≤ 1 := by
    unfold q
    rw [abs_mul, abs_of_pos (show 0 < 128 * k by positivity)]
    have hb := (le_div_iff₀ (show 0 < 128 * k * g by positivity)).mp hr
    convert hb using 1
    ring
  have hnorm : LocalLoad U' (fun j => ‖H' j‖) k := by
    refine ⟨hk, fun j => hcard j.val, fun _ => norm_nonneg _, ?_⟩
    intro i
    have hb : ∀ j : D, ‖H' j‖ ≤ |q| * ‖H j.val‖ := by
      intro j
      refine (H' j).opNorm_le_bound (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun x => ?_
      change ‖q • H j.val x‖ ≤ |q| * ‖H j.val‖ * ‖x‖
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((H j.val).le_opNorm x) (abs_nonneg _)
    calc
      _ ≤ ∑ j : D with i ∈ U j.val, |q| * ‖H j.val‖ := sum_le_sum fun j _ => hb j
      _ ≤ 1 := by
        rw [← mul_sum, remove_empty_site U H i]
        exact (mul_le_mul_of_nonneg_left (hsite i) (abs_nonneg _)).trans hq
  have hne : ∀ j : D, (U' j).Nonempty := fun j => (mem_filter.mp j.property).2
  have hh' : ∀ j : D, IsSelfAdjoint (H' j) := by
    intro j
    simp only [H', isSelfAdjoint_iff, star_smul, star_trivial, (hh j.val).star_eq]
  have hc' : LocalCommute univ U' H' := fun j _ l _ hd =>
    ((hc j.val (mem_univ _) l.val (mem_univ _) hd).smul_left q).smul_right q
  obtain ⟨T, P, p, c, d, hrep, hsupport⟩ :=
    positive_representation hnorm hne (fun j => hv j.val) hh' hc'
  obtain ⟨s, hs⟩ := empty_sum_scalar h0
  have hsc : NormedSpace.exp ℝ ((r * s) • (1 : E →L[ℂ] E)) =
      NormedSpace.exp ℝ (r * s) • (1 : E →L[ℂ] E) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := E →L[ℂ] E) (𝕂 := ℝ) (r * s)).symm
  have hpos : 0 < NormedSpace.exp ℝ (r * s) := by
    rw [← add_halves (r * s), NormedSpace.exp_add, ← sq]
    exact sq_pos_of_ne_zero (NormedSpace.isUnit_exp ℝ _).ne_zero
  have hscale : (1 / (128 * k)) * q = r := by
    unfold q
    field_simp
  have he : NormedSpace.exp ℝ (r • ∑ j, H j) =
      NormedSpace.exp ℝ (r * s) • NormedSpace.exp ℝ ((1 / (128 * k)) • ∑ j : D, H' j) := by
    have hsum : (∑ j : D, H' j) = q • ∑ j ∈ D, H j := by
      unfold H'
      rw [← Finset.smul_sum, sum_coe_sort D H]
    rw [hsum, smul_smul, hscale, ← sum_filter_add_sum_filter_not univ
      (fun j => (U j).Nonempty) H, hs, smul_add, smul_smul,
      NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _), hsc,
      mul_smul_comm, mul_one]
  rw [he]
  exact ⟨T, P, p, _, _, hrep.scale hpos,
    fun j hj Y hy => hsupport j hj Y fun l hl => (hy l.val hl).smul_right q⟩

end Battery.Positive

end

/-! Closed finite checks for both maximal overlap and disjoint labels. -/
namespace Battery.Positive.Examples
open Finset
open scoped Classical

def overlap (_ : Bool) : Finset Unit := {()}

def separate (j : Bool) : Finset Bool := {j}

theorem Z_two_overlapping :
    Z univ overlap (fun _ => 1 / 100) {()} = 49 / 50 := by
  have hne : ∀ j ∈ (univ : Finset Bool), (overlap j).Nonempty :=
    fun j _ => singleton_nonempty _
  have ht : through univ overlap {()} () = univ := by ext j; simp [through, overlap]
  rw [Z_recurrence _ _ _ _ (), ht]
  simp only [overlap, erase_singleton, Fintype.sum_bool, sdiff_self]
  change Z univ overlap (fun _ => 1 / 100) ∅ -
    (1 / 100 * Z univ overlap (fun _ => 1 / 100) ∅ +
      1 / 100 * Z univ overlap (fun _ => 1 / 100) ∅) = _
  rw [Z_empty _ hne]
  norm_num

theorem Z_two_disjoint :
    Z univ separate (fun _ => 1 / 100) univ = (99 / 100) ^ 2 := by
  have hne : ∀ j ∈ (univ : Finset Bool), (separate j).Nonempty :=
    fun j _ => singleton_nonempty _
  have h₀ : through univ separate univ false = {false} := by
    ext j
    simp [through, separate, eq_comm]
  have h₁ : through univ separate {true} true = {true} := by
    ext j
    cases j <;> simp [through, separate]
  have he : (univ : Finset Bool).erase false = {true} := by ext j; cases j <;> simp
  have hd₀ : (univ : Finset Bool) \ separate false = {true} := by
    rw [separate, sdiff_singleton_eq_erase, he]
  have hd₁ : ({true} : Finset Bool) \ separate true = ∅ := by simp [separate]
  rw [Z_recurrence _ _ _ _ false, h₀, sum_singleton, he, hd₀,
    Z_recurrence _ _ _ {true} true, h₁, sum_singleton, hd₁, erase_singleton, Z_empty _ hne]
  norm_num

noncomputable def cancelling (j : Bool) : ℂ →L[ℂ] ℂ :=
  if j then 1 else -1

/-- Opposite unit interactions on the same site have total local load two,
while their exponential at the allowed endpoint is exactly the identity. -/
theorem cancelling_representation :
    ∃ (T : Finset (Finset Unit × ℝ)) (P : Finset Unit × ℝ → ℂ →L[ℂ] ℂ)
      (p : Finset Unit × ℝ → ℝ) (c d : Finset (Finset Unit × ℝ) → ℝ),
      Represents {()} 1 (1 : ℂ →L[ℂ] ℂ) T Prod.fst P p c d := by
  have hcard : ∀ j, ((overlap j).card : ℝ) ≤ 1 := fun j => by simp [overlap]
  have hsite : ∀ i, (∑ j with i ∈ overlap j, ‖cancelling j‖) ≤ 2 := by
    intro i
    cases i
    norm_num [overlap, Fintype.sum_bool, cancelling]
  have h0 : ∀ j, overlap j = ∅ → ∃ s : ℝ, cancelling j = s • (1 : ℂ →L[ℂ] ℂ) := by
    intro j hj
    exact ((singleton_nonempty ()).ne_empty hj).elim
  have hv : ∀ j, overlap j ⊆ {()} := fun j => Subset.refl _
  have hh : ∀ j, IsSelfAdjoint (cancelling j) := by
    intro j
    cases j
    · exact IsSelfAdjoint.neg (R := ℂ →L[ℂ] ℂ) (x := 1) (IsSelfAdjoint.one _)
    · exact IsSelfAdjoint.one (ℂ →L[ℂ] ℂ)
  have hc : LocalCommute univ overlap cancelling := by
    intro j _ l _ hd
    exact (disjoint_left.mp hd (mem_singleton_self ()) (mem_singleton_self ())).elim
  obtain ⟨T, P, p, c, d, hr, -⟩ :=
    positive_representation_at_time (k := 1) (g := 2) (r := 1 / 256)
      le_rfl (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num) hcard hsite h0 hv hh hc
  have hz : ∑ j, cancelling j = 0 := by simp [Fintype.sum_bool, cancelling]
  rw [hz, smul_zero, NormedSpace.exp_zero] at hr
  exact ⟨T, P, p, c, d, hr⟩

end Battery.Positive.Examples
