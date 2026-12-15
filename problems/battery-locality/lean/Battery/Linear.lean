import Battery.BandCutoff
import Battery.Weighted

/-!
# The commuting and elementary linear comparisons

The spectral cutoff estimate is the energy-band principle of Gyhm,
Šafránek and Rosa. Here its finite sign-average proof is followed by a
weighted disjoint-family reduction. The latter gives the coefficient 2k
without any auxiliary dimension factor.
-/

noncomputable section
open Finset
namespace Battery

variable {E ι J β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E] [DecidableEq ι] [Fintype β]
local notation "Op" => (E →L[ℂ] E)

/-- Only the battery summands need to commute. The charging terms can be arbitrary. -/
theorem commuting_bound (U : J → Finset ι) (S : Finset J) (H : J → Op)
    (Y : β → Finset ι) (C : β → Op) {q g : ℝ} (hq : 0 < q) (hg : 0 < g)
    (hy : ∀ i, ((Y i).card : ℝ) ≤ q) (hh : ∀ j, IsSelfAdjoint (H j))
    (hc : ∀ j ∈ S, ∀ l ∈ S, Commute (H j) (H l))
    (hl : ∀ i j, Disjoint (Y i) (U j) → Commute (H j) (C i))
    (hs : ∀ a, (∑ j ∈ S with a ∈ U j, ‖H j‖) ≤ g) :
    let B := ∑ j ∈ S, H j
    let X := ∑ i, C i
    ‖B * X - X * B‖ ≤ 2 * q * g * ‖X‖ := by
  intro B X
  have hB : IsSelfAdjoint B := by
    rw [isSelfAdjoint_iff, show B = ∑ j ∈ S, H j from rfl, star_sum]
    exact sum_congr rfl fun j _ => (hh j).star_eq
  let R := B + ‖B‖ • (1 : Op)
  obtain ⟨L, hd⟩ := Positive.spectral_of_selfAdjoint hB
  have hR : Band.Levels R L := by
    refine ⟨?_, hd.separates⟩
    simp only [R, isSelfAdjoint_iff, star_add, star_smul, star_trivial, star_one, hB.star_eq]
  have hmask : ∀ x ∈ L, ∀ y ∈ L, 2 * q * g < |x - y| →
      Positive.spectralPoint R L x * X * Positive.spectralPoint R L y = 0 := by
    intro x _ y _ hxy
    unfold X
    rw [mul_sum, sum_mul]
    refine sum_eq_zero fun i _ => ?_
    let K := ∑ j ∈ S with ¬ Disjoint (Y i) (U j), H j
    have hk : 2 * ‖K‖ ≤ 2 * q * g := by
      have h₁ : ‖K‖ ≤ q * g :=
        (norm_sum_le _ _).trans
          ((Greedy.incidence U S (fun j => ‖H j‖) (fun _ _ => norm_nonneg _) hs (Y i)).trans
            (mul_le_mul_of_nonneg_right (hy i) hg.le))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
    have hb : Commute K B := by
      refine Commute.sum_left _ _ _ fun j hj => Commute.sum_right _ _ _ fun l hl' => ?_
      exact hc j (mem_filter.mp hj).1 l hl'
    have hcomm : Commute K R := hb.add_right ((Commute.one_right _).smul_right _)
    have he : B - K = ∑ j ∈ S with Disjoint (Y i) (U j), H j :=
      sub_eq_iff_eq_add.mpr (sum_filter_add_sum_filter_not S (fun j => Disjoint (Y i) (U j)) H).symm
    have hrest : Commute (R - K) (C i) := by
      rw [show R - K = (B - K) + ‖B‖ • (1 : Op) from add_sub_right_comm _ _ _, he]
      exact (Commute.sum_left _ _ _ fun j hj =>
        hl i j (mem_filter.mp hj).2).add_left ((Commute.one_left _).smul_left _)
    exact hR.cutoff hk hcomm hrest hxy
  have h := hR.norm_bound X (by positivity : 0 < 2 * q * g) hmask
  simpa only [R, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    add_sub_add_right_eq_sub] using h

/-- Transfer a disjoint-family estimate to the whole battery with any certified
factor for the underlying weighted packing problem. -/
theorem transfer [Fintype J] (U : J → Finset ι) (H : J → Op)
    (Y : β → Finset ι) (C : β → Op) {k q g : ℝ} (hq : 0 < q) (hg : 0 < g)
    (hy : ∀ i, ((Y i).card : ℝ) ≤ q)
    (hh : ∀ j, IsSelfAdjoint (H j)) (hc : Positive.LocalCommute univ U H)
    (hl : ∀ i j, Disjoint (Y i) (U j) → Commute (H j) (C i))
    (hs : ∀ a, (∑ j with a ∈ U j, ‖H j‖) ≤ g)
    (htransfer : ∀ (T : J → Op) (c : ℝ), 0 ≤ c →
      (∀ M : Finset J, (M : Set J).PairwiseDisjoint U → ‖∑ j ∈ M, T j‖ ≤ c) →
      ∀ S : Finset J, (∀ j ∈ S, (U j).Nonempty) →
      ∀ w : J → ℝ, (∀ j ∈ S, 0 ≤ w j) →
      (∀ a, (∑ j ∈ S with a ∈ U j, w j) ≤ g) →
      ‖∑ j ∈ S, w j • T j‖ ≤ k * g * c) :
    let B := ∑ j, H j
    let X := ∑ i, C i
    ‖B * X - X * B‖ ≤ 2 * k * (q * g * ‖X‖) := by
  intro B X
  let w := fun j => ‖H j‖
  let A := fun j => (w j)⁻¹ • H j
  let T := fun j => A j * X - X * A j
  have hn : ∀ j, ‖A j‖ ≤ 1 := by
    intro j
    by_cases he : H j = 0
    · simp [A, he]
    · have hp : 0 < w j := norm_pos_iff.mpr he
      unfold A
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul,
        RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp)]
      exact (inv_mul_cancel₀ hp.ne').le
  have ha : ∀ j, IsSelfAdjoint (A j) := by
    intro j
    simp only [A, isSelfAdjoint_iff, star_smul, star_trivial, (hh j).star_eq]
  have hmatch : ∀ M : Finset J, (M : Set J).PairwiseDisjoint U →
      ‖∑ j ∈ M, T j‖ ≤ 2 * q * ‖X‖ := by
    intro M hm
    have hp : ∀ j ∈ M, ∀ l ∈ M, Commute (A j) (A l) := by
      intro j hj l hL
      by_cases h : j = l
      · rw [h]
      · exact ((hc j (mem_univ _) l (mem_univ _) (hm hj hL h)).smul_left _).smul_right _
    have hb := commuting_bound U M A Y C hq zero_lt_one hy ha hp
      (fun i j hi => (hl i j hi).smul_left _) (Greedy.unit_load U (fun j => ‖A j‖) hn hm)
    unfold T
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
    simpa only [mul_one] using hb
  let S := univ.filter fun j => (U j).Nonempty
  have hload : ∀ a, (∑ j ∈ S with a ∈ U j, w j) ≤ g := by
    intro a
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)).trans (hs a)
    exact filter_subset_filter _ (subset_univ S)
  have hest := htransfer T (2 * q * ‖X‖) (by positivity) hmatch S
    (fun _ h => (mem_filter.mp h).2) w (fun _ _ => norm_nonneg _) hload
  have he : (∑ j ∈ S, w j • T j) = B * X - X * B := by
    unfold B
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    refine Eq.trans ?_ (sum_subset (subset_univ S) ?_)
    · refine sum_congr rfl fun j _ => ?_
      have heq : w j • A j = H j := by
        by_cases h : H j = 0
        · simp [A, h]
        · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) (H j)
      unfold T
      rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, heq]
    · intro j _ hj
      have hem : U j = ∅ := not_nonempty_iff_eq_empty.mp fun hn' =>
        hj (mem_filter.mpr ⟨mem_univ _, hn'⟩)
      have hcomm : Commute (H j) X :=
        Commute.sum_right _ _ _ fun i _ => hl i j (by rw [hem]; exact disjoint_empty_right _)
      exact sub_eq_zero.mpr hcomm.eq
  rw [he] at hest
  exact hest.trans_eq (by ring)

/-- The comparison for a general battery uses a different maximal disjoint
family at each step, with a real weight charged to every surviving support. -/
theorem linear_bound [Fintype J] (U : J → Finset ι) (H : J → Op)
    (Y : β → Finset ι) (C : β → Op) {k q g : ℝ} (hk : 0 < k) (hq : 0 < q) (hg : 0 < g)
    (hu : ∀ j, ((U j).card : ℝ) ≤ k) (hy : ∀ i, ((Y i).card : ℝ) ≤ q)
    (hh : ∀ j, IsSelfAdjoint (H j)) (hc : Positive.LocalCommute univ U H)
    (hl : ∀ i j, Disjoint (Y i) (U j) → Commute (H j) (C i))
    (hs : ∀ a, (∑ j with a ∈ U j, ‖H j‖) ≤ g) :
    let B := ∑ j, H j
    let X := ∑ i, C i
    ‖B * X - X * B‖ ≤ 2 * k * (q * g * ‖X‖) := by
  refine transfer U H Y C hq hg hy hh hc hl hs ?_
  intro T b hpos hmatch S hne w hw hload
  have ho : ∀ j ∈ S, (∑ l ∈ S with ¬ Disjoint (U j) (U l), w l) ≤ k * g :=
    fun j _ => (Greedy.incidence U S w hw hload (U j)).trans
      (mul_le_mul_of_nonneg_right (hu j) hg.le)
  exact Greedy.weighted U T hpos hmatch S hne w hw (mul_pos hk hg).le ho

/-- Wang's refinement using the weighted fractional matching theorem. -/
theorem fractional_bound [Fintype ι] [Fintype J] (U : J → Finset ι) (H : J → Op)
    (Y : β → Finset ι) (C : β → Op) {k q g : ℝ} (hk : 1 ≤ k) (hq : 0 < q) (hg : 0 < g)
    (hu : ∀ j, ((U j).card : ℝ) ≤ k) (hy : ∀ i, ((Y i).card : ℝ) ≤ q)
    (hh : ∀ j, IsSelfAdjoint (H j)) (hc : Positive.LocalCommute univ U H)
    (hl : ∀ i j, Disjoint (Y i) (U j) → Commute (H j) (C i))
    (hs : ∀ a, (∑ j with a ∈ U j, ‖H j‖) ≤ g) :
    let B := ∑ j, H j
    let X := ∑ i, C i
    ‖B * X - X * B‖ ≤ 2 * Fractional.factor k * (q * g * ‖X‖) := by
  classical
  refine transfer U H Y C hq hg hy hh hc hl hs ?_
  intro T _ _ hmatch S hne w hw hload
  exact Fractional.weighted U hk hu T hmatch S hne w hw hg hload

end Battery
