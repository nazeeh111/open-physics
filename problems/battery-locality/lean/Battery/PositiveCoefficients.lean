import Battery.PositiveBounds

/-!
# Coefficients of the positive representation

Labels may be a refinement of the family of scalar activities.  The support map for
labels need not be injective.  The monotonicity argument even allows intersecting supports.
-/

noncomputable section
open Finset
namespace Battery.Positive

variable {ι I J : Type*} [DecidableEq ι]

/-- The inflated weight of one projection. -/
def p (U : J → Finset ι) (b : J → ℝ) (k : ℝ) (j : J) : ℝ := b j * weight k (U j)

/-- Scalar coefficient after the negative activities have been summed out. -/
def c (S : Finset I) (A : I → Finset ι) (a : I → ℝ) (V : Finset ι)
    (U : J → Finset ι) (b : J → ℝ) (M : Finset J) : ℝ :=
  Z S A a (V \ M.biUnion U) * ∏ j ∈ M, b j

/-- The lengths of nested intervals.  The cancellation of the label coefficients
is justified by d_eq_div below. -/
def d (S : Finset I) (A : I → Finset ι) (a : I → ℝ) (V : Finset ι)
    (U : J → Finset ι) (k : ℝ) (M : Finset J) : ℝ :=
  Z S A a (V \ M.biUnion U) / ∏ j ∈ M, weight k (U j)

variable {S : Finset I} {A : I → Finset ι} {a : I → ℝ} {V : Finset ι}
  {U : J → Finset ι} {b : J → ℝ} {k : ℝ} {M N : Finset J}

omit [DecidableEq ι] in
theorem p_pos (U : J → Finset ι) (k : ℝ) {j : J} (hb : 0 < b j) :
    0 < p U b k j := mul_pos hb (weight_pos _ _)

omit [DecidableEq ι] in
theorem prod_weight_pos (U : J → Finset ι) (k : ℝ) (M : Finset J) :
    0 < ∏ j ∈ M, weight k (U j) := prod_pos fun _ _ => weight_pos _ _

theorem d_mul_prod_p (S : Finset I) (A : I → Finset ι) (a : I → ℝ) (V : Finset ι)
    (U : J → Finset ι) (b : J → ℝ) (k : ℝ) (M : Finset J) :
    d S A a V U k M * ∏ j ∈ M, p U b k j = c S A a V U b M := by
  unfold d c p
  rw [prod_mul_distrib, mul_comm (∏ j ∈ M, b j), ← mul_assoc,
    div_mul_cancel₀ _ (prod_weight_pos U k M).ne']

theorem d_eq_div (S : Finset I) (A : I → Finset ι) (a : I → ℝ) (V : Finset ι)
    (U : J → Finset ι) (k : ℝ) (hb : ∀ j ∈ M, 0 < b j) :
    d S A a V U k M = c S A a V U b M / ∏ j ∈ M, p U b k j := by
  have hp := prod_pos (s := M) fun j hj => p_pos U k (hb j hj)
  rw [eq_div_iff hp.ne', d_mul_prod_p]

variable [DecidableEq I]

theorem Small.c_pos (h : Small S A a k) (V : Finset ι) (U : J → Finset ι)
    (hb : ∀ j ∈ M, 0 < b j) : 0 < c S A a V U b M :=
  mul_pos (h.positive _) (prod_pos hb)

theorem Small.d_pos (h : Small S A a k) (V : Finset ι) (U : J → Finset ι)
    (M : Finset J) : 0 < d S A a V U k M :=
  div_pos (h.positive _) (prod_weight_pos _ _ _)

/-- Resolving each scalar activity into labels of total mass at most twice that
activity gives the required site bound on the inflated label weights. -/
theorem Small.p_site (h : Small S A a k) (T : Finset J) (π : J → I)
    (hπ : ∀ j ∈ T, π j ∈ S) (hs : ∀ j ∈ T, U j = A (π j))
    (hmass : ∀ t ∈ S, (∑ j ∈ T with π j = t, b j) ≤ 2 * a t) (i : ι) :
    (∑ j ∈ T with i ∈ U j, p U b k j) ≤ 1 / (4 * k) := by
  have hmap : ∀ j ∈ T.filter (fun j => i ∈ U j), π j ∈ S.filter (fun t => i ∈ A t) := by
    intro j hj
    obtain ⟨hjt, hji⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hπ j hjt, (hs j hjt) ▸ hji⟩
  rw [← sum_fiberwise_of_maps_to hmap (p U b k)]
  calc
    _ ≤ ∑ t ∈ S with i ∈ A t, 2 * (a t * weight k (A t)) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hts, hit⟩ := mem_filter.mp ht
      rw [← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hmass t hts) (weight_pos _ _).le)
      rw [sum_mul]
      apply le_of_eq
      refine sum_congr ?_ ?_
      · ext j
        simp only [mem_filter]
        exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' =>
          ⟨⟨h'.1, by rw [hs j h'.1, h'.2]; exact hit⟩, h'.2⟩⟩
      · intro j hj
        obtain ⟨hjt, heq⟩ := mem_filter.mp hj
        rw [p, hs j hjt, heq]
    _ = 2 * ∑ t ∈ S with i ∈ A t, a t * weight k (A t) := (mul_sum _ _ _).symm
    _ ≤ 2 * (1 / (8 * k)) := mul_le_mul_of_nonneg_left (h.site i) (by norm_num)
    _ = _ := by ring

variable [DecidableEq J]

theorem Small.d_insert (h : Small S A a k) (V : Finset ι) (U : J → Finset ι)
    {j : J} (hj : j ∉ M) :
    d S A a V U k (insert j M) ≤ d S A a V U k M := by
  unfold d
  rw [biUnion_insert, union_comm, sdiff_union_distrib, ← Finset.sdiff_sdiff_left', prod_insert hj,
    div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (weight_pos _ _)).mpr (by rw [mul_comm]; exact h.deletion _ _))
    (prod_weight_pos _ _ _).le

/-- Monotonicity for all nested label sets, in particular all nested packings. -/
theorem Small.d_antitone (h : Small S A a k) (V : Finset ι) (U : J → Finset ι) :
    Antitone (d S A a V U k) := by
  intro N M hNM
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases he : M ⊆ N
    · rw [Subset.antisymm he hNM]
    obtain ⟨j, hj, hjN⟩ := ssubset_iff_of_subset hNM |>.mp ⟨hNM, he⟩
    have hs := h.d_insert V U (not_mem_erase j M)
    rw [insert_erase hj] at hs
    exact hs.trans (ih _ (erase_ssubset hj) (subset_erase.mpr ⟨hNM, hjN⟩))

end Battery.Positive
