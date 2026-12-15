import Battery.Moment

/-!
# Replacing site variables by one multiplier per intersecting label

Labels can overlap arbitrarily. Each meeting a support contributes exactly
one factor to that support, irrespective of the size of the intersection.
-/

namespace Battery.Moment

noncomputable section

variable {α β ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite site polynomial with arbitrary vector coefficients. -/
def siteSum (S : Finset β) (Y : β → Finset α) (C : β → E) (x : α → ℂ) : E :=
  ∑ b ∈ S, (∏ i ∈ Y b, x i) • C b

@[simp] theorem siteSum_one (S : Finset β) (Y : β → Finset α) (C : β → E) :
    siteSum S Y C (fun _ => 1) = ∑ b ∈ S, C b := by simp [siteSum]

/-- Differentiability of a finite product of scalar functions. -/
theorem diff_prod (A : Finset α) (g : α → ℂ → ℂ)
    (hg : ∀ i ∈ A, Differentiable ℂ (g i)) :
    Differentiable ℂ (fun z => ∏ i ∈ A, g i z) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (differentiable_const (𝕜 := ℂ) (E := ℂ) (1 : ℂ))
  | @insert i A hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).mul (ih fun a ha =>
      hg a (Finset.mem_insert_of_mem ha))

theorem siteSum_differentiable (S : Finset β) (Y : β → Finset α) (C : β → E)
    (x : ℂ → α → ℂ) (hx : ∀ i, Differentiable ℂ (fun z => x z i)) :
    Differentiable ℂ (fun z => siteSum S Y C (x z)) := by
  unfold siteSum
  apply Differentiable.sum
  intro b _
  exact (diff_prod (Y b) (fun i z => x z i) (fun i _ => hx i)).smul_const _

variable [DecidableEq α]

/-- Product over precisely the labels whose supports meet `A`. -/
def cover (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (A : Finset α) : ℂ :=
  ∏ j ∈ J, if Disjoint A (U j) then 1 else m j

theorem cover_eq_prod (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (A : Finset α) :
    cover J U m A = ∏ j ∈ J.filter (fun j => ¬ Disjoint A (U j)), m j := by
  simp [cover, Finset.prod_filter]

/-- Weighting a site by `z` exactly when label support `U` contains it. -/
def shift (U : Finset α) (x : α → ℂ) (z : ℂ) (i : α) : ℂ :=
  if i ∈ U then z * x i else x i

@[simp] theorem shift_one (U : Finset α) (x : α → ℂ) : shift U x 1 = x := by
  ext i
  simp [shift]

theorem prod_shift_zero (A U : Finset α) (x : α → ℂ) :
    (∏ i ∈ A, shift U x 0 i) = if Disjoint A U then ∏ i ∈ A, x i else 0 := by
  split_ifs with h
  · exact Finset.prod_congr rfl fun i hi => if_neg (Finset.disjoint_left.mp h hi)
  · obtain ⟨i, hi, hiU⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.prod_eq_zero hi (by simp [shift, hiU])

/-- Eliminate a label by a linear combination of two evaluations. -/
theorem cover_insert [DecidableEq ι] (S : Finset β) (Y : β → Finset α) (C : β → E)
    {J : Finset ι} {j : ι} (hj : j ∉ J) (U : ι → Finset α) (m : ι → ℂ) (x : α → ℂ) :
    siteSum S Y (fun b => cover (insert j J) U m (Y b) • C b) x =
    m j • siteSum S Y (fun b => cover J U m (Y b) • C b) (shift (U j) x 1) +
      (1 - m j) • siteSum S Y (fun b => cover J U m (Y b) • C b) (shift (U j) x 0) := by
  simp only [siteSum, shift_one, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [prod_shift_zero]
  simp only [cover, Finset.prod_insert hj, ← mul_smul, ← add_smul]
  congr 1
  split_ifs <;> ring

/-- Site radius after permitting every intersecting label to vary on its disk. -/
def siteRadius (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (i : α) : ℝ :=
  ∏ j ∈ J, if i ∈ U j then radius (m j) else 1

theorem siteRadius_nonneg (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (i : α) :
    0 ≤ siteRadius J U m i := by
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact zero_le_one.trans (one_le_radius _)
  · exact zero_le_one

private theorem shift_bound [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∉ J)
    (U : ι → Finset α) (m : ι → ℂ) (x : α → ℂ) (z : ℂ) (hz : ‖z‖ ≤ radius (m j)) (i : α) :
    ‖shift (U j) x z i‖ * siteRadius J U m i ≤ ‖x i‖ * siteRadius (insert j J) U m i := by
  have h := siteRadius_nonneg J U m i
  unfold siteRadius at h ⊢
  rw [Finset.prod_insert hj]
  by_cases hi : i ∈ U j
  · simp only [shift, if_pos hi, norm_mul]
    rw [← mul_assoc, mul_comm ‖x i‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) h
  · simp [shift, hi]

/-- The label multiplier bound reduces to independent site disks. -/
theorem contract_cover_aux (S : Finset β) (Y : β → Finset α) (C : β → E)
    (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (x : α → ℂ) {K : ℝ}
    (h : ∀ y : α → ℂ, (∀ i, ‖y i‖ ≤ ‖x i‖ * siteRadius J U m i) →
      ‖siteSum S Y C y‖ ≤ K) :
    ‖siteSum S Y (fun b => cover J U m (Y b) • C b) x‖ ≤ K := by
  classical
  induction J using Finset.induction_on generalizing x with
  | empty =>
    simpa [cover] using h x (fun i => by simp [siteRadius])
  | @insert j J hj ih =>
    let f := fun z => siteSum S Y (fun b => cover J U m (Y b) • C b) (shift (U j) x z)
    have hd : Differentiable ℂ f := by
      apply siteSum_differentiable
      intro i
      by_cases hi : i ∈ U j
      · simp only [shift, if_pos hi]
        exact differentiable_id.mul_const _
      · simp only [shift, if_neg hi]
        exact differentiable_const _
    rw [cover_insert S Y C hj U m x]
    apply eval hd.differentiableOn
    intro z hz
    exact ih _ fun y hy => h y fun i => (hy i).trans (shift_bound hj U m x z hz i)

theorem contract_cover (S : Finset β) (Y : β → Finset α) (C : β → E)
    (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) {K : ℝ}
    (h : ∀ y : α → ℂ, (∀ i, ‖y i‖ ≤ siteRadius J U m i) → ‖siteSum S Y C y‖ ≤ K) :
    ‖∑ b ∈ S, cover J U m (Y b) • C b‖ ≤ K := by
  simpa using contract_cover_aux S Y C J U m (fun _ => 1) (K := K) (by simpa using h)

/-- Per-site incidence load at most one puts every site disk inside radius `exp 2`. -/
theorem siteRadius_le_exp (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (i : α)
    (h : ∑ j ∈ J.filter (fun j => i ∈ U j), ‖m j - 1‖ ≤ 1) :
    siteRadius J U m i ≤ Real.exp 2 := by
  unfold siteRadius
  rw [← Finset.prod_filter]
  calc
    _ ≤ ∏ j ∈ J.filter (fun j => i ∈ U j), Real.exp (2 * ‖m j - 1‖) := by
      apply Finset.prod_le_prod
      · exact fun _ _ => zero_le_one.trans (one_le_radius _)
      · intro j _
        rw [radius, add_comm]
        exact Real.add_one_le_exp _
    _ ≤ Real.exp 2 := by
      rw [← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
      linarith

end
end Battery.Moment
