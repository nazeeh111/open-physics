import Cloning.Bounds

/-! The tracial Gram argument for mixed branches.  The matrices in
these lemmas are arrays of real entries in Schmidt coordinates. The
coefficient identity for the particular integer squares is external. -/
namespace Cloning.Schmidt
noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

/-- Multiplication by a Schmidt square root on each side of a contraction
gives squared Hilbert--Schmidt norm at most one. -/
theorem weightedNorm (x : ι → ℝ) (U : ι → ι → ℝ)
    (unit : ∑ i, x i ^ 2 = 1)
    (rows : ∀ i, ∑ j, U i j ^ 2 ≤ 1) (cols : ∀ j, ∑ i, U i j ^ 2 ≤ 1) :
    ∑ i, ∑ j, x i * x j * U i j ^ 2 ≤ 1 := by
  have h1 : ∑ i, ∑ j, x i ^ 2 * U i j ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ i, x i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (sq_nonneg _) (rows i)
      _ = _ := unit
  have h2 : ∑ i, ∑ j, x j ^ 2 * U i j ^ 2 ≤ 1 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j, x j ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (sq_nonneg _) (cols j)
      _ = _ := unit
  have h3 : ∑ i, ∑ j, 2 * (x i * x j * U i j ^ 2) ≤
      ∑ i, ∑ j, (x i ^ 2 * U i j ^ 2 + x j ^ 2 * U i j ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    linarith only [sq_nonneg ((x i - x j) * U i j)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h3 h1 h2
  linarith only [h1,h2,h3]

/-- Every entry of the ordinary Gram matrix lies in the unit interval
in absolute value. -/
theorem gramEntry (u v : ι → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1)
    (hv : ∑ i, v i ^ 2 ≤ 1) : |∑ i, u i * v i| ≤ 1 := by
  have h : ∑ i, 2 * |u i * v i| ≤ ∑ i, (u i ^ 2 + v i ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    nlinarith only [sq_nonneg (|u i| - |v i|), sq_abs (u i), sq_abs (v i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by linarith only [hu,hv,h])

/-- This is the quadratic-form test of the spectrum constraint. Each
column of W is arbitrary. The ratio is required only at positive
Schmidt coefficients. -/
theorem slice (x : ι → ℝ) (L : (ι → ℝ) → (ι → ℝ)) (W : ι → ι → ℝ)
    (M k : ℝ) (hM : 0 ≤ M)
    (xp : ∀ i, 0 ≤ x i) (xm : ∀ i, x i ≤ M)
    (ratio : ∀ i, 0 < x i → M ≤ k * x i)
    (contraction : ∀ z, ∑ i, L z i ^ 2 ≤ ∑ i, z i ^ 2) :
    ∑ j, ∑ i, x i * x j * L (W j) i ^ 2 ≤
      k * ∑ j, ∑ i, (x j * W j i) ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hr : M * x j ≤ k * x j ^ 2 := by
    rcases (xp j).eq_or_lt with hj|hj
    · rw [← hj]
      simp
    · nlinarith only [mul_le_mul_of_nonneg_right (ratio j hj) hj.le]
  calc
    _ ≤ ∑ i, M * x j * L (W j) i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (xm i) (xp j)) (sq_nonneg _)
    _ ≤ M * x j * ∑ i, W j i ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (contraction (W j)) (mul_nonneg hM (xp j))
    _ ≤ k * x j ^ 2 * ∑ i, W j i ^ 2 :=
      mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum, mul_assoc]

/-- A reshuffled Gram entry equals the pairing of the two arrays after
the indicated output projections. Each factor is arbitrary. -/
theorem reshuffle (x : ι → ℝ) (A C : α → ι → ℝ) (B D : β → ι → ℝ) :
    (∑ a, ∑ b, (∑ i, x i * A a i * B b i) * (∑ j, x j * C a j * D b j)) =
    ∑ i, ∑ j, x i * x j * (∑ a, A a i * C a j) * (∑ b, B b i * D b j) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A transposed Gram test, in both sign sectors. -/
theorem transposeGram (V : ι → ι → ℝ) (r : ℝ) (h : r ^ 2 = 1) :
    0 ≤ ∑ i, ∑ j, (V i j ^ 2 + r * (V i j * V j i)) := by
  have hn : 0 ≤ ∑ i, ∑ j, (V i j ^ 2 + r * (V i j * V j i) +
      (r * (V i j * V j i) + V j i ^ 2)) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have he : (r * V j i)^2 = V j i ^ 2 := by rw [mul_pow, h, one_mul]
    linarith only [sq_nonneg (V i j + r * V j i), he]
  have he : ∑ i, ∑ j, V j i ^ 2 = ∑ i, ∑ j, V i j ^ 2 := Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hn ⊢
  linarith only [he,hn]

/-- Each pair contributing to a transition must lie within the
prescribed ratio. No condition is imposed at zero entries of A.
Here the indexing set is the positive Schmidt support. -/
theorem transport (x : ι → ℝ) (A : ι → ι → ℝ) (k : ℝ) (hk : 0 < k)
    (h : ∀ i j, A i j ≠ 0 → x i ≤ k * x j ∧ x j ≤ k * x i) :
    0 ≤ ∑ i, ∑ j, ((k + k⁻¹) * x i * x j - x i ^ 2 - x j ^ 2) * A i j ^ 2 := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases hz : A i j = 0
  · simp [hz]
  apply mul_nonneg _ (sq_nonneg _)
  obtain ⟨hl,hr⟩ := h i j hz
  have h0 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have hi := mul_inv_cancel₀ hk.ne'
  apply nonneg_of_mul_nonneg_right _ hk
  linarith only [h0,congrArg (fun a : ℝ => a * x i * x j) hi]

/-- Inserting the support projection P before the left gate only
decreases the squared norm. This is the stronger slice test. -/
theorem supportSlice (x : ι → ℝ) (P L : (ι → ℝ) → (ι → ℝ)) (W : ι → ι → ℝ)
    (proj : ∀ z, ∑ i, P z i ^ 2 ≤ ∑ i, z i ^ 2)
    (orth : ∀ z, ∑ i, L z i ^ 2 = ∑ i, z i ^ 2) :
    ∑ j, ∑ i, (x j * P (L (W j)) i) ^ 2 ≤
    ∑ j, ∑ i, (x j * W j i) ^ 2 := by
  apply Finset.sum_le_sum
  intro j _
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((proj (L (W j))).trans_eq (orth (W j))) (sq_nonneg _)


/-- After applying the external coefficient identity, an upper bound
on the absolute residual suffices. -/
theorem verified (m e : ι → ℝ) (p q b s r : ℝ) (hq : 0 ≤ q)
    (hm : ∀ i, |m i| ≤ 1) (he : ∑ i, |e i| ≤ r)
    (id : p - b + q = ∑ i, e i * m i) (hr : b + r < s) : p < s := by
  have h : ∑ i, e i * m i ≤ ∑ i, |e i| := by
    apply Finset.sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hm i)
  linarith only [h,hq,he,id,hr]

theorem margins :
    (259641231 : ℝ)/50000000 +
      1708604341313002801839273629/2164803000000000000000000000000 < 2597/500 ∧
    (519662853 : ℝ)/100000000 +
      6217880756204884856874954461/846573250000000000000000000000000000 < 3248/625 := by
  norm_num

theorem comparison {s : ℝ} (h : Cloning.Root s) :
    (4597 : ℝ)/8000 < 1437/2500 ∧ 1437/2500 < (4+s)/16 := by
  have hs : (3248 : ℝ)/625 < s := by
    by_contra! hh
    have hn : Cloning.poly (3248/625) < 0 := by norm_num [Cloning.poly]
    rcases hh.eq_or_lt with he|hl
    · rw [← he,h.zero] at hn
      exact lt_irrefl _ hn
    · have hm := Cloning.poly_strict (show 5 ≤ s by linarith [h.lo]) hl
      linarith only [hm,h.zero,hn]
  constructor <;> linarith

end
end Cloning.Schmidt
