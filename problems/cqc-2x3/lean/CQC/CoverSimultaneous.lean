import CQC.CoverMarginals

/-! Simultaneous unitary diagonalization of two commuting observables.
A real slope avoids the finite set of collisions between distinct
pairs of eigenvalues. This includes multiplicities of either factor. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix Finset
open scoped Matrix ComplexOrder

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
theorem separating_slope (t e : ι → ℝ) :
    ∃ c : ℝ, ∀ i j i' j', t i + c * e j = t i' + c * e j' → e j = e j' := by
  classical
  let s := univ.image (fun r : (ι × ι) × (ι × ι) =>
    (t r.2.1 - t r.1.1) / (e r.1.2 - e r.2.2))
  obtain ⟨c,hc⟩ := Infinite.exists_not_mem_finset s
  refine ⟨c,fun i j i' j' he => ?_⟩
  by_contra hd
  apply hc
  refine mem_image.mpr ⟨((i,j),(i',j')),mem_univ _,?_⟩
  show (t i' - t i) / (e j - e j') = c
  rw [div_eq_iff (sub_ne_zero.mpr hd)]
  linarith

omit [Fintype ι] in
theorem real_diagonal_hermitian (e : ι → ℝ) : (diagR e).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j : 1
  by_cases h : i = j
  · simp [h,diagR]
  · simp [diagR, diagonal_apply,h,Ne.symm h]

theorem diagonal_project (e : ι → ℝ) (j : ι) :
    let P := diagR (fun k => if e k = e j then 1 else 0)
    P * diagR e = (e j) • P := by
  dsimp
  ext i k : 1
  by_cases h : i = k
  · subst k
    by_cases h' : e i = e j
    · simp [diagR, h',Complex.real_smul]
    · simp [diagR, h']
  · simp [diagR, mul_diagonal, diagonal_apply,h]

theorem commute_section {T : Mat ι} {e : ι → ℝ}
    (h : Commute T (diagR e)) (j : ι) :
    Commute T (diagR (fun k => if e k = e j then 1 else 0)) := by
  change T * _ = _ * T
  ext k l : 1
  have a := congrArg (fun X : Mat ι => X k l) h.eq
  simp only [diagR, mul_diagonal, diagonal_mul] at a ⊢
  by_cases hv : T k l = 0
  · rw [hv, mul_zero, zero_mul]
  rw [mul_comm (T k l)] at a
  rw [Complex.ofReal_injective (mul_right_cancel₀ hv a), mul_comm]

theorem resolves_right {T : Mat ι} {U : Frame ι} {t : ι → ℝ}
    (h : Resolves T U t) : T * (U : Mat ι) = (U : Mat ι) * diagR t := by
  unfold Resolves at h
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, onto, one_mul]

theorem resolves_left {T : Mat ι} {U : Frame ι} {t : ι → ℝ}
    (h : Resolves T U t) : star (U : Mat ι) * T = diagR t * star (U : Mat ι) := by
  unfold Resolves at h
  rw [← h, Matrix.mul_assoc, onto, mul_one]

theorem column_present (X : Mat ι) (U : Frame ι) {j k : ι} (h : X j k ≠ 0) :
    ∃ i, (star (U : Mat ι) * X) i k ≠ 0 := by
  by_contra! hn
  apply h
  have e : (U : Mat ι) * (star (U : Mat ι) * X) = X := by
    rw [← Matrix.mul_assoc, onto, one_mul]
  conv_lhs => rw [← e, Matrix.mul_apply]
  simp [hn]

theorem frame_present (U : Frame ι) (k : ι) : ∃ i, (U : Mat ι) i k ≠ 0 := by
  by_contra! hn
  have h := congrArg (fun X : Mat ι => X k k) (isometry U)
  simp [Matrix.mul_apply,hn] at h

theorem joint_value {T : Mat ι} {U V : Frame ι} {t e m : ι → ℝ} {c : ℝ}
    (ht : Resolves T U t) (hm : Resolves (T + c • diagR e) V m)
    (hc : Commute T (diagR e)) {j k : ι} (hn : (V : Mat ι) j k ≠ 0) :
    ∃ i, t i + c * e j = m k := by
  let P := diagR (fun l => if e l = e j then 1 else 0)
  let W := star (U : Mat ι) * (P * (V : Mat ι))
  have hv : (P * (V : Mat ι)) j k ≠ 0 := by
    simpa [P,diagR, diagonal_mul] using hn
  obtain ⟨i,hi⟩ := column_present _ U hv
  change W i k ≠ 0 at hi
  have hp : P * T = T * P := (commute_section hc j).eq.symm
  have he : P * diagR e = e j • P := diagonal_project e j
  have hw : diagR t * W + (c * e j) • W = W * diagR m := by
    unfold W
    rw [← Matrix.mul_assoc (diagR t), ← resolves_left ht, Matrix.mul_assoc,
      Matrix.mul_assoc (star (U : Mat ι)) (P * (V : Mat ι)),
      Matrix.mul_assoc P (V : Mat ι), ← resolves_right hm,
      ← Matrix.mul_assoc P (T + _), Matrix.mul_add, Matrix.mul_smul, he, hp,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc T, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  refine ⟨i,Complex.ofReal_injective (mul_right_cancel₀ hi ?_)⟩
  have a := congrArg (fun X : Mat ι => X i k) hw
  simp only [add_apply, diagR, diagonal_mul, mul_diagonal, smul_apply, Complex.real_smul] at a
  rw [Complex.ofReal_add, add_mul, a, mul_comm]

theorem common_diagonal {T : Mat ι} {e : ι → ℝ} (hT : T.IsHermitian)
    (hc : Commute T (diagR e)) :
    ∃ (V : Frame ι) (t d : ι → ℝ), Resolves T V t ∧ Resolves (diagR e) V d ∧
      ∀ j k, (V : Mat ι) j k ≠ 0 → e j = d k := by
  obtain ⟨c,hc'⟩ := separating_slope hT.eigenvalues e
  let H := T + c • diagR e
  have hh : H.IsHermitian := by
    rw [show H = T + c • diagR e from rfl, Matrix.IsHermitian, conjTranspose_add,
      conjTranspose_smul, hT.eq, (real_diagonal_hermitian e).eq, star_trivial]
  let V := hh.eigenvectorUnitary
  let m := hh.eigenvalues
  have hs : Resolves (T+c • diagR e) V m := canonical hh
  choose f hf using frame_present V
  let d := fun k => e (f k)
  have he (j k : ι) (hne : (V : Mat ι) j k ≠ 0) : e j = d k := by
    obtain ⟨i,hi⟩ := joint_value (canonical hT) hs hc hne
    obtain ⟨l,hl⟩ := joint_value (canonical hT) hs hc (hf k)
    exact hc' i j l (f k) (hi.trans hl.symm)
  have hd : Resolves (diagR e) V d := by
    have e' : diagR e * (V : Mat ι) = (V : Mat ι) * diagR d := by
      ext i j : 1
      rw [diagR, diagR, diagonal_mul, mul_diagonal]
      by_cases h : (V : Mat ι) i j = 0
      · rw [h,mul_zero,zero_mul]
      · rw [he i j h, mul_comm]
    rw [Resolves, Matrix.mul_assoc, e', ← Matrix.mul_assoc, isometry, one_mul]
  refine ⟨V, (fun k => m k - c*d k), d, ?_, hd, he⟩
  unfold Resolves at hs hd ⊢
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hd] at hs
  rw [eq_sub_of_add_eq hs]
  ext i j : 1
  by_cases h : i = j
  · simp [diagR,h,Complex.real_smul]
  · simp [diagR,h,diagonal_apply]

theorem move_resolution {T : Mat ι} {U V : Frame ι} {d : ι → ℝ}
    (h : Resolves (star (U : Mat ι) * T * (U : Mat ι)) V d) :
    Resolves T (U * V) d := by
  unfold Resolves at *
  change star ((U : Mat ι) * (V : Mat ι)) * T * ((U : Mat ι) * (V : Mat ι)) = _
  rw [Matrix.star_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

theorem simultaneous {T E : Mat ι} {Q : Frame ι} {e : ι → ℝ} (ht : T.IsHermitian)
    (hr : Resolves E Q e) (hc : Commute T E) :
    ∃ (V : Frame ι) (t d : ι → ℝ), Resolves T V t ∧ Resolves E V d ∧
      ∀ j k, (star (Q : Mat ι) * (V : Mat ι)) j k ≠ 0 → e j = d k := by
  let X := star (Q : Mat ι) * T * (Q : Mat ι)
  have hx : X.IsHermitian := by
    simp only [X, Matrix.IsHermitian, star_eq_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, ht.eq, Matrix.mul_assoc]
  have hxc : Commute X (diagR e) := by
    change X * diagR e = diagR e * X
    unfold Resolves at hr
    unfold X
    rw [← hr]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q : Mat ι), onto, one_mul,
      ← Matrix.mul_assoc (Q : Mat ι), onto, one_mul,
      ← Matrix.mul_assoc T E, hc.eq, Matrix.mul_assoc E T]
  obtain ⟨V,t,d,a,b,s⟩ := common_diagonal hx hxc
  unfold Resolves at hr
  rw [← hr] at b
  refine ⟨Q*V,t,d,move_resolution a,move_resolution b,?_⟩
  change ∀ j k, (star (Q : Mat ι) * ((Q : Mat ι) * (V : Mat ι))) j k ≠ 0 → _
  rw [← Matrix.mul_assoc, isometry, one_mul]
  exact s

end CQC.Cover.Physical
