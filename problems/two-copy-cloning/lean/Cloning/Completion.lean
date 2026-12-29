import Cloning.Routing

/-!
# Unitary completion at one question

This file treats the Hilbert-space and scalar steps. The response coordinates,
the coefficient identities and the finite positivity test are separate inputs.
We take the real inner product on the underlying real spaces.
-/

namespace Cloning.Completion
noncomputable section
open scoped RealInnerProductSpace

section Hilbert
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An isometry on a common block preserves its cross terms. -/
theorem transfer (T : E →ₗ[ℝ] W) (h : ∀ u, ‖T u‖ = ‖u‖) (a b : E) :
    ⟪T a, T b⟫ = ⟪a,b⟫ := by
  have hz := h (a+b)
  rw [map_add] at hz
  have hp := norm_add_sq_real (T a) (T b)
  rw [hz, h a, h b] at hp
  linarith only [hp, norm_add_sq_real a b]

/-- A positive lower bound on the retained coordinates survives the
rounding error. -/
theorem rounding (u : E) (S R : E →ₗ[ℝ] E) {d e c : ℝ}
    (hs : d*‖u‖^2 ≤ ⟪S u,u⟫) (he : ⟪(S-R) u,u⟫ ≤ e*‖u‖^2)
    (hc : c+e ≤ d) : c*‖u‖^2 ≤ ⟪R u,u⟫ := by
  rw [LinearMap.sub_apply, inner_sub_left] at he
  linarith only [hs, he, mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)]

/-- Clearing a kernel component does not change the quadratic form. -/
theorem clear (H : E →ₗ[ℝ] E) (hs : ∀ a b, ⟪H a,b⟫ = ⟪a,H b⟫)
    (u k : E) (hk : H k = 0) :
    ⟪H (u+k),u+k⟫ = ⟪H u,u⟫ := by
  rw [map_add, hk, add_zero, inner_add_right, hs u k, hk, inner_zero_right, add_zero]

/-- The difference of the two recheck projections is contractive.
Here a and b denote the projections of v. -/
theorem projectionDifference (a b v : E)
    (ha : ⟪a,v⟫ = ‖a‖^2) (hb : ⟪b,v⟫ = ‖b‖^2) :
    ‖a-b‖^2 ≤ ‖v‖^2 := by
  have h := sq_nonneg ‖a+b-v‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, ha, hb] at h
  rw [norm_sub_sq_real]
  linarith only [h]

/-- Agreement on the kernel and at most four copies of an input entry
allow us to bound the recheck in the full vector. -/
theorem recheck (D : E →ₗ[ℝ] W) (u k : E)
    (hk : D k = 0) (hD : ‖D u‖^2 ≤ 4*‖u‖^2) {N m : ℝ}
    (hm : 4*N*m = ‖D (u+k)‖^2) :
    N*m ≤ ‖u‖^2 := by
  rw [map_add, hk, add_zero] at hm
  linarith only [hm,hD]

theorem cost (H : E →ₗ[ℝ] E) (D : E →ₗ[ℝ] W)
    (hs : ∀ a b, ⟪H a,b⟫ = ⟪a,H b⟫) (u k : E)
    (hk : H k = 0) (hd : D k = 0) (hD : ‖D u‖^2 ≤ 4*‖u‖^2)
    {N m F L c : ℝ} (hc : 0 ≤ c) (hp : c*‖u‖^2 ≤ ⟪H u,u⟫)
    (hm : 4*N*m = ‖D (u+k)‖^2) (hf : F - L/20 = ⟪H (u+k),u+k⟫) :
    L/20 + c*N*m ≤ F := by
  rw [clear H hs u k hk] at hf
  have h := recheck D u k hd hD hm
  linarith only [hf,hp,mul_le_mul_of_nonneg_left h hc]

omit [InnerProductSpace ℝ E] in
/-- For a column of a unitary on two blocks, vanishing of the part
that stays implies that the part that changes has full norm. -/
theorem switch (a b u : E) (hn : ‖a‖^2+‖b‖^2=‖u‖^2) (ha : ‖a‖^2=0) :
    a = 0 ∧ ‖b‖ = ‖u‖ := by
  constructor
  · apply norm_eq_zero.mp
    nlinarith only [ha]
  · nlinarith only [hn,ha,norm_nonneg b,norm_nonneg u]

/-- The inner product identity used to eliminate a pivot, with a
positive scale carried from the previous step. -/
theorem pivot (a b : E) {p d r : ℝ} (hp : 0 < p) (hd : 0 < d)
    (hs : 0 ≤ (p*r-‖b‖^2)/d) :
    0 ≤ p*‖a‖^2 + 2*⟪a,b⟫ + r := by
  have h := (le_div_iff₀ hd).mp hs
  have e := sq_nonneg ‖p • a+b‖
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hp.le, real_inner_smul_left] at e
  by_contra! hf
  linarith only [e,h,mul_neg_of_pos_of_neg hp hf]

/-- A single entry in a symmetric error matrix. -/
theorem errorPair (x y : E) (a : ℝ) :
    a*⟪x,y⟫ ≤ |a| * (‖x‖^2+‖y‖^2)/2 := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    have h := sq_nonneg ‖x-y‖
    rw [norm_sub_sq_real] at h
    linarith only [mul_nonneg ha h]
  · rw [abs_of_nonpos ha]
    have h := sq_nonneg ‖x+y‖
    rw [norm_add_sq_real] at h
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha h]

/-- Add the individual errors using symmetry, with no dimension factor. -/
theorem rowBound {ι : Type*} [Fintype ι] (x : ι → E) (A : ι → ι → ℝ)
    (hs : ∀ i j, A i j = A j i) {e : ℝ}
    (hr : ∀ i, ∑ j, |A i j| ≤ e) :
    ∑ i, ∑ j, A i j*⟪x i,x j⟫ ≤ e * ∑ i, ‖x i‖^2 := by
  let F := fun i j => |A i j| * ‖x i‖^2
  have hp : ∀ i j, A i j*⟪x i,x j⟫ ≤ (F i j + F j i)/2 := by
    intro i j
    dsimp [F]
    rw [hs j i, ← mul_add]
    exact errorPair (x i) (x j) (A i j)
  calc
    _ ≤ ∑ i, ∑ j, (F i j + F j i)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
    _ = ∑ i, ∑ j, F i j := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [show (∑ i, ∑ j, F j i) = ∑ j, ∑ i, F j i from Finset.sum_comm]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [F]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)

end Hilbert

/-- The diagonal subtraction absorbs the certified maximum row error. -/
theorem netMargin {e : ℝ} (he : e ≤ 16/10^11) :
    1/100000 + e ≤ 11/10^6 := by
  linarith only [he]


theorem score {N W p L m F v c : ℝ} (hN : 0 < N) (hp : p ≤ W)
    (hw : 16*N*(W-v) ≤ -F) (hc : L/20+c*N*m ≤ F) :
    L/(320*N)+c*m/16 ≤ v-p := by
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < 320*N)]
  linarith only [hw,hc,mul_le_mul_of_nonneg_left hp hN.le]

theorem sharp {N p L m v c : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hl : 0 ≤ L) (hm : 0 ≤ m)
    (h : L/(320*N)+c*m/16 ≤ v-p) :
    p ≤ v ∧ (p = v → L = 0 ∧ m = 0) := by
  have e : 0 ≤ L/(320*N) := by positivity
  have f : 0 ≤ c*m/16 := by positivity
  constructor
  · linarith only [e,f,h]
  · intro he
    have h₁ : L/(320*N) = 0 := by linarith only [e,f,h,he]
    have h₂ : c*m = 0 := by linarith only [e,f,h,he]
    rw [div_eq_zero_iff] at h₁
    exact ⟨h₁.resolve_right (by positivity), (mul_eq_zero.mp h₂).resolve_left hc.ne'⟩

/-- The previous old-position mass is covered even when the fourth
label changes completely. -/
theorem oldPositions {X ell L r b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hL : r+b+d ≤ L) (hx : X-ell ≤ 4*r+2*b) :
    X-ell ≤ 4*L := by
  linarith only [hb,hd,hL,hx]

theorem fourthLabel {X ell L a : ℝ} (ha : a < 1) (he : ell ≤ a*X)
    (hl : X-ell ≤ 4*L) (hz : L = 0) (hx : 0 ≤ X) :
    X = 0 := by
  by_contra hne
  have hp : 0 < X := lt_of_le_of_ne hx (Ne.symm hne)
  linarith only [he,hl,hz,mul_lt_mul_of_pos_right ha hp]

end
end Cloning.Completion
