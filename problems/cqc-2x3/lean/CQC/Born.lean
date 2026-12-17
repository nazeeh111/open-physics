import CQC.Threshold
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The threshold inequality for arbitrary mutually unbiased orthonormal
bases of a complex qutrit. A Hermitian pencil is supplied by its spectral
resolution. The eigenvalues need not be distinct or nonzero. -/

noncomputable section
namespace CQC.Born
open Finset
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Removing the component of u in direction b. -/
private theorem perp {b : E} (hb : ‖b‖ = 1) (u : E) :
    ⟪b, u - ⟪b,u⟫_ℂ • b⟫_ℂ = 0 ∧
    ‖⟪b,u⟫_ℂ‖^2 + ‖u - ⟪b,u⟫_ℂ • b‖^2 = ‖u‖^2 := by
  have he : ⟪b, u - ⟪b,u⟫_ℂ • b⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hb]
    simp
  refine ⟨he, ?_⟩
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (⟪b,u⟫_ℂ • b) (u - ⟪b,u⟫_ℂ • b) (by rw [inner_smul_left, he, mul_zero])
  rw [add_sub_cancel, norm_smul, hb, mul_one] at h
  linarith

theorem rays {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2+2*a*b/3+b^2 ≤ 1)
    {q r u : E} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hu : ‖u‖ = 1)
    (hm : ‖⟪q,r⟫_ℂ‖^2 = 1/3) :
    a*‖⟪q,u⟫_ℂ‖^2 + b*‖⟪r,u⟫_ℂ‖^2 ≤ 1 ∧
    a*‖⟪q,u⟫_ℂ‖^2 - b*‖⟪r,u⟫_ℂ‖^2 ≤ (1+a-b)/2 := by
  obtain ⟨h1,h2⟩ := perp hr u
  have h3 := (perp hr q).2
  rw [hu, one_pow] at h2
  have hrev : ‖⟪r,q⟫_ℂ‖^2 = 1/3 := by rw [← inner_conj_symm, RCLike.norm_conj, hm]
  rw [hq, one_pow, hrev] at h3
  apply Threshold.mub_rays ha hb hab hm (show ‖q - ⟪r,q⟫_ℂ • r‖^2 = 2/3 by linarith)
    h2 (norm_nonneg _)
  let v := u - ⟪r,u⟫_ℂ • r
  have he : ⟪q,u⟫_ℂ = ⟪r,u⟫_ℂ * ⟪q,r⟫_ℂ + ⟪q - ⟪r,q⟫_ℂ • r,v⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, show ⟪r,v⟫_ℂ = 0 from h1, mul_zero, sub_zero]
    dsimp [v]
    rw [inner_sub_right, inner_smul_right]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))
  rw [norm_mul, mul_comm]

abbrev Basis3 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  OrthonormalBasis (Fin 3) ℂ E

def prob (Q : Basis3 E) (u : E) (i : Fin 3) := ‖⟪Q i,u⟫_ℂ‖^2

/-- A difference of two Born distributions has sum zero. In three
coordinates, the sum of its positive entries is a single absolute entry. -/
private theorem three (p : Fin 3 → ℝ) (hz : ∑ i, p i = 0) :
    ∃ i, ∑ j, max (p j) 0 ≤ |p i| := by
  rw [Fin.sum_univ_three] at hz
  simp only [Fin.sum_univ_three]
  have h0 := le_abs_self (p 0)
  have h1 := le_abs_self (p 1)
  have h2 := le_abs_self (p 2)
  have g0 := neg_le_abs (p 0)
  have g1 := neg_le_abs (p 1)
  have g2 := neg_le_abs (p 2)
  rcases le_total (p 0) 0 with t | t <;>
    rcases le_total (p 1) 0 with s | s <;>
      rcases le_total (p 2) 0 with r | r <;>
        simp only [max_eq_left, max_eq_right, t, s, r] <;>
          first | exact ⟨0, by linarith⟩ | exact ⟨1, by linarith⟩ | exact ⟨2, by linarith⟩

private theorem osc {Q : Basis3 E} {v u : E} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (g : Fin 3 → Prop) [DecidablePred g] :
    ∃ i, (∑ j, if g j then prob Q v j else 0) -
      (∑ j, if g j then prob Q u j else 0) ≤ |prob Q v i - prob Q u i| := by
  have hz : ∑ i, (prob Q v i - prob Q u i) = 0 := by
    simp only [prob, sum_sub_distrib, Q.sum_sq_norm_inner, hv, hu, sub_self]
  obtain ⟨i,h⟩ := three _ hz
  refine ⟨i, ?_⟩
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) h
  intro j _
  split <;> simp


theorem pair_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a^2+2*a*b/3+b^2 ≤ 1) {Q R : Basis3 E}
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3)
    {v u : E} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (i j : Fin 3) :
    a * |prob Q v i - prob Q u i| + b * |prob R v j - prob R u j| ≤ 1 := by
  have hq := Q.orthonormal.1 i
  have hr := R.orthonormal.1 j
  have h' : b^2+2*b*a/3+a^2 ≤ 1 := by linarith
  have hm' : ‖⟪R j,Q i⟫_ℂ‖^2 = 1/3 := by rw [← inner_conj_symm, RCLike.norm_conj, hm]
  obtain ⟨h1,h2⟩ := rays ha hb hab hq hr hv (hm i j)
  obtain ⟨h3,h4⟩ := rays ha hb hab hq hr hu (hm i j)
  have h5 := (rays hb ha h' hr hq hv hm').2
  have h6 := (rays hb ha h' hr hq hu hm').2
  have hx : 0 ≤ a * prob Q v i + b * prob R v j := by unfold prob; positivity
  have hy : 0 ≤ a * prob Q u i + b * prob R u j := by unfold prob; positivity
  unfold prob at *
  rcases le_total (0:ℝ) (‖⟪Q i,v⟫_ℂ‖^2 - ‖⟪Q i,u⟫_ℂ‖^2) with x | x <;>
    rcases le_total (0:ℝ) (‖⟪R j,v⟫_ℂ‖^2 - ‖⟪R j,u⟫_ℂ‖^2) with y | y <;>
      simp only [abs_of_nonneg, abs_of_nonpos, x, y] <;> linarith

def diag (Q V : Basis3 E) (s : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, s j * prob Q (V j) i

def mass (s : Fin 3 → ℝ) : ℝ := ∑ i, max (s i) 0

def excess (s : Fin 3 → ℝ) : ℝ := mass s - max (∑ i, s i) 0

private def score (Q V : Basis3 E) (s : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ∑ i, if 0 ≤ diag Q V s i then prob Q (V j) i else 0

private theorem score_nonneg (Q V : Basis3 E) (s : Fin 3 → ℝ) (j : Fin 3) :
    0 ≤ score Q V s j := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem total (Q V : Basis3 E) (s : Fin 3 → ℝ) :
    ∑ i, diag Q V s i = ∑ j, s j := by
  unfold diag prob
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, Q.sum_sq_norm_inner, V.orthonormal.1 j, one_pow, mul_one]

private theorem score_sum (Q V : Basis3 E) (s : Fin 3 → ℝ) :
    ∑ j, s j * score Q V s j = mass (diag Q V s) := by
  unfold score mass
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : 0 ≤ diag Q V s i
  · rw [max_eq_left h]
    simp only [if_pos h]
    rfl
  · rw [max_eq_right (le_of_not_ge h)]
    simp [h]

private theorem mass_bound (s f : Fin 3 → ℝ) (hs : ∑ j, s j ≤ 0)
    (hp : ∀ j, 0 ≤ f j) (ho : ∀ i j, f i - f j ≤ 1) :
    ∑ j, s j * f j ≤ mass s := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
  have hz : ∑ j, s j * (f j - f i) ≤ mass s := by
    refine sum_le_sum fun j hj => ?_
    have h1 := sub_nonneg.mpr (hi j hj)
    rcases le_total (s j) 0 with h | h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h h1) (le_max_right _ _)
    · exact le_trans (mul_le_of_le_one_right h (ho j i)) (le_max_left _ _)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hz
  linarith [mul_nonpos_of_nonpos_of_nonneg hs (hp i)]

private theorem nonpos (Q R V : Basis3 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3) (s : Fin 3 → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+2*a*b/3+b^2 ≤ 1)
    (hs : ∑ i, s i ≤ 0) :
    a * excess (diag Q V s) + b * excess (diag R V s) ≤ excess s := by
  simp only [excess, total, max_eq_right hs, sub_zero]
  let f := fun j => a * score Q V s j + b * score R V s j
  have hp (j : Fin 3) : 0 ≤ f j :=
    add_nonneg (mul_nonneg ha (score_nonneg _ _ _ _)) (mul_nonneg hb (score_nonneg _ _ _ _))
  have ho (i j : Fin 3) : f i - f j ≤ 1 := by
    have hi := V.orthonormal.1 i
    have hj := V.orthonormal.1 j
    obtain ⟨k,hk⟩ := osc (Q := Q) hi hj (fun k => 0 ≤ diag Q V s k)
    obtain ⟨l,hl⟩ := osc (Q := R) hi hj (fun l => 0 ≤ diag R V s l)
    unfold f score
    linarith only [mul_le_mul_of_nonneg_left hk ha, mul_le_mul_of_nonneg_left hl hb,
      pair_bound ha hb hab hm hi hj k l]
  have h := mass_bound s f hs hp ho
  simp only [f, mul_add, mul_left_comm (s _) a, mul_left_comm (s _) b,
    sum_add_distrib, ← mul_sum, score_sum] at h
  exact h

private theorem flip (s : Fin 3 → ℝ) : excess (-s) = excess s := by
  have F (x : ℝ) : max (-x) 0 = max x 0 - x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
  simp only [excess, mass, Pi.neg_apply, sum_neg_distrib, F, sum_sub_distrib]
  ring

/-- The qutrit threshold inequality with a spectral input V diag(s) V*. -/
theorem threshold (Q R V : Basis3 E)
    (hm : ∀ i j, ‖⟪Q i,R j⟫_ℂ‖^2 = 1/3) (s : Fin 3 → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+2*a*b/3+b^2 ≤ 1) :
    a * excess (diag Q V s) + b * excess (diag R V s) ≤ excess s := by
  rcases le_total (∑ i, s i) 0 with h | h
  · exact nonpos Q R V hm s ha hb hab h
  · have hs : ∑ i, (-s) i ≤ 0 := by simp [sum_neg_distrib, h]
    have hd (K : Basis3 E) : diag K V (-s) = -(diag K V s) := by
      ext
      simp [diag, neg_mul, sum_neg_distrib]
    simpa only [hd, flip] using nonpos Q R V hm (-s) ha hb hab hs

end CQC.Born
