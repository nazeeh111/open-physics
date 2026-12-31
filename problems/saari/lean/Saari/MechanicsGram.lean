import Saari.MechanicsSprings

/-!
# A constant position Gram matrix fixes the phase Gram matrix

Differentiate the position and velocity Gram matrices twice. A weighted
summation by parts then gives a sum of squares for the derivative of the
mixed position-velocity products. The argument is local to the given
interval and requires no assumption on the rank.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set ℝ} {q v a : ℝ → ι → E} {t u : ℝ}

def FixedGram (S : Set ℝ) (q : ℝ → ι → E) : Prop :=
  ∀ t ∈ S, ∀ u ∈ S, ∀ i j, ⟪q t i, q t j⟫ = ⟪q u i, q u j⟫

theorem gram_derivatives (hs : Convex ℝ S) (hne : (interior S).Nonempty)
    (hq : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun r => q r i) (v t i) S t)
    (hv : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun r => v r i) (a t i) S t)
    (hg : FixedGram S q) (ht : t ∈ S) (i j : ι) :
    ⟪q t i, v t j⟫ + ⟪v t i, q t j⟫ = 0 ∧
    ⟪q t i, a t j⟫ + ⟪a t i, q t j⟫ + 2 * ⟪v t i, v t j⟫ = 0 := by
  have h (r : ℝ) (hr : r ∈ S) : ⟪q r i, v r j⟫ + ⟪v r i, q r j⟫ = 0 :=
    zero_derivative_of_constant hs hne
      (f := fun z => ⟪q z i, q z j⟫) (fun z hz => hg z hz t ht i j)
      hr ((hq r hr i).inner ℝ (hq r hr j))
  have hd := ((hq t ht i).inner ℝ (hv t ht j)).add ((hv t ht i).inner ℝ (hq t ht j))
  have h2 := zero_derivative_of_constant hs hne h ht hd
  exact ⟨h t ht, by linarith only [h2]⟩

variable [Fintype ι] {m : ι → ℝ} {c : ι → ι → ℝ}

private theorem square_vanish (hm : ∀ i, 0 < m i) (f d : ι → ι → ℝ)
    (hrow : ∀ j, (∑ i, m i * f i j) = 0)
    (hs : ∀ i j, f i j + f j i = 2 * d i j ^ 2) (i j : ι) : d i j = 0 := by
  have h1 : (∑ l, ∑ k, m l * m k * f k l) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum, hrow, mul_zero]
  have h2 : (∑ l, ∑ k, m l * m k * f l k) = 0 := by
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm (m k) (m l)]
  have h0 : (∑ l, ∑ k, m l * m k * (2 * d k l ^ 2)) = 0 := by
    simp only [← hs, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  have hn (k l : ι) : 0 ≤ m l * m k * (2 * d k l ^ 2) :=
    mul_nonneg (mul_pos (hm l) (hm k)).le (mul_nonneg (by norm_num) (sq_nonneg _))
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => Finset.sum_nonneg fun k _ => hn k l)).mp h0 j (Finset.mem_univ j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k j)).mp hj i (Finset.mem_univ i)
  have hd := (mul_eq_zero.mp hi).resolve_left (mul_pos (hm j) (hm i)).ne'
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hd).resolve_left (by norm_num))

/-- The two second-derivative identities together force each mixed derivative
to vanish individually. -/
theorem mixed_vanish (hm : ∀ i, 0 < m i) (hc : ∀ i j, c i j = c j i) (x w : ι → E)
    (hx : ∀ i j, ⟪x i, spring m c x j⟫ + ⟪spring m c x i, x j⟫ + 2 * ⟪w i, w j⟫ = 0)
    (hw : ∀ i j, ⟪w i, spring m c w j⟫ + ⟪spring m c w i, w j⟫ +
      2 * ⟪spring m c x i, spring m c x j⟫ = 0)
    (i j : ι) : ⟪x i, spring m c x j⟫ + ⟪w i, w j⟫ = 0 := by
  let p := spring m c x
  let b := spring m c w
  let d (k l : ι) := ⟪x k, p l⟫ + ⟪w k, w l⟫
  let f (k l : ι) := ⟪x k, x l⟫ * (⟪p k, p l⟫ + ⟪b k, w l⟫) - ⟪p k, x l⟫ * d k l
  refine square_vanish hm f d ?_ ?_ i j
  · intro l
    simp only [f, d, p, b, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [spring_transfer m hc x x (x l) (spring m c x l),
        spring_transfer m hc x w (x l) (w l), sub_self]
  · intro k l
    have he : ⟪p k, x l⟫ = -⟪x k, p l⟫ - 2 * ⟪w k, w l⟫ := by
      unfold p
      linarith only [hx k l]
    have hj : ⟪w k, b l⟫ = -⟪b k, w l⟫ - 2 * ⟪p k, p l⟫ := by
      unfold p b
      linarith only [hw k l]
    unfold f d
    rw [real_inner_comm (x k) (x l), real_inner_comm (p k) (p l),
      real_inner_comm (w k) (b l), real_inner_comm (x k) (p l),
      real_inner_comm (p k) (x l), real_inner_comm (w k) (w l), he, hj]
    ring

namespace SpringOn
variable (sol : SpringOn m c S q v) (hg : FixedGram S q)
include sol hg

theorem velocity_gram : FixedGram S v := by
  have h {r : ℝ} (hr : r ∈ S) := gram_derivatives (a := fun z => spring m c (q z))
    sol.interval sol.interior_nonempty sol.dq sol.dv hg hr
  intro t ht u hu i j
  have hqa (k l : ι) : ⟪q t k, spring m c (q t) l⟫ = ⟪q u k, spring m c (q u) l⟫ := by
    simp only [spring, inner_sum, real_inner_smul_right, inner_sub_right, hg t ht u hu]
  have haq : ⟪spring m c (q t) i, q t j⟫ = ⟪spring m c (q u) i, q u j⟫ := by
    rw [real_inner_comm (q t j), real_inner_comm (q u j), hqa]
  linarith only [(h ht i j).2, (h hu i j).2, hqa i j, haq]

theorem phase_gram_derivatives (ht : t ∈ S) (i j : ι) :
    ⟪q t i, v t j⟫ + ⟪v t i, q t j⟫ = 0 ∧
    ⟪q t i, spring m c (q t) j⟫ + ⟪v t i, v t j⟫ = 0 ∧
    ⟪v t i, spring m c (q t) j⟫ + ⟪spring m c (q t) i, v t j⟫ = 0 := by
  have hx := gram_derivatives (a := fun r => spring m c (q r)) sol.interval
    sol.interior_nonempty sol.dq sol.dv hg ht
  have hv := gram_derivatives (q := v) (v := fun r => spring m c (q r))
    (a := fun r => spring m c (v r)) sol.interval sol.interior_nonempty sol.dv
    (fun r hr => spring_deriv (q := q) (v := v) m c (sol.dq r hr)) (sol.velocity_gram hg) ht
  exact ⟨(hx i j).1, mixed_vanish sol.mass sol.symm (q t) (v t)
    (fun k l => (hx k l).2) (fun k l => (hv k l).2) i j, (hv i j).1⟩

end SpringOn
end Saari.Mechanics
