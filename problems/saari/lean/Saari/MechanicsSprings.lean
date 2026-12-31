import Saari.Mechanics

/-!
# Newtonian motion with fixed interaction coefficients

Once the distances are fixed the force is linear in the positions. We use
the self-adjointness and sign of this linear force, with the mass inner product.
They also give a direct uniqueness argument on the original time interval.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spring (m : ι → ℝ) (c : ι → ι → ℝ) (x : ι → E) (i : ι) : E :=
  ∑ j, (c i j * m j) • (x j - x i)

variable {m : ι → ℝ} {c : ι → ι → ℝ} {S : Set ℝ} {q v : ℝ → ι → E} {t u : ℝ}

theorem spring_deriv (m : ι → ℝ) (c : ι → ι → ℝ)
    (hd : ∀ i, HasDerivWithinAt (fun r => q r i) (v t i) S t) (i : ι) :
    HasDerivWithinAt (fun r => spring m c (q r) i) (spring m c (v t) i) S t := by
  unfold spring
  exact HasDerivWithinAt.sum (A := fun j r => (c i j * m j) • (q r j - q r i))
    fun j _ => ((hd j).sub (hd i)).const_smul _

theorem spring_form (m : ι → ℝ) (hc : ∀ i j, c i j = c j i) (x y : ι → E) :
    pairing m x (spring m c y) =
      -(∑ i, ∑ j, m i * m j * c i j * ⟪x i - x j, y i - y j⟫) / 2 := by
  let f (i j : ι) := m i * m j * c i j * ⟪x i, y j - y i⟫
  have h : pairing m x (spring m c y) = ∑ i, ∑ j, f i j := by
    unfold pairing spring
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
    unfold f
    ring
  have h' : pairing m x (spring m c y) = ∑ i, ∑ j, f j i := by rw [h, Finset.sum_comm]
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_two]
  conv_lhs => lhs; rw [h]
  rw [h']
  simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [hc j i, ← neg_sub (y i) (y j), inner_neg_right, inner_sub_left]
  ring

theorem spring_swap (m : ι → ℝ) (hc : ∀ i j, c i j = c j i) (x y : ι → E) :
    pairing m x (spring m c y) = pairing m (spring m c x) y := by
  have h : pairing m (spring m c x) y = pairing m y (spring m c x) := by
    unfold pairing
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [h, spring_form m hc, spring_form m hc]
  refine congrArg (fun z : ℝ => -z / 2) ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]

theorem spring_nonpos (hm : ∀ i, 0 < m i) (hc : ∀ i j, c i j = c j i)
    (hp : ∀ i j, 0 ≤ c i j) (x : ι → E) : pairing m x (spring m c x) ≤ 0 := by
  rw [spring_form m hc]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply neg_nonpos.mpr
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [real_inner_self_eq_norm_sq]
  exact mul_nonneg (mul_nonneg (mul_pos (hm i) (hm j)).le (hp i j)) (sq_nonneg _)

theorem spring_inner (m : ι → ℝ) (c : ι → ι → ℝ) (x : ι → E) (a : E) (i : ι) :
    spring m c (fun k => ⟪x k, a⟫) i = ⟪spring m c x i, a⟫ := by
  simp only [spring, sum_inner, real_inner_smul_left, inner_sub_left, smul_eq_mul]

theorem spring_transfer (m : ι → ℝ) (hc : ∀ i j, c i j = c j i) (x y : ι → E) (a b : E) :
    (∑ i, m i * (⟪x i, a⟫ * ⟪spring m c y i, b⟫)) =
    ∑ i, m i * (⟪spring m c x i, a⟫ * ⟪y i, b⟫) := by
  have h := spring_swap m hc (fun k => ⟪x k, a⟫) (fun k => ⟪y k, b⟫)
  have hi (p q : ℝ) : ⟪p, q⟫ = q * p := rfl
  simpa only [pairing, spring_inner, hi, mul_comm] using h

/-- Linear interaction law on the given time interval. -/
structure SpringOn (m : ι → ℝ) (c : ι → ι → ℝ) (S : Set ℝ) (q v : ℝ → ι → E) : Prop where
  mass : ∀ i, 0 < m i
  symm : ∀ i j, c i j = c j i
  nonneg : ∀ i j, 0 ≤ c i j
  interval : Convex ℝ S
  interior_nonempty : (interior S).Nonempty
  dq : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun r => q r i) (v t i) S t
  dv : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun r => v r i) (spring m c (q t) i) S t

namespace SpringOn

variable (sol : SpringOn m c S q v)
include sol

theorem energy (ht : t ∈ S) (hu : u ∈ S) :
    inertia m (v t) - pairing m (q t) (spring m c (q t)) =
    inertia m (v u) - pairing m (q u) (spring m c (q u)) := by
  refine constant_of_zero_derivative (f := fun r =>
    inertia m (v r) - pairing m (q r) (spring m c (q r))) sol.interval ?_ ht hu
  intro r hr
  have h : HasDerivWithinAt (fun s => pairing m (q s) (spring m c (q s)))
      (pairing m (q r) (spring m c (v r)) + pairing m (v r) (spring m c (q r))) S r := by
    unfold pairing
    rw [← Finset.sum_add_distrib]
    refine HasDerivWithinAt.sum (A := fun i s => m i * ⟪q s i, spring m c (q s) i⟫)
      fun i _ => ?_
    have hd := spring_deriv (q := q) (v := v) m c (sol.dq r hr) i
    exact (((sol.dq r hr i).inner ℝ hd).const_mul (m i)).congr_deriv (mul_add _ _ _)
  have hv := inertia_deriv (q := v) (v := fun s => spring m c (q s)) m (sol.dv r hr)
  refine (hv.sub h).congr_deriv ?_
  have he : pairing m (q r) (spring m c (v r)) = pairing m (v r) (spring m c (q r)) := by
    rw [spring_swap m sol.symm]
    unfold pairing
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [he, two_mul, sub_self]

theorem zero_of_zero_data (hu : u ∈ S) (hq : ∀ i, q u i = 0) (hv : ∀ i, v u i = 0)
    (ht : t ∈ S) (i : ι) : q t i = 0 := by
  have hv0 (r) (hr : r ∈ S) : v r i = 0 := by
    have h := sol.energy hr hu
    have h0 : inertia m (v u) - pairing m (q u) (spring m c (q u)) = 0 := by
      simp [inertia, pairing, hq, hv]
    rw [h0] at h
    have hle : m i * ‖v r i‖ ^ 2 ≤ inertia m (v r) := Finset.single_le_sum
      (f := fun j => m j * ‖v r j‖ ^ 2)
      (fun j _ => mul_nonneg (sol.mass j).le (sq_nonneg _)) (Finset.mem_univ i)
    have hsq : ‖v r i‖ ^ 2 ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (sol.mass i)
      linarith only [h, hle, spring_nonpos sol.mass sol.symm sol.nonneg (q r)]
    exact norm_eq_zero.mp (by nlinarith only [hsq])
  have hc : ∀ r ∈ S, HasDerivWithinAt (fun s => q s i) 0 S r :=
    fun r hr => (sol.dq r hr i).congr_deriv (hv0 r hr)
  exact (constant_of_zero_derivative sol.interval hc ht hu).trans (hq i)

theorem propagate (A : E →L[ℝ] E) (hu : u ∈ S)
    (hq : ∀ i, A (q u i) = v u i) (hv : ∀ i, A (v u i) = spring m c (q u) i)
    (ht : t ∈ S) (i : ι) : A (q t i) = v t i := by
  have he : SpringOn m c S (fun r k => A (q r k) - v r k)
      (fun r k => A (v r k) - spring m c (q r) k) := by
    refine ⟨sol.mass, sol.symm, sol.nonneg, sol.interval, sol.interior_nonempty, ?_, ?_⟩
    · intro r hr k
      exact (A.hasFDerivAt.comp_hasDerivWithinAt r (sol.dq r hr k)).sub (sol.dv r hr k)
    · intro r hr k
      have ha := A.hasFDerivAt.comp_hasDerivWithinAt r (sol.dv r hr k)
      have hb := spring_deriv (q := q) (v := v) m c (sol.dq r hr) k
      refine (ha.sub hb).congr_deriv ?_
      simp only [spring, map_sum, map_smul, map_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub, sub_sub_sub_comm]
  exact sub_eq_zero.mp (he.zero_of_zero_data hu (fun k => sub_eq_zero.mpr (hq k))
    (fun k => sub_eq_zero.mpr (hv k)) ht i)

end SpringOn
end Saari.Mechanics
