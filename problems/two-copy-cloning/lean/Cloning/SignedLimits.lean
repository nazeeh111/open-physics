import Cloning.Joint
import Cloning.Projection

/-!
# Accepted tuples and limiting trial identities

For a finite family of orthogonal projections, upper bounds on
the sum of acceptance probabilities are equivalent to upper bounds
on the map adding accepted vectors, in squared norm. The proof also
gives an explicit error bound for a trial identity at a near maximizer.
It works over the reals, including a complex space viewed as real.
-/

namespace Cloning.SignedLimits
noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

section Tuple

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : I → E →ₗ[ℝ] E} {p : ℝ}

/-- Each projection is orthogonal. Distinct projections may overlap. -/
def Tests (P : I → E →ₗ[ℝ] E) : Prop := ∀ i, Joint.Projection (P i)

def StateCap (P : I → E →ₗ[ℝ] E) (p : ℝ) : Prop :=
  ∀ x, (∑ i, ‖P i x‖^2) ≤ p * ‖x‖^2

def TupleCap (P : I → E →ₗ[ℝ] E) (p : ℝ) : Prop :=
  ∀ g : I → E, (∀ i, P i (g i) = g i) → ‖∑ i, g i‖^2 ≤ p * ∑ i, ‖g i‖^2

theorem residual (test : Tests P) (cap : StateCap P p) (g : I → E)
    (fixed : ∀ i, P i (g i) = g i) :
    (∑ i, ‖P i (∑ j, g j) - p • g i‖^2) ≤
      p * (p * (∑ i, ‖g i‖^2) - ‖∑ j, g j‖^2) := by
  let s := ∑ j, g j
  have e : (∑ i, ⟪P i s,g i⟫) = ‖s‖^2 := by
    calc
      _ = ∑ i, ⟪s,g i⟫ := Finset.sum_congr rfl fun i _ => by
        rw [(test i).symm,fixed]
      _ = _ := by rw [← inner_sum,show (∑ i, g i) = s from rfl,real_inner_self_eq_norm_sq]
  change (∑ i, ‖P i s - p • g i‖^2) ≤ p * (p * (∑ i, ‖g i‖^2) - ‖s‖^2)
  simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,e]
  linarith only [cap s]

theorem caps (test : Tests P) (hp : 0 < p) : StateCap P p ↔ TupleCap P p := by
  constructor
  · intro cap g fixed
    have nonneg := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (residual test cap g fixed)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nonneg hp)
  · intro cap x
    let y := ∑ i, ‖P i x‖^2
    let s := ∑ i, P i x
    have pos : 0 ≤ y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have cap' : ‖s‖^2 ≤ p*y := cap (fun i => P i x) (fun i => (test i).idem x)
    have eq : ⟪x,s⟫ = y := by
      unfold s y
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => (test i).pyth x
    have h : y ≤ ‖x‖*‖s‖ := eq ▸ real_inner_le_norm x s
    rcases pos.eq_or_lt with q | q
    · change y ≤ _
      rw [← q]
      positivity
    · apply le_of_mul_le_mul_right _ q
      have h₂ := pow_le_pow_left₀ pos h 2
      linarith only [h₂,mul_le_mul_of_nonneg_left cap' (sq_nonneg ‖x‖)]

/-- A unit probe can depend on the projections and the accepted tuple. -/
theorem probe (test : Tests P) (cap : StateCap P p) (g : I → E)
    (fixed : ∀ i, P i (g i) = g i) (unit : (∑ i, ‖g i‖^2) = 1)
    (i : I) (v : E) (hv : ‖v‖ ≤ 1) :
    (⟪P i (∑ j, g j),v⟫ - p * ⟪g i,v⟫)^2 ≤ p * (p - ‖∑ j, g j‖^2) := by
  let r := fun k => P k (∑ j, g j) - p • g k
  have h : (∑ k, ‖r k‖^2) ≤ p * (p - ‖∑ j, g j‖^2) := by
    simpa only [unit,mul_one] using residual test cap g fixed
  have h' : ‖r i‖^2 ≤ ∑ k, ‖r k‖^2 :=
    Finset.single_le_sum (f := fun k => ‖r k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have a := norm_inner_le_norm (𝕜 := ℝ) (r i) v
  rw [Real.norm_eq_abs] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) (a.trans (mul_le_of_le_one_right (norm_nonneg _) hv)) 2
  rw [sq_abs] at b
  rw [← real_inner_smul_left,← inner_sub_left]
  exact b.trans (h'.trans h)

end Tuple

section Limit

/-- A convex average preserves the squared error estimate. -/
theorem average {J : Type*} [Fintype J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (one : (∑ j, w j) = 1) (x y u : J → ℝ) {p : ℝ}
    (err : ∀ j, (x j - p*y j)^2 ≤ p * (p-u j)) :
    ((∑ j, w j * x j) - p * (∑ j, w j * y j))^2 ≤
      p * (p - ∑ j, w j * u j) := by
  let t := (∑ j, w j * x j) - p * (∑ j, w j * y j)
  have h : ∀ j, (2*t)*(w j*x j) - (2*t*p)*(w j*y j) - t^2*w j ≤
      p^2*w j - p*(w j*u j) := by
    intro j
    have a := mul_le_mul_of_nonneg_left (err j) (hw j)
    have b := mul_nonneg (hw j) (sq_nonneg (x j - p*y j - t))
    linarith only [a,b]
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,one] at h'
  unfold t at h'
  linarith only [h']

/-- This scalar statement also applies when the Hilbert spaces vary
along the maximizing sequence. Apply probe and average at each index. -/
theorem trial {N : Type*} {l : Filter N} [l.NeBot] (x y u : N → ℝ)
    {a b p : ℝ} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b))
    (hu : Tendsto u l (𝓝 p)) (err : ∀ n, (x n - p*y n)^2 ≤ p * (p-u n)) :
    a = p*b := by
  have h : (a-p*b)^2 ≤ p*(p-p) :=
    le_of_tendsto_of_tendsto ((hx.sub (tendsto_const_nhds.mul hy)).pow 2)
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hu)) (Eventually.of_forall err)
  rw [sub_self,mul_zero] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

end Limit
end
end Cloning.SignedLimits
