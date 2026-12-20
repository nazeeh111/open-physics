import Cloning.Regularity

/-!
# Testing a mixed label with the private register

The two projections in each pair act on opposite sides of a matrix.
The argument below works directly in the real inner product space of
the records. The small positive matrices are verified separately.
-/

namespace Cloning.PrivateLabel
noncomputable section
open scoped RealInnerProductSpace
open Cloning.Diagonal

variable {I J D E : Type*} [Fintype I] [Fintype J] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Partition (I E : Type*) [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : I → E →ₗ[ℝ] E
  self : ∀ i x y, ⟪op i x, y⟫ = ⟪x, op i y⟫
  idem : ∀ i x, op i (op i x) = op i x
  total : ∀ x, ∑ i, op i x = x

theorem project_inner (P : Partition I E) (x y : E) :
    ∑ i, ⟪P.op i x, P.op i y⟫ = ⟪x,y⟫ := by
  simp only [P.self, P.idem, ← inner_sum, P.total]

theorem pair_inner (P : Partition I E) (Q : Partition J E)
    (comm : ∀ i j x, P.op i (Q.op j x) = Q.op j (P.op i x))
    {x y : E} {i : I} {j : J} (hx : P.op i x = x) (hy : Q.op j y = y) :
    ⟪Q.op j x, P.op i y⟫ = ⟪x,y⟫ := by
  rw [Q.self, ← comm, hy, ← P.self, hx]

def pairForm (G : D → D → ℝ) (x y : D → E) : ℝ :=
  ∑ a, ∑ b, G a b * ⟪x a,y b⟫

theorem partition_form (P : Partition I E) (G : D → D → ℝ) (x : D → E) :
    ∑ i, pairForm G (P.op i ∘ x) (P.op i ∘ x) = pairForm G x x := by
  simp only [pairForm, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, project_inner]

def cell (G H K : D → D → ℝ) : D ⊕ D → D ⊕ D → ℝ
  | .inl a, .inl b => G a b
  | .inr a, .inr b => H a b
  | .inl a, .inr b => K a b
  | .inr a, .inl b => K b a

theorem cell_nonneg [FiniteDimensional ℝ E] (G H K : D → D → ℝ)
    (pos : ∀ u, 0 ≤ form (cell G H K) u) (x y : D → E) :
    0 ≤ pairForm G x x + pairForm H y y + 2*pairForm K x y := by
  have h := vectorTest _ pos (Sum.elim x y)
  simp only [Fintype.sum_sum_type, cell, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib] at h
  have rev : (∑ a, ∑ b, K b a * ⟪y a,x b⟫) = pairForm K x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by rw [real_inner_comm (y b)]
  rw [rev] at h
  unfold pairForm at *
  linarith only [h]

/-- The same diagonal block on all pairs incident with a given label
allows the projected norms to be summed without losing a factor. -/
theorem comparison [FiniteDimensional ℝ E]
    (P : Partition I E) (Q : Partition J E)
    (comm : ∀ i j x, P.op i (Q.op j x) = Q.op j (P.op i x))
    (x : I → D → E) (y : J → D → E)
    (hx : ∀ i a, P.op i (x i a) = x i a)
    (hy : ∀ j b, Q.op j (y j b) = y j b)
    (G : I → D → D → ℝ) (H : J → D → D → ℝ)
    (K : I → J → D → D → ℝ)
    (pos : ∀ i j u, 0 ≤ form (cell (G i) (H j) (K i j)) u) :
    0 ≤ (∑ i, pairForm (G i) (x i) (x i)) + (∑ j, pairForm (H j) (y j) (y j)) +
      2 * ∑ i, ∑ j, pairForm (K i j) (x i) (y j) := by
  have cross (i : I) (j : J) :
      pairForm (K i j) (Q.op j ∘ x i) (P.op i ∘ y j) =
      pairForm (K i j) (x i) (y j) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (fun z => K i j a b * z) (pair_inner P Q comm (hx i a) (hy j b))
  have hh := Finset.sum_nonneg (s:=Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s:=Finset.univ) (fun j _ =>
      cell_nonneg (G i) (H j) (K i j) (pos i j) (Q.op j ∘ x i) (P.op i ∘ y j)))
  have right : (∑ i, ∑ j, pairForm (H j) (P.op i ∘ y j) (P.op i ∘ y j)) =
      ∑ j, pairForm (H j) (y j) (y j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => partition_form P (H j) (y j)
  simp only [cross, Finset.sum_add_distrib, partition_form, ← Finset.mul_sum] at hh
  rw [right] at hh
  exact hh

/-- Scalar consequence of the noisy certificate for a single player. -/
theorem wrong_mass (N W Q : ℝ) (hN : 0 < N)
    (hscore : Q ≤ 0) (h : 31/10000*N ≤ Q + 13*W) :
    N/4200 < W := by
  linarith only [hN,hscore,h]

theorem noisy_transfer (N W Q : ℝ) (h : 31/10000*N ≤ Q + 13*W) :
    31/130000*N - Q/13 ≤ W := by
  linarith only [h]

theorem perfect (N Q : ℝ) (hN : 0 < N) (h : N/20000 ≤ Q) : 0 < Q := by
  linarith only [hN,h]

theorem either_list (nx ny wx wy : ℝ)
    (hx : (nx+ny)/4200 < wx) (hy : (nx+ny)/4200 < wy) :
    nx/2100 < wx ∨ ny/2100 < wy := by
  by_contra! hn
  linarith only [hx,hy,hn.1,hn.2]

/-- Completing the square in one real coordinate of the two endpoint vectors. -/
theorem endpoints (s u v a b : ℝ) (hs : 1 < s) :
    -(4/(s-1))*(a^2+b^2) + (4/(s^2-1))*(a-b)^2 ≤
      s*(u^2+v^2) - 2*u*v - 4*(u*a+v*b) := by
  have hm : 0 < s-1 := by linarith only [hs]
  have hp : 0 < s+1 := by linarith only [hs]
  have hf : s^2-1 = (s-1)*(s+1) := by ring
  have he : 4/(s-1) = (4*(s+1))/((s-1)*(s+1)) :=
    (div_eq_div_iff hm.ne' (mul_pos hm hp).ne').mpr (by ring)
  rw [hf, he, ← neg_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_iff₀ (mul_pos hm hp)]
  linarith only [mul_nonneg hp.le (sq_nonneg ((s-1)*(u+v) - 2*(a+b))),
    mul_nonneg hm.le (sq_nonneg ((s+1)*(u-v) - 2*(a-b)))]

/-- The threshold implication after the two endpoints have been minimized. -/
theorem cost_nonpos (s w B Q : ℝ) (hB : 0 ≤ B)
    (hw : (4+s)/16 ≤ w) (hQ : Q ≤ (4+s-16*w)*B) : Q ≤ 0 := by
  exact hQ.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hw]) hB)

theorem error_probability (N W Q : ℝ) (hN : 0 < N)
    (hscore : Q ≤ 0) (h : 31/10000*N ≤ Q + 13*W) :
    31/130000 ≤ W/N := by
  rw [le_div_iff₀ hN]
  linarith only [h,hscore]

theorem thresholds :
    (4+(51936:ℝ)/10000)/16 = 5746/10000 ∧
    (4+(519704:ℝ)/100000)/16 = 574815/1000000 := by
  norm_num

end
end Cloning.PrivateLabel
