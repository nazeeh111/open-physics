import CQC.RayPhase

/-! Costs for pairs of amplitudes. The inputs to Realization are
the coordinate identities for both measurements of a whitened pair. -/

noncomputable section
namespace CQC.Ray
open Finset

def Form.diff (T : Form) : ℂ := ⟨T.a - T.b, 2*T.c⟩

theorem norm_diff (T : Form) : ‖T.diff‖ = T.gap := by
  have e : ‖T.diff‖^2 = T.gap^2 := by
    rw [T.gap_sq,Complex.sq_norm,Complex.normSq_apply]
    simp only [Form.diff]
    ring
  nlinarith only [e, T.gap_nonneg,norm_nonneg T.diff]

variable {I ι δ : Type*} [Fintype I] [Fintype ι] [Fintype δ]

def cost (F : I → Form) := ∑ i, (F i).low

def spread (F : I → Form) := ∑ i, (F i).gap

theorem cost_nonneg {F : I → Form} (h : ∀ i s t, 0 ≤ (F i).val s t) :
    0 ≤ cost F :=
  sum_nonneg fun i _ => Form.low_nonneg (h i)

theorem cost_eq {F : I → Form} (ht : ∑ i, ((F i).a+(F i).b) = 2) :
    cost F = 1 - spread F/2 := by
  rw [cost,spread]
  simp only [Form.low,← sum_div,sum_sub_distrib,ht]
  ring

theorem cost_change {F : I → Form} (h : ∀ i s t, 0 ≤ (F i).val s t)
    (p q r s : ℝ) :
    (Form.idForm.change p q r s).low * cost F ≤
      cost (fun i => (F i).change p q r s) := by
  rw [cost,cost,mul_sum]
  exact sum_le_sum fun i _ => (F i).cost_change (Form.low_nonneg (h i))

/-- Q and R are the two families of normalized local Gram forms.
The grids J already include the ratio b for the second measurement. -/
structure Realization (Q R : I → Form) (J : I ⊕ I → ι → ι → ℝ) (b : ℝ) where
  v : ι → ℂ
  trace0 : ∑ i, v i ^ 2 = 0
  energy : pow2 v = 2
  left : ∀ i, sq (J (.inl i)) v = (Q i).diff
  right : ∀ i, sq (J (.inr i)) v = (b:ℂ)*(R i).diff
  massQ : ∑ i, ((Q i).a+(Q i).b) = 2
  massR : ∑ i, ((R i).a+(R i).b) = 2
  posQ : ∀ i s t, 0 ≤ (Q i).val s t
  posR : ∀ i s t, 0 ≤ (R i).val s t

variable {J : I ⊕ I → ι → ι → ℝ} {L b : ℝ} {Q R : I → Form}

theorem frame_bound (C : Certificate δ J L) (D : Realization Q R J b)
    (hL : 0 < L) (hb : 0 ≤ b) : 1 + b - L ≤ cost Q + b*cost R := by
  have he := square_bound C hL D.v D.trace0
  rw [D.energy,Fintype.sum_sum_type] at he
  simp only [D.left,D.right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,
    norm_diff,← mul_sum] at he
  rw [cost_eq D.massQ,cost_eq D.massR]
  unfold spread
  linarith only [he]

theorem one_cost (C : Certificate δ J L) (D : Realization Q R J b)
    (hL : 0 < L) (hb : 0 ≤ b) (p q r s : ℝ) :
    (Form.idForm.change p q r s).low * max 0 (1+b-L-b*cost R) ≤
      cost (fun i => (Q i).change p q r s) := by
  have hg : 0 ≤ (Form.idForm.change p q r s).low := by
    apply Form.low_nonneg
    intro u v
    rw [Form.change_val,Form.id_val]
    positivity
  have hq : max 0 (1+b-L-b*cost R) ≤ cost Q :=
    max_le (cost_nonneg D.posQ) (by linarith only [frame_bound C D hL hb])
  exact le_trans (mul_le_mul_of_nonneg_left hq hg) (cost_change D.posQ p q r s)

theorem two_cost (C : Certificate δ J L) (D : Realization Q R J b)
    (hL : 0 < L) (hb : 0 ≤ b) (p q r s : ℝ) :
    (Form.idForm.change p q r s).low * (1+b-L) ≤
      cost (fun i => (Q i).change p q r s) + b*cost (fun i => (R i).change p q r s) := by
  have hg : 0 ≤ (Form.idForm.change p q r s).low := by
    apply Form.low_nonneg
    intro u v
    rw [Form.change_val,Form.id_val]
    positivity
  linarith only [mul_le_mul_of_nonneg_left (frame_bound C D hL hb) hg,
    cost_change D.posQ p q r s, mul_le_mul_of_nonneg_left (cost_change D.posR p q r s) hb]

end CQC.Ray
