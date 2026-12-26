import CQC.BoxScaling
import CQC.BoxHigher

/-! Normalized trace and skew budget for an arbitrary qutrit
input. No strict positivity of a diagonal weight is needed. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix Finset CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

variable {C : Mat B} {D F : Readout} {x z : ℝ}

theorem Legal.exists_score (h : Legal C D F x z) : ∃ j, 0 ≤ D.score j := by
  have hs : ∑ i, observed D.basis C i = 1 := by
    rw [observed_total,h.mass,Complex.one_re]
  have hpos (i : B) := observed_nonneg D.basis h.state i
  have h0 : ∃ i ∈ (univ : Finset B), 0 < observed D.basis C i := by
    by_contra! hn
    have hm := sum_nonpos hn
    linarith only [hs,hm]
  obtain ⟨j,hj,ha⟩ := h0
  have he := h.mean1
  rw [Readout.op,Readout.atScore,likelihood_expectation] at he
  simp only [id_eq] at he
  by_contra! ht
  have hl : (∑ i, observed D.basis C i * D.score i) < ∑ _ : B, (0:ℝ) :=
    sum_lt_sum (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hpos i) (ht i).le)
      ⟨j,hj,mul_neg_of_pos_of_neg ha (ht j)⟩
  rw [sum_const_zero,he] at hl
  exact lt_irrefl _ hl

theorem trace_readout (D : Readout) : normTrace D.op = (∑ i, D.score i^2)/3 := by
  rw [normTrace,Readout.op,Readout.atScore,likelihood_square,likelihood,
    ← trace_coordinates D.basis,coordinates_inFrame,trace,Complex.re_sum]
  simp [diagR,sq]

def traceLimit (x : ℝ) := 1+2*x/3+x^2

theorem Legal.trace_bound (h : Legal C D F x z) (hx : 0 ≤ x) :
    normTrace D.op ≤ traceLimit x := by
  obtain ⟨j,hj⟩ := h.exists_score
  have bound (i : B) : D.score i ^ 2 ≤ (1+x)^2 - (if i=j then 4*x else 0) := by
    have ht := h.size1 i
    split
    next he =>
      subst i
      have ha : D.score j ≤ 1-x := by linarith only [(abs_le.mp ht).2]
      linarith only [pow_le_pow_left₀ hj ha 2]
    next =>
      have ha := center_le (u := D.score i+x) (z := x) ht
      rw [add_sub_cancel_right,abs_of_nonneg hx] at ha
      rwa [sub_zero]
  have he := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  simp only [sum_ite_eq',mem_univ,if_true,Nat.cast_ofNat] at he
  rw [trace_readout,traceLimit]
  linarith only [he]

theorem trace_scale (H : Mat B) (x : ℝ) : normTrace (x • H) = x^2*normTrace H := by
  simp only [normTrace,Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem Legal.norm_trace (h : Legal C D F x z) (hx : 0 < x) :
    x^2*normTrace (normal D x) ≤ traceLimit x := by
  rw [← trace_scale,normal_eq D hx]
  exact h.trace_bound hx.le

theorem Legal.normal_bound (h : Legal C D F x z) (hx : 0 < x) :
    Size (normal D x) ((1+x)/x) := by
  have he := (D.centered_bound h.size1 hx.le).scale x⁻¹
  rw [abs_of_pos (inv_pos.mpr hx),inv_mul_eq_div] at he
  exact he

theorem Legal.first_contraction (h : Legal C D F x z) (hx : 0 < x) :
    Size (x • (normal D x+1)) 1 := by
  rw [smul_add,normal_eq D hx]
  exact D.contraction h.size1

end CQC.Cover.Boxes
