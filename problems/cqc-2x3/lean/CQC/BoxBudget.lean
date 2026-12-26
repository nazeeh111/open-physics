import CQC.BoxTrace
import CQC.CoverWeights

/-! Paying for the reverse Jordan term in the two scaled systems.
Here β is a nonnegative weight. No sign hypothesis on ξ is needed
for this step. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def skewTerm (C U V : Mat B) (θ : ℝ) := θ*normTrace U*skew C (qroot C) V

def reverseTerm (C U V : Mat B) (z : ℝ) :=
  let X := symmProd U V
  pricing C (z • X+symmProd V X) - square C X

def paid (C U V : Mat B) (z β ξ τ : ℝ) :=
  β*reverseTerm C U V z + ξ*skew C (qroot C) V - τ*localize C V z

def Budget (x z h θ β ξ : ℝ) :=
  θ*traceLimit x + 3/2*β*((1+x)*(1+z))^2 + x^2*ξ ≤ 2*h/3

variable {C : Mat B} {D F : Readout} {x z : ℝ}

theorem reverse_estimate (h : Legal C D F x z) (hx : 0 < x) (hz : 0 ≤ z) :
    reverseTerm C (normal D x) F.op z ≤
      (3*((1+x)*(1+z))^2/(2*x^2))*skew C (qroot C) F.op := by
  have hu := normal_star D x
  have hv := F.adjoint
  have hc := prod_star hu hv
  have hm := mixed_size (h.normal_bound hx) (F.centered_bound h.size2 hz)
  have hs : Size (shiftScore F.op z 1) 1 := by
    rw [shiftScore,one_mul]
    exact F.contraction h.size2
  have a := jordan_upper h.state (shift_star hv z 1) hc hs hm
  rw [shift_product,shifted_skew h.state hv,one_mul,add_comm (symmProd _ _),one_pow,one_mul] at a
  have e : 3/2*((1+x)/x*(1+z))^2 = 3*((1+x)*(1+z))^2/(2*x^2) := by
    field_simp
  rw [e] at a
  dsimp only [reverseTerm]
  linarith only [a]

theorem allocated (h : Legal C D F x z) (hx : 0 < x) (hz : 0 ≤ z) {w θ β ξ τ : ℝ}
    (ht : 0 ≤ θ) (hb : 0 ≤ β) (hg : 0 ≤ τ) (hm : Budget x z w θ β ξ) :
    paid C (normal D x) F.op z β ξ τ + skewTerm C (normal D x) F.op θ ≤
      allowanceRate w x*skew C (qroot C) F.op := by
  have he := CQC.Cover.skew_budget hx (h.norm_trace hx) ht
    (sk_nonneg h.state F.adjoint) (β := β) (h := w) (ξ := ξ) (z := z) hm
  have a := mul_le_mul_of_nonneg_left (reverse_estimate h hx hz) hb
  have e : β*(3*((1+x)*(1+z))^2/(2*x^2)) = 3*β*((1+x)*(1+z))^2/(2*x^2) := by ring
  rw [← mul_assoc,e] at a
  have b := mul_nonneg hg (F.localized h.state h.size2)
  unfold paid skewTerm allowanceRate
  linarith only [he,a,b]

end CQC.Cover.Boxes
