import CQC.BoxScores
import CQC.SmallJordan

/-! The two nonnegative costs available in the bounded comparison.
The two measurement frames play interchangeable roles. -/
noncomputable section
namespace CQC.Cover.Boxes
open Matrix CQC.Cover.Physical CQC.Cover.Physical.Bloch CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def mixed (D F : Readout) := symmProd D.op F.op

def allowance (x z : ℝ) := (9/4)*(1+x)^2*(1+z)^2

def release (C : Mat B) (D F : Readout) (x z : ℝ) :=
  square C (mixed D F) + allowance x z*(square C D.op-pricing C D.op) -
    pricing C (x • mixed D F + symmProd D.op (mixed D F))

theorem mixed_size {U V : Mat B} {a b : ℝ} (ha : Size U a) (hb : Size V b) :
    Size (symmProd U V) (a*b) := by
  apply (((ha.mul hb).add (hb.mul ha)).scale (1/2)).weaken
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact le_of_eq (by ring)

theorem release_nonneg {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 ≤ x) (hz : 0 ≤ z) : 0 ≤ release C D F x z := by
  have hs := mixed_size (D.centered_bound h.size1 hx) (F.centered_bound h.size2 hz)
  have hu := D.adjoint
  have hv := F.adjoint
  have hm : (mixed D F).IsHermitian := prod_star hu hv
  have he : shiftScore D.op x 1 = expanded D.op x := by rw [shiftScore,one_mul,expanded]
  have hs' : Size (shiftScore D.op x 1) 1 := by rw [he]; exact D.contraction h.size1
  have hd : Size (mixed D F) ((1+x)*(1+z)) := hs
  have ha := jordan_upper h.state (shift_star hu x 1) hm hs' hd
  rw [shift_product,shifted_skew h.state hu,one_mul,add_comm (symmProd _ _)] at ha
  rw [release,allowance]
  have eq : square C D.op-pricing C D.op = 2/3*skew C (qroot C) D.op := by
    rw [square,pricing,gamma,sub_sub_cancel]
  rw [eq]
  linarith only [ha]

theorem mixed_swap (D F : Readout) : mixed D F = mixed F D := by
  rw [mixed,mixed,symmProd,symmProd,add_comm]

theorem both_release {C : Mat B} {D F : Readout} {x z : ℝ} (h : Legal C D F x z)
    (hx : 0 ≤ x) (hz : 0 ≤ z) {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ a*localize C D.op x+b*localize C F.op z+d*release C D F x z+e*release C F D z x :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha (D.localized h.state h.size1))
    (mul_nonneg hb (F.localized h.state h.size2)))
    (mul_nonneg hd (release_nonneg h hx hz))) (mul_nonneg he (release_nonneg h.swap hz hx))

end CQC.Cover.Boxes
