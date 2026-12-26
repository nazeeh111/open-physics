import CQC.SmallOdd
import CQC.SmallGamma
import CQC.SmallOperator

/-! Charge the quadratic price to the three positive terms that
occur in the subsequent trace comparison. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

theorem jordan_upper {C U J : Mat B} (hc : C.PosSemidef)
    (hu : U.IsHermitian) (hj : J.IsHermitian) {a b : ℝ}
    (ha : Size U a) (hb : Size J b) :
    pricing C (symmProd U J) ≤ a^2*square C J + 3/2*b^2*skew C (qroot C) U := by
  have ht := qroot_star hc
  have h := CentralMatrix.jordan U J (qroot C) hu.eq hj.eq ht.eq ha.squared hb.squared
  have he := prod_star hu hj
  change CentralMatrix.gamma (symmProd U J) (qroot C) ≤ _ at h
  rwa [← gamma_central he ht,square_weight hj ht,← skew_central hu ht,qroot_square hc] at h

theorem shifted_skew {C U : Mat B} (hc : C.PosSemidef) (hu : U.IsHermitian) (x l : ℝ) :
    skew C (qroot C) (shiftScore U x l) = skew C (qroot C) U := by
  have h := shift_skew hu (qroot_star hc) (-(l*x))
  rwa [qroot_square hc,neg_smul,sub_neg_eq_add] at h

theorem jordan_charge {C U J : Mat B} (hc : C.PosSemidef)
    (hu : U.IsHermitian) (hj : J.IsHermitian) {x z l g : ℝ} (hb : MomentCost.box l g)
    (hx : x^2/5 ≤ g) (ha : Size (shiftScore U x l) (201/200))
    (hd : Size J (148/1000)) :
    pricing C (pricedTrial U J x z l g) ≤
    7/5*square C J + MomentCost.fee g*square C (z • U) +
      MomentCost.skewCharge * skew C (qroot C) U := by
  have h0 := shift_star hu x l
  have he := scale_herm hu z
  have a := price_weight hc (prod_star h0 hj) (scale_herm he (MomentCost.c l g*x))
  rw [price_scale,mul_pow] at a
  have b := jordan_upper hc h0 hj ha hd
  rw [shifted_skew hc hu] at b
  have p := price_le hc he
  have d := MomentCost.weighted_cost (w := skew C (qroot C) U) hb hx
    (square_nonneg hc hj) (square_nonneg hc he)
  rw [pricedTrial]
  linarith only [a,b,d,mul_le_mul_of_nonneg_left p
    (mul_nonneg (sq_nonneg (MomentCost.c l g)) (sq_nonneg x))]

end CQC.Cover.Physical.Bloch
