import CQC.RigidScales

/-! Evaluate the commutator and Jordan product bounds in the
original coordinates. The reduced state need not be diagonal
in either of the two specified frames. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2600000

variable {C U V P : Mat B}

theorem lower_weighted (hc : C.PosSemidef)
    (hu : U.IsHermitian) (hv : V.IsHermitian) (su : Size U (6/5)) (sv : Size V (6/5)) :
    let H := symmProd U V
    7/8 * square C H ≤ expect C (symmProd V (symmProd U H)) +
        6 * motion C U + 1/8 * motion C V := by
  have t := lower (qroot C) U V (qroot_star hc) hu hv sv (size_jordan su sv)
  rw [qroot_square hc] at t
  exact t

theorem square_form (hc : C.PosSemidef) (hu : U.IsHermitian) :
    CentralMatrix.hs (U*qroot C) = square C U := by
  rw [square_weight hu (qroot_star hc),qroot_square hc,square]

theorem weighted_cost (hc : C.PosSemidef) (hu : U.IsHermitian) (hp : P.IsHermitian)
    (su : Size U (6/5)) (sp : Size P (3/2))
    {x l : ℝ} (hx : |x| ≤ 1/5) (hl : |l| ≤ 2) :
    square C (symmProd (shiftScore U x l) P) ≤ 6*square C P + 9/4 * motion C U := by
  have hs := shift_star hu x l
  have t := symmetric_cost (qroot C) hs (size_shift su hx hl) sp
  have e : shiftScore U x l*qroot C - qroot C*shiftScore U x l =
      U*qroot C - qroot C*U := by
    simp only [shiftScore,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [square_form hc (prod_star hs hp),square_form hc hp,e] at t
  unfold motion
  linarith only [t]

theorem score_reserve (Q R : Setting) {M : Mat AB} (hs : State M) :
    mean (bornTable Q M)^2*square (redB M) (centeredScore R M) +
      mean (bornTable R M)^2*square (redB M) (centeredScore Q M) = reserve Q R M := by
  rw [square,square,score_variance R hs,score_variance Q hs,reserve]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.lower_weighted
#print axioms CQC.Cover.Physical.Bloch.Near.square_form
#print axioms CQC.Cover.Physical.Bloch.Near.weighted_cost
#print axioms CQC.Cover.Physical.Bloch.Near.score_reserve
