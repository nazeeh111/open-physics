import CQC.TrineChange
import CQC.TrineAggregate

/-! The phase triples of a qutrit change of basis are independent of
the chosen qubit axes. Each sector gives a binary experiment with
an exactly uniform qutrit marginal. -/
open CQC.Cover.Physical CQC.Entropy Matrix Finset
open scoped Matrix ComplexConjugate
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2800000

variable {F R : Setting}

/-- Only Bob needs to use mutually unbiased bases. -/
theorem second_angles (hp : unbiased F.second R.second)
    {i j : Fin 3} (hne : i ≠ j) {κ : ℂ} (hκ : Complex.normSq κ=1) :
    let W := secondU F R
    Angles (phase κ W i j 0).re (phase κ W i j 1).re (phase κ W i j 2).re := by
  intro W
  have flat (k l : Fin 3) : Complex.normSq (W k l) = 1/3 := second_column hp k l
  have n (k) : Complex.normSq (phase κ W i j k) = 1 := by
    rw [phase,map_mul,map_mul,map_mul,hκ,Complex.normSq_conj,flat,flat]
    norm_num [Complex.normSq_apply]
  have h : W * star W = 1 := by
    dsimp [W,secondU]
    rw [Matrix.star_mul,star_star,Matrix.mul_assoc,← Matrix.mul_assoc (R.second : Mat B),
      onto,Matrix.one_mul,isometry]
  have e := congrArg (fun L : Mat B => L i j) h
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    one_apply,if_neg hne] at e
  apply unit_three _ _ _ (n _) (n _) (n _)
  have q : ∑ k : B, phase κ W i j k=0 := by
    rw [show (∑ k : B, phase κ W i j k) = κ*3*∑ k : B, W i k*conj (W j k)
          by simp only [phase,Finset.mul_sum]]
    change (∑ k : B, W i k*conj (W j k)) = 0 at e
    rw [e,mul_zero]
  exact (Fin.sum_univ_three (phase κ W i j)).symm.trans q

abbrev Read (F R : Setting) := Direction (firstU F R 0 0) (firstU F R 1 0)

def signal (T : Read F R) (h : unbiased F.second R.second)
    (D : Sector) {i j : Fin 3} (hne : i ≠ j) : Signal where
  m := D.m
  s := D.s
  x := T.x
  y := T.y
  c k := (ph T D (secondU F R j k) (secondU F R i k)).re
  radius := D.radius
  transverse := D.transverse
  axis := T.axis
  angles := second_angles h hne (κ := T.unit*D.unit) (by rw [map_mul,T.phase,D.modulus,one_mul])

theorem realization (T : Read F R) (h : unbiased F.second R.second)
    (D : Sector) {i j : Fin 3} (hne : i ≠ j) (k : Fin 3) :
    (amplitude D (firstU F R 0 0) (firstU F R 1 0)
      (secondU F R j k) (secondU F R i k)).re =
    D.weight*(signal T h D hne).table 0 k :=
  evaluate T D (first_column F R) (second_column h j k) (second_column h i k)

theorem joint_uniform {K : Type*} [Fintype K] {w : K → ℝ} (hw : ∑ k, w k=1)
    (P : K → Signal) : secondMarg (mixed w P) = fun _ => 1/3 := by
  funext j
  unfold secondMarg mixed
  rw [sum_comm]
  simp only [← mul_sum]
  change (∑ k, w k*secondMarg (P k).table j) = 1/3
  simp only [Signal.uniform,← sum_mul,hw,one_mul]

theorem row_determines {p q : CQC.Cover.Boundary.Table}
    (h : ∀ k, p 0 k=q 0 k) (hm : secondMarg p=secondMarg q) : p=q := by
  funext i k
  fin_cases i
  · exact h k
  have a := congrFun hm k
  rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two,h k] at a
  exact add_left_cancel a

#print axioms second_angles
#print axioms realization
#print axioms joint_uniform
#print axioms row_determines
end CQC.Trine
