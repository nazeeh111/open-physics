import Cloning.Choi

/-! # The game with local channels

The only registers in the output state are the referee, Alice's two
outputs and Bob's two outputs. We trace out the environments explicitly. -/

namespace Cloning.Game
open scoped ComplexOrder Kronecker
open Matrix
noncomputable section

abbrev Visible := X × X × X

def testBoth (x : X) : Mat Visible :=
  fun p q =>
    test x.1 p.1.1 p.2.1.1 p.2.2.1 q.1.1 q.2.1.1 q.2.2.1 *
    test x.2 p.1.2 p.2.1.2 p.2.2.2 q.1.2 q.2.1.2 q.2.2.2

variable {I J : Type} [Fintype I] [Fintype J] {n m : ℕ}

/-- Matrix units of the referee pass through unchanged. Those of Alice and
Bob go through their chosen local maps. -/
def received (d : Mat (X × I × J)) (A : Mat (I × X)) (B : Mat (J × X)) : Mat Visible :=
  fun p q => ∑ v : X × I × J, ∑ u : X × I × J,
    (1 : Mat X) p.1 u.1 * (1 : Mat X) q.1 v.1 * d u v *
      A (u.2.1,p.2.1) (v.2.1,q.2.1) * B (u.2.2,p.2.2) (v.2.2,q.2.2)

def cptpScore (d : Mat (X × I × J)) (A : X → Mat (I × X)) (B : X → Mat (J × X)) : ℝ :=
  (1/4 : ℝ) * ∑ x, (Matrix.trace (testBoth x * received d (A x) (B x))).re

def registers (n m : ℕ) : ((Fin n × Fin m) × Visible) ≃ World n m where
  toFun z := (z.2.1,(z.2.2.1.1,z.2.2.1.2,z.1.1),z.2.2.2.1,z.2.2.2.2,z.1.2)
  invFun z := ((z.2.1.2.2,z.2.2.2.2),z.1,(z.2.1.1,z.2.1.2.1),z.2.2.1,z.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def discard (M : Mat (World n m)) : Mat Visible :=
  fun p q => ∑ e : Fin n × Fin m, M (registers n m (e,p)) (registers n m (e,q))

theorem testDiscard (x : X) (M : Mat (World n m)) :
    (testBoth x * discard M).trace = (check x * M).trace := by
  let e := registers n m
  have line (p : (Fin n × Fin m) × Visible) :
      (check (n := n) (m := m) x * M : Mat (World n m)) (e p) (e p) =
        ∑ q, testBoth x p.2 q * M (e (p.1,q)) (e p) := by
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
    have h (a : Fin n × Fin m) (q : Visible) :
        check x (e p) (e (a,q)) = if p.1 = a then testBoth x p.2 q else 0 := by
      simp only [e,registers,Equiv.coe_fn_mk,check,testBoth,Prod.ext_iff]
      split_ifs <;> simp_all
    simp_rw [h,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  unfold Matrix.trace
  simp only [Matrix.diag]
  conv_rhs => rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [line]
  simp only [discard,Matrix.mul_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

theorem receiveStack (d : Mat (X × I × J)) (A : Matrix (Player n) I ℂ)
    (B : Matrix (Player m) J ℂ) :
    received d (matrixUnits A) (matrixUnits B) =
      discard (applyLocal A B * d * (applyLocal A B)ᴴ) := by
  ext p q
  simp only [received,discard,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [matrixUnits,Finset.mul_sum,Finset.sum_mul,registers,Equiv.coe_fn_mk,applyLocal,
    kroneckerMap_apply,StarMul.star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hz : star ((1 : Mat X) q.1 v.1) = (1 : Mat X) q.1 v.1 := by
    simp [Matrix.one_apply]
  rw [hz]
  ring

theorem cptpViaKraus (d : Mat (X × I × J)) (A : X → Matrix (Player n) I ℂ)
    (B : X → Matrix (Player m) J ℂ) :
    cptpScore d (fun x => matrixUnits (A x)) (fun x => matrixUnits (B x)) =
      channelScore d A B := by
  simp only [cptpScore,channelScore,receiveStack,testDiscard,Matrix.mul_assoc]

/-- All finite input spaces, all initial densities and one local CPTP
map per player and full challenge. The output spaces are two qubits. -/
def cptpAttainable : Set ℝ :=
  {p | ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (d : Mat (X × I × J)) (A : X → Mat (I × X)) (B : X → Mat (J × X)),
      density d ∧ (∀ x, cptp (A x)) ∧ (∀ x, cptp (B x)) ∧ p = cptpScore d A B}

theorem cptpScores : cptpAttainable = attainable := by
  classical
  ext p
  constructor
  · rintro ⟨I,J,fi,fj,ni,nj,d,A,B,hd,ha,hb,rfl⟩
    choose U hu hu' using fun x => stackChannel _ (ha x)
    choose V hv hv' using fun x => stackChannel _ (hb x)
    have h := dilateScore Fintype.card_pos Fintype.card_pos d U V hd hu hv
    rw [← cptpViaKraus] at h
    simpa only [hu',hv'] using h
  · rintro ⟨n,m,hn,hm,d,A,B,hd,ha,hb,rfl⟩
    refine ⟨Player n,Player m,inferInstance,inferInstance,⟨0,0,⟨0,hn⟩⟩,⟨0,0,⟨0,hm⟩⟩,
      d,fun x => matrixUnits (A x),fun x => matrixUnits (B x),hd,
      fun x => isometryChannel _ (ha x).2,fun x => isometryChannel _ (hb x).2,?_⟩
    rw [cptpViaKraus]
    simp only [channelScore,stackBoth,score]

/-- Transposition preserves traces and positive matrices. Its coefficient
matrix exchanges the two factors. -/
def transposeMap : Mat (X × X) :=
  fun p q => (1 : Mat X) p.1 q.2 * (1 : Mat X) p.2 q.1

theorem transposeAction (M : Mat X) : onMatrix transposeMap M = Mᵀ := by
  ext i j
  simp [onMatrix,transposeMap,Matrix.one_apply]

/-- A negative control for the channel definition. The antisymmetric
vector detects failure of complete positivity. -/
theorem transposeRejected : ¬ cptp transposeMap := by
  intro h
  have hp := ((choiCriterion _).mp h).1
  let u : X × X := ((0,0),(0,1))
  let v : X × X := ((0,1),(0,0))
  have hq := hp.2 (Pi.single u 1 - Pi.single v 1)
  simp only [star_sub,← Pi.single_star,star_one,mulVec_sub,mulVec_single_one,
    sub_dotProduct, single_one_dotProduct, Pi.sub_apply, transpose_apply] at hq
  have bad := (Complex.nonneg_iff.mp hq).1
  norm_num [u,v,transposeMap,Matrix.one_apply] at bad

end
end Cloning.Game
