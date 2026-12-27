import CQC.CoverReadout
import CQC.CoverRecord
import CQC.CoverMarginals

/-! A sufficient condition that uses just one of the two actual joint
measurement tables. The second table is bounded over all couplings of
its marginals. A reference obtained by dephasing the state must keep
both reduced states. No full-rank assumption is used. -/
noncomputable section
namespace CQC.Cover.Transport
open CQC.Cover.Physical CQC.Entropy Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1400000

def price (q : Boundary.Table) (j : B) :=
  Real.log (q 0 j) - Real.log (q 1 j)

/-- In column j the change in mass in the first row belongs to the
interval from -q(0,j) to q(1,j). A common shift of all prices cancels
because the changes sum to zero. All costs here are in natural units. -/
def penalty (q : Boundary.Table) (u : B → ℝ) (c : ℝ) :=
  ∑ j, max (-q 0 j * (u j - c)) (q 1 j * (u j - c))

def vector (p : Boundary.Table) (a : AB) := p a.1 a.2

theorem coupling {p q : Boundary.Table} (hp : ∀ i j, 0 ≤ p i j)
    (ha : firstMarg p = firstMarg q) (hb : secondMarg p = secondMarg q)
    (u : B → ℝ) (c : ℝ) :
    ∑ j, (p 0 j - q 0 j) * u j ≤ penalty q u c := by
  have hs : ∑ j, (p 0 j - q 0 j) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun ha 0)
  calc
    _ = ∑ j, (p 0 j - q 0 j) * (u j - c) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, zero_mul, sub_zero]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      have h := congrFun hb j
      rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two] at h
      rcases le_total 0 (u j - c) with hpos | hneg
      · have b : p 0 j - q 0 j ≤ q 1 j := by linarith only [h,hp 1 j]
        exact le_max_of_le_right (mul_le_mul_of_nonneg_right b hpos)
      have a : -q 0 j ≤ p 0 j - q 0 j := by linarith only [hp 0 j]
      exact le_max_of_le_left (mul_le_mul_of_nonpos_right a hneg)

theorem comparison {p q : Boundary.Table} (hp : ∀ i j, 0 ≤ p i j)
    (ha : firstMarg p = firstMarg q) (hb : secondMarg p = secondMarg q) (c : ℝ) :
    information p - information q - classicalD (vector p) (vector q) ≤
      penalty q (price q) c := by
  have formula : information p - information q - classicalD (vector p) (vector q) =
      ∑ j, ((p 0 j - q 0 j) * Real.log (q 0 j) +
        (p 1 j - q 1 j) * Real.log (q 1 j)) := by
    rw [information,information,ha,hb]
    simp only [entropy,classicalD,vector,Fintype.sum_prod_type,Fin.sum_univ_two,
      mul_sub,sub_mul,sum_add_distrib,sum_sub_distrib]
    ring
  rw [formula]
  refine le_trans (le_of_eq ?_) (coupling hp ha hb (price q) c)
  apply sum_congr rfl
  intro j _
  have h := congrFun hb j
  rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two] at h
  have e : p 1 j - q 1 j = -(p 0 j - q 0 j) := by linarith only [h]
  rw [e,price]
  ring

/-- Any dephasing that preserves both marginals supplies a bound.
The overlap and rank of the state are unrestricted. -/
theorem lower (Q R : Setting) {M N : Mat AB} (hs : State M) (hn : Pinched M N)
    (ha : redA M = redA N) (hb : redB M = redB N) (c : ℝ) :
    quantum N - mutualBits (bornTable Q M) - mutualBits (bornTable R N) -
      penalty (bornTable R N) (price (bornTable R N)) c / Real.log 2 ≤ defect Q R M := by
  have a : firstMarg (bornTable R M) = firstMarg (bornTable R N) := by
    funext i
    rw [first_table,first_table,ha]
  have b : secondMarg (bornTable R M) = secondMarg (bornTable R N) := by
    funext j
    rw [second_table,second_table,hb]
  have h := div_le_div_of_nonneg_right (comparison (born_nonnegative R hs.1) a b c)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [sub_div,sub_div] at h
  have z : classicalD (vector (bornTable R M)) (vector (bornTable R N)) / Real.log 2 ≤
      vonNeumann N - vonNeumann M := (pinched_information hs.1 hn (basisPair R)).1
  unfold defect quantum mutualBits
  rw [ha,hb]
  linarith only [h,z]

theorem sufficient (Q R : Setting) {M N : Mat AB} (hs : State M) (hn : Pinched M N)
    (ha : redA M = redA N) (hb : redB M = redB N) (c : ℝ)
    (test : mutualBits (bornTable Q M) + mutualBits (bornTable R N) +
      penalty (bornTable R N) (price (bornTable R N)) c / Real.log 2 ≤ quantum N) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have h := lower Q R hs hn ha hb c
  change _ ≤ quantum M
  unfold defect at h
  linarith only [h,test]

#print axioms coupling
#print axioms comparison
#print axioms lower
#print axioms sufficient

end CQC.Cover.Transport
