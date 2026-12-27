import CQC.SupportedPenalty
import CQC.OptimalPenalty

/-! Sharp cost on the support of the dephased reference. All zero
positions are preserved. The optimizing table is a classical coupling. -/
noncomputable section
namespace CQC.Cover.Transport
open CQC.Cover.Physical CQC.Entropy Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1600000

theorem supported_optimal {q : Boundary.Table} (hq : ∀ i j, 0 ≤ q i j) :
    ∃ (k : B) (p : Boundary.Table), (∀ i j, 0 ≤ p i j) ∧
      firstMarg p = firstMarg q ∧ secondMarg p = secondMarg q ∧
      (∀ i j, q i j = 0 → p i j = 0) ∧
      information p - information q - classicalD (vector p) (vector q) = cost q (price q k) ∧
      ∀ c : ℝ, cost q (price q k) ≤ cost q c := by
  have hf (i j) : 0 ≤ flexible q i j ∧ flexible q i j ≤ q i j := by
    unfold flexible
    split
    · exact ⟨le_rfl,hq i j⟩
    exact ⟨hq i j,le_rfl⟩
  obtain ⟨k,a,ha,hm,hn,he,hl⟩ := optimal (q := flexible q) (fun i j => (hf i j).1) (price q)
  let p : Boundary.Table := fun i j => a i j + (q i j - flexible q i j)
  have hp : ∀ i j, 0 ≤ p i j :=
    fun i j => add_nonneg (ha i j) (sub_nonneg.mpr (hf i j).2)
  have hrow : firstMarg p = firstMarg q := by
    funext i
    have h := congrFun hm i
    unfold firstMarg at h ⊢
    simp only [p,sum_add_distrib,sum_sub_distrib,h]
    ring
  have hcol : secondMarg p = secondMarg q := by
    funext j
    have h := congrFun hn j
    unfold secondMarg at h ⊢
    simp only [p,sum_add_distrib,sum_sub_distrib,h]
    ring
  have hz : ∀ i j, q i j = 0 → p i j = 0 := by
    intro i j h
    have h0 : q 0 j = 0 ∨ q 1 j = 0 := by
      fin_cases i
      · exact Or.inl h
      exact Or.inr h
    have col : a 0 j + a 1 j = 0 := by
      have H := congrFun hn j
      rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two] at H
      simpa only [flexible,if_pos h0,add_zero] using H
    have hi : a i j = 0 := by
      fin_cases i
      · change a 0 j = 0
        linarith only [col,ha 0 j,ha 1 j]
      change a 1 j = 0
      linarith only [col,ha 0 j,ha 1 j]
    simp only [p,hi,h,flexible,if_pos h0,sub_zero,add_zero]
  refine ⟨k,p,hp,hrow,hcol,hz,?_,hl⟩
  rw [linear_exact hrow hcol]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro j _
  dsimp [p]
  ring

/-- The measurable sufficient condition with the cost restricted to
columns that can move. This includes the case of a singular reference. -/
theorem certify (Q R : Setting) {M N : Mat AB} (hs : State M) (hn : Pinched M N)
    (ha : redA M = redA N) (hb : redB M = redB N) (c : ℝ)
    (test : mutualBits (bornTable Q M) + mutualBits (bornTable R N) +
      cost (bornTable R N) c / Real.log 2 ≤ quantum N) :
    mutualBits (bornTable Q M) + mutualBits (bornTable R M) ≤
      vonNeumann (redA M) + vonNeumann (redB M) - vonNeumann M := by
  have h := supported_lower Q R hs hn ha hb c
  change _ ≤ quantum M
  unfold defect at h
  linarith only [h,test]

#print axioms supported_optimal
#print axioms certify

end CQC.Cover.Transport
