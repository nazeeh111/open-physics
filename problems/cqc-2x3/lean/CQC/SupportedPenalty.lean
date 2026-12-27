import CQC.MarginalPenalty

/-! A zero in either row fixes the entire column. This refinement
removes all such columns before charging the remaining uncertainty. -/
noncomputable section
namespace CQC.Cover.Transport
open CQC.Cover.Physical CQC.Entropy Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1600000

/-- Remove every column with a forced allocation of its mass. -/
def flexible (q : Boundary.Table) : Boundary.Table :=
  fun i j => if q 0 j = 0 ∨ q 1 j = 0 then 0 else q i j

def cost (q : Boundary.Table) (c : ℝ) := penalty (flexible q) (price q) c

theorem pinched_support {M N : Mat AB} (hm : M.PosSemidef) (h : Pinched M N)
    (Q : Frame AB) (i : AB) (hi : observed Q N i = 0) : observed Q M i = 0 := by
  obtain ⟨V,hv⟩ := h
  obtain ⟨U,l,hu,hl⟩ := state_spectrum hm
  have hs : Supported (frameONB U) (frameONB V) l (observed V M) := by
    rw [← born_observed hu]
    exact Pinch.supports _ _ hl
  rw [← born_observed hv Q] at hi
  rw [← born_observed hu Q]
  by_contra h0
  exact (measured_support (frameONB Q) (observed_nonneg V hm) hs i h0).ne' hi

/-- The linear part left after the change in relative entropy. -/
theorem linear_exact {p q : Boundary.Table}
    (ha : firstMarg p = firstMarg q) (hb : secondMarg p = secondMarg q) :
    information p - information q - classicalD (vector p) (vector q) =
      ∑ j, (p 0 j - q 0 j) * price q j := by
  have formula : information p - information q - classicalD (vector p) (vector q) =
      ∑ j, ((p 0 j - q 0 j) * Real.log (q 0 j) +
        (p 1 j - q 1 j) * Real.log (q 1 j)) := by
    rw [information,information,ha,hb]
    simp only [entropy,classicalD,vector,Fintype.sum_prod_type,Fin.sum_univ_two,
      mul_sub,sub_mul,sum_add_distrib,sum_sub_distrib]
    ring
  rw [formula]
  apply sum_congr rfl
  intro j _
  have h := congrFun hb j
  rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two] at h
  have e : p 1 j - q 1 j = -(p 0 j - q 0 j) := by linarith only [h]
  rw [e,price]
  ring

theorem supported_coupling {p q : Boundary.Table} (hp : ∀ i j, 0 ≤ p i j)
    (ha : firstMarg p = firstMarg q) (hb : secondMarg p = secondMarg q)
    (hz : ∀ i j, q i j = 0 → p i j = 0) (c : ℝ) :
    ∑ j, (p 0 j - q 0 j) * price q j ≤ cost q c := by
  let u := fun j => if q 0 j = 0 ∨ q 1 j = 0 then c else price q j
  have values : (∑ j, (p 0 j - q 0 j) * price q j) =
      ∑ j, (p 0 j - q 0 j) * u j := by
    apply sum_congr rfl
    intro j _
    by_cases h : q 0 j = 0 ∨ q 1 j = 0
    · have eq : p 0 j = q 0 j := by
        rcases h with h0|h1
        · exact (hz 0 j h0).trans h0.symm
        have m := congrFun hb j
        rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two,hz 1 j h1,h1] at m
        simpa only [add_zero] using m
      rw [eq,sub_self,zero_mul,zero_mul]
    simp only [u,if_neg h]
  rw [values]
  refine (coupling hp ha hb u c).trans_eq ?_
  unfold cost penalty
  apply sum_congr rfl
  intro j _
  by_cases h : q 0 j = 0 ∨ q 1 j = 0 <;> simp [u,flexible,h]

/-- A lower bound in bits. The penalty is in natural units and includes
only columns for which the second measurement can change the allocation. -/
theorem supported_lower (Q R : Setting) {M N : Mat AB} (hs : State M) (hn : Pinched M N)
    (ha : redA M = redA N) (hb : redB M = redB N) (c : ℝ) :
    quantum N - mutualBits (bornTable Q M) - mutualBits (bornTable R N) -
      cost (bornTable R N) c / Real.log 2 ≤ defect Q R M := by
  have a : firstMarg (bornTable R M) = firstMarg (bornTable R N) := by
    funext i
    rw [first_table,first_table,ha]
  have b : secondMarg (bornTable R M) = secondMarg (bornTable R N) := by
    funext j
    rw [second_table,second_table,hb]
  have hc : information (bornTable R M) - information (bornTable R N) -
      classicalD (vector (bornTable R M)) (vector (bornTable R N)) ≤ cost (bornTable R N) c := by
    rw [linear_exact a b]
    exact supported_coupling (born_nonnegative R hs.1) a b
      (fun i j => pinched_support hs.1 hn (basisPair R) (i,j)) c
  have h := div_le_div_of_nonneg_right hc
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [sub_div,sub_div] at h
  have z : classicalD (vector (bornTable R M)) (vector (bornTable R N)) / Real.log 2 ≤
      vonNeumann N - vonNeumann M := (pinched_information hs.1 hn (basisPair R)).1
  unfold defect quantum mutualBits
  rw [ha,hb]
  linarith only [h,z]

#print axioms pinched_support
#print axioms linear_exact
#print axioms supported_coupling
#print axioms supported_lower

end CQC.Cover.Transport
