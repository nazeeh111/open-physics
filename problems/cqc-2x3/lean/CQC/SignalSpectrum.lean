import CQC.TwoSignals
import CQC.PlaneLaw

/-! A two-point spectral formula with any number of zero eigenvalues.
The polynomial equation restricts the nonzero spectrum. Interpolating
the logarithm at the two possible values avoids counting multiplicities
and treats repeated values and zero without a division by an eigenvalue. -/
noncomputable section
namespace CQC.TwoSignals
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 4000000

theorem two_points (a b : ℝ) :
    ∃ c d : ℝ, Real.log a = c + d*a ∧ Real.log b = c + d*b := by
  by_cases h : a = b
  · exact ⟨Real.log b,0,by simp [h],by simp⟩
  let d := (Real.log a - Real.log b)/(a-b)
  refine ⟨Real.log a-d*a,d,by ring,?_⟩
  have e : d*(a-b) = Real.log a - Real.log b := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  linarith only [e]

theorem spectral_pair {ι : Type*} [Fintype ι] {l : ι → ℝ} {a b : ℝ}
    (ht : ∑ i, l i = a+b) (ht2 : ∑ i, (l i)^2 = a^2+b^2)
    (h : ∀ i, l i = 0 ∨ l i = a ∨ l i = b) :
    CQC.Entropy.entropy l = -(a * Real.log a + b * Real.log b) := by
  obtain ⟨c,d,e,f⟩ := two_points a b
  have g (i : ι) : l i * Real.log (l i) = c*l i + d*(l i)^2 := by
    rcases h i with u | u | u
    · rw [u]; ring
    · rw [u,e]; ring
    · rw [u,f]; ring
  unfold CQC.Entropy.entropy
  simp only [g,sum_add_distrib,← mul_sum,ht,ht2]
  rw [e,f]
  ring

theorem binary_spectrum {ι : Type*} [Fintype ι] {l : ι → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (ht : ∑ i, l i = 1) (ht2 : ∑ i, (l i)^2 = (1+s)/2)
    (h : ∀ i, (l i)^3 - (l i)^2 + (1-s)/4*l i = 0) :
    CQC.Entropy.bits l = 1 - CQC.Hidden.energy s / (2*Real.log 2) := by
  let x := Real.sqrt s
  have hx : x^2 = s := Real.sq_sqrt hs
  let a := (1+x)/2
  let b := (1-x)/2
  have ht' : ∑ i, l i = a+b := by rw [ht]; unfold a b; ring
  have hu : ∑ i, (l i)^2 = a^2+b^2 := by rw [ht2,← hx]; unfold a b; ring
  have roots (i : ι) : l i = 0 ∨ l i = a ∨ l i = b := by
    have e : l i * ((l i-a)*(l i-b)) = 0 := by
      unfold a b
      linear_combination h i - l i / 4 * hx
    simpa only [mul_eq_zero, sub_eq_zero] using e
  have profile : CQC.Entropy.entropy l = CQC.Entropy.entropy (law x) := by
    rw [spectral_pair ht' hu roots]
    simp [CQC.Entropy.entropy,Fin.sum_univ_two,law,signAt,a,b,sub_eq_add_neg]
  rw [CQC.Entropy.bits,profile,Bloch.law_entropy,hx]
  have k := Real.log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Mat ι}

theorem evaluated {s : ℝ} (hs : 0 ≤ s) (hM : M.IsHermitian)
    (ht : trace M = 1) (ht2 : trace (M*M) = (((1+s)/2 : ℝ) : ℂ))
    (h : M*M*M - M*M + ((1-s)/4 : ℝ) • M = 0) :
    vonNeumann M = 1 - CQC.Hidden.energy s / (2*Real.log 2) := by
  let U := hM.eigenvectorUnitary
  let l := hM.eigenvalues
  have e : coordinates U M = diagR l := canonical hM
  have f : observed U M = l := observed_spectrum (canonical hM)
  have tr : ∑ i, l i = 1 := by
    rw [← f,observed_total,ht,Complex.one_re]
  have tr2 : ∑ i, (l i)^2 = (1+s)/2 := by
    have k := observed_total U (M*M)
    rw [ht2,Complex.ofReal_re] at k
    refine Eq.trans ?_ k
    refine sum_congr rfl fun i _ => ?_
    rw [observed,coordinates_mul,e,diagR,diagonal_mul_diagonal,diagonal_apply_eq]
    simp [sq]
  have roots (i : ι) : (l i)^3 - (l i)^2 + (1-s)/4*l i = 0 := by
    have m : coordinates U (M*M*M) - coordinates U (M*M) +
        ((1-s)/4 : ℝ) • coordinates U M = 0 := by
      have z := congrArg (coordinates U) h
      simpa only [coordinates, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_zero,Matrix.zero_mul] using z
    rw [coordinates_mul,coordinates_mul,e] at m
    have t := congrArg (fun A : Mat ι => A i i) m
    simp only [sub_apply,add_apply,zero_apply,diagR,diagonal_mul_diagonal,diagonal_apply_eq,
      Matrix.smul_apply,Complex.real_smul] at t
    apply Complex.ofReal_injective
    push_cast at t ⊢
    simp only [pow_succ,pow_zero,one_mul]
    exact t
  rw [entropy_eq hM (canonical hM)]
  exact binary_spectrum hs tr tr2 roots

end CQC.TwoSignals
#print axioms CQC.TwoSignals.two_points
#print axioms CQC.TwoSignals.spectral_pair
#print axioms CQC.TwoSignals.binary_spectrum
#print axioms CQC.TwoSignals.evaluated
