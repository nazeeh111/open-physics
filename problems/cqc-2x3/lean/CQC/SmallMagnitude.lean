import CQC.SmallScoreSize
import CQC.SmallForm

/-! The two operator bounds with the constants of Appendix B.
The expansion for J is in the original, uncentered score operators. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

theorem shift_size (Q : Setting) {M : Mat AB} (hm : M.PosSemidef)
    (hx : |mean (bornTable Q M)| ≤ 1/5) {l g : ℝ} (hb : MomentCost.box l g) :
    Size (shiftScore (centeredScore Q M) (mean (bornTable Q M)) l) (201/200) := by
  let x := mean (bornTable Q M)
  have e : shiftScore (centeredScore Q M) x l = readScore Q M + ((l-1)*x) • 1 := by
    show readScore Q M - x • (1:Mat B) + (l*x) • 1 = _
    module
  rw [e]
  apply ((read_size Q hm).add (Size.one.scale ((l-1)*x))).weaken
  have ha := sub_nonneg.mpr hb.1
  rw [abs_mul,abs_of_nonneg ha]
  change |x| ≤ 1/5 at hx
  linarith only [mul_le_mul_of_nonneg_left hx ha,hb.2.1]

theorem jordan_size {H K : Mat B} (h : Size H 1) (k : Size K 1) :
    Size (symmProd H K) 1 := by
  exact (((h.mul k).add (k.mul h)).scale (1/2)).weaken (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num)

theorem test_size (Q R : Setting) {M : Mat AB} (hm : M.PosSemidef)
    (hx : |mean (bornTable Q M)| ≤ 1/5) (hz : |mean (bornTable R M)| ≤ 1/5) :
    Size (testJ (centeredScore Q M) (centeredScore R M)
      (mean (bornTable Q M)) (mean (bornTable R M))) (148/1000) := by
  let x := mean (bornTable Q M)
  let z := mean (bornTable R M)
  have ha := read_size Q hm
  have hb := read_size R hm
  have hs := (((((jordan_size ha hb).scale (94/1000)).add
    (ha.scale (99/1000*z))).add (hb.scale (110/1000*x))).add
    (Size.one.scale (-303/1000*x*z)))
  rw [centeredScore,centeredScore,test_expansion]
  apply hs.weaken
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 94/1000),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 99/1000),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 110/1000),
    abs_of_nonpos (by norm_num : (-303:ℝ)/1000 ≤ 0)]
  change |x| ≤ 1/5 at hx
  change |z| ≤ 1/5 at hz
  refine le_trans (le_of_eq ?_) (MomentCost.norm_test (abs_nonneg _) hx hz)
  ring

end CQC.Cover.Physical.Bloch
