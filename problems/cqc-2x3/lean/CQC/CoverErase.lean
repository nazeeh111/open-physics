import CQC.CoverInformation

/-! Erasing one component of an unnormalized qubit block is an exact pinching.
For a fair average the erased blocks still sum to the original marginal. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary

def eraseAxis (U : Frame A) (L : Mat A) : Mat A :=
  L - ((observed U L 0 - observed U L 1)/2) • axis U

theorem erase_coordinates (U V : Frame A) (L : Mat A) :
    coordinates V (eraseAxis U L) = coordinates V L -
      ((observed U L 0 - observed U L 1)/2) • coordinates V (axis U) := by
  rw [eraseAxis,coordinates,Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul]
  rfl

theorem erase_uniform (U : Frame A) (L : Mat A) (i : A) :
    observed U (eraseAxis U L) i = (trace L).re / 2 := by
  rw [← observed_total U,Fin.sum_univ_two]
  have h : coordinates U (axis U) = signs := axis_in_frame U
  simp only [observed,erase_coordinates,h,sub_apply,smul_apply,Complex.sub_re,
    Complex.smul_re,score_into_signs,Complex.ofReal_re,smul_eq_mul]
  fin_cases i <;> norm_num [signAt] <;> ring

theorem erase_other {U V : Frame A} (hp : unbiased V U) (L : Mat A) :
    observed V (eraseAxis U L) = observed V L := by
  funext i
  have h : coordinates V (axis U) i i = 0 := zero_diagonal hp i
  rw [observed,erase_coordinates,sub_apply,smul_apply,h,smul_zero,sub_zero]
  rfl

theorem total_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Frame ι) (M : Mat ι) :
    trace (coordinates U M) = trace M := by
  rw [coordinates,trace_mul_cycle,onto,one_mul]

theorem erase_pinched {U V : Frame A} {L : Mat A} (hp : unbiased V U)
    (hl : L.PosSemidef) : Pinched L (eraseAxis U L) := by
  let N := eraseAxis U L
  have hn : N.IsHermitian := by
    apply hl.isHermitian.sub
    change star (_ • axis U) = _
    rw [star_smul, show star (axis U) = axis U from axis_hermitian U, star_trivial]
  have ht : trace (N * axis U) = 0 := by
    rw [← total_coordinates U,coordinates_mul,show coordinates U (axis U) = signs
      from axis_in_frame U]
    have h (i : A) : coordinates U N i i = ((trace L).re / 2 : ℝ) := by
      rw [← erase_uniform U L i]
      have hc : (coordinates U N).IsHermitian := by
        change star (coordinates U N) = _
        rw [coordinates,Matrix.star_mul,Matrix.star_mul,star_star,
          show star N = N from hn,Matrix.mul_assoc]
      exact (Complex.conj_eq_iff_re.mp (hc.apply i i)).symm
    simp only [trace, Fin.sum_univ_two, diag_apply, signs, mul_diagonal, h]
    simp
  let W := hn.eigenvectorUnitary
  let u := hn.eigenvalues
  have hs : coordinates W N = diagR u := canonical hn
  by_cases he : u 0 = u 1
  · have hd : diagR u = (u 0 : ℂ) • (1 : Mat A) := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [diagR,diagonal_apply,one_apply,he]
    have hu : N = (u 0 : ℂ) • (1 : Mat A) := by
      rw [← inFrame_coordinates W N,hs,hd,inFrame,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,onto]
    have hv : coordinates V N = diagR u := by
      rw [hu,hd,coordinates,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,isometry]
    refine ⟨V,?_⟩
    have hb := observed_spectrum (show Resolves N V u from hv)
    rw [← erase_other hp L]
    change coordinates V N = diagR (observed V N)
    rw [hv,hb]
  have ht' : coordinates W (axis U) 0 0 + coordinates W (axis U) 1 1 = 0 := by
    simpa only [trace,Fin.sum_univ_two,diag_apply] using
      (total_coordinates W (axis U)).trans (axis_trace U)
  rw [← total_coordinates W,coordinates_mul,hs] at ht
  simp only [diagR,trace,Fin.sum_univ_two,diag_apply,diagonal_mul] at ht
  have hz : coordinates W (axis U) 0 0 = 0 := by
    have h0 : ((u 0 : ℂ) - (u 1 : ℂ)) * coordinates W (axis U) 0 0 = 0 := by
      linear_combination ht - (u 1 : ℂ) * ht'
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr
      (fun h => he (Complex.ofReal_injective h)))
  have hz' : coordinates W (axis U) 1 1 = 0 := by simpa only [hz,zero_add] using ht'
  have hD : observed W L = u := by
    have h (i : A) : coordinates W (axis U) i i = 0 := by
      fin_cases i
      · exact hz
      · exact hz'
    funext i
    have hi := congrFun (observed_spectrum (show Resolves N W u from hs)) i
    simpa only [N,observed,erase_coordinates,sub_apply,smul_apply,h,smul_zero,sub_zero] using hi
  exact ⟨W,by rw [hD]; exact hs⟩

theorem uniform_law {Q : Setting} {M : Mat AB} (hs : State M)
    (hf : mean (bornTable Q M) = 0) (i : A) :
    observed Q.first (redA M) i = 1/2 := by
  have h : observed Q.first (redA M) 0 - observed Q.first (redA M) 1 = 0 := by
    rw [← row_law]
    simpa only [firstMarg,mean,Finset.sum_sub_distrib] using hf
  have e := observed_total Q.first (redA M)
  rw [Fin.sum_univ_two,redA_trace,hs.2,Complex.one_re] at e
  fin_cases i <;> dsimp <;> linarith

theorem erased_total {Q : Setting} {M : Mat AB} (hs : State M)
    (hf : mean (bornTable Q M) = 0) (V : Frame B) :
    ∑ j, eraseAxis Q.first (condA V M j) = redA M := by
  have h (i : A) : ∑ j, observed Q.first (condA V M j) i = 1/2 := by
    rw [← Finset.sum_apply, ← observed_sum,condA_total,uniform_law hs hf]
  simp only [eraseAxis,Finset.sum_sub_distrib,← Finset.sum_smul,← Finset.sum_div,
    condA_total,h,sub_self,zero_div,zero_smul,sub_zero]

end CQC.Cover.Physical
