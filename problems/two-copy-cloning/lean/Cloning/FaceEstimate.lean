import Cloning.ThreePairs

/-! # From an accepted vector to a lower estimate for a pure input -/
namespace Cloning.Game.Triangle
open Matrix
open Circuit (Index)
open scoped ComplexOrder
noncomputable section

lemma realDot (x y : Index → ℝ) :
    wave x ⬝ᵥ wave y = Complex.ofReal (dot x y) := by
  simp [wave,dotProduct,dot]

lemma waves (x : Index → ℝ) : star (wave x) = wave x := by
  funext i
  simp [wave]

lemma pure_avg (x : Index → ℝ) (L : Mat Index) :
    avg (pure x) L = (wave x ⬝ᵥ L *ᵥ wave x).re := by
  simp only [avg,Matrix.trace,Matrix.diag,Matrix.mul_apply,pure,
    wave,Matrix.mulVec,dotProduct,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma scale_fix {L : Mat Index} {g : Index → ℝ} (hg : L *ᵥ wave g = wave g) (l : ℝ) :
    L *ᵥ wave (l • g) = wave (l • g) := by
  have h : wave (l • g) = (↑l : ℂ) • wave g := by
    ext i
    simp [wave]
  rw [h,Matrix.mulVec_smul,hg]

lemma lower_single {L : Mat Index} (h : projection L) (x g : Index → ℝ)
    (hg : L *ᵥ wave g = wave g) :
    2 * dot x g - dot g g ≤ avg (pure x) L := by
  have hl : L.PosSemidef := by
    simpa only [h.1,h.2] using posSemidef_self_mul_conjTranspose L
  have hd : wave g ⬝ᵥ L *ᵥ wave x = Complex.ofReal (dot x g) := by
    have hw : wave g ᵥ* L = wave g := by
      have ha := congrArg star hg
      simpa only [star_mulVec,h.1,waves] using ha
    rw [dotProduct_mulVec,hw,realDot,dot_comm]
  have hb := (Complex.nonneg_iff.mp (hl.2 (wave x - wave g))).1
  rw [star_sub,waves,waves,Matrix.mulVec_sub,hg,sub_dotProduct,
    dotProduct_sub,dotProduct_sub,hd,realDot,realDot] at hb
  simp only [Complex.sub_re,Complex.ofReal_re] at hb
  rw [pure_avg]
  linarith only [hb]

lemma lower_weighted {L : Mat Index} (h : projection L) (x g : Index → ℝ)
    (hg : L *ᵥ wave g = wave g) (a : ℝ) (ha : 0 < a) :
    2 * dot x g - (1+a) * dot g g ≤ wt a * avg (pure x) L := by
  have e := lower_single h x _ (scale_fix hg (1+a))
  rw [dot_sr,dot_sl,dot_sr] at e
  rw [wt,le_inv_mul_iff₀ (by linarith : 0 < 1+a)]
  linarith only [e]

end
end Cloning.Game.Triangle
