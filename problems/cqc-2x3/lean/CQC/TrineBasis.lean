import CQC.TrinePolynomial
import CQC.CoverState

/-! The two rows of a qutrit change of basis supply the two moments
needed for the entropy estimate. All phases and row choices are free. -/
open Matrix Finset CQC.Cover.Physical
open scoped ComplexConjugate
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2400000

theorem unit_three (a b c : ℂ) (ha : Complex.normSq a=1) (hb : Complex.normSq b=1)
    (hc : Complex.normSq c=1) (hz : a+b+c=0) : Angles a.re b.re c.re := by
  have h : a*b+b*c+c*a = 0 := by
    calc
      a*b+b*c+c*a = a*b*(c*conj c)+b*c*(a*conj a)+c*a*(b*conj b) := by
        rw [Complex.mul_conj,Complex.mul_conj,Complex.mul_conj,hc,ha,hb]
        simp
      _ = a*b*c*(conj a+conj b+conj c) := by ring
      _ = 0 := by rw [← map_add,← map_add,hz,map_zero,mul_zero]
  have sq : a*a+b*b+c*c=0 := by
    linear_combination (a+b+c)*hz - 2*h
  have x := congrArg Complex.re sq
  rw [Complex.normSq_apply] at ha hb hc
  simp only [Complex.add_re,Complex.mul_re,Complex.zero_re] at x
  exact ⟨by simpa only [Complex.add_re,Complex.zero_re] using congrArg Complex.re hz,
    by linarith only [x,ha,hb,hc]⟩

def phase (κ : ℂ) (W : Mat B) (i j k : B) :=
  κ * 3 * (W i k * conj (W j k))

theorem qutrit {Q R : Setting} (hp : paired Q R)
    {i j : B} (hne : i ≠ j) {κ : ℂ} (hκ : Complex.normSq κ=1) :
    let W := star (Q.second : Mat B) * (R.second : Mat B)
    Angles (phase κ W i j 0).re (phase κ W i j 1).re (phase κ W i j 2).re := by
  intro W
  have flat (k l : B) : Complex.normSq (W k l) = 1/3 := by
    simpa only [B,Fintype.card_fin,Nat.cast_ofNat] using hp.2 k l
  have n (k) : Complex.normSq (phase κ W i j k) = 1 := by
    rw [phase,map_mul,map_mul,map_mul,hκ,Complex.normSq_conj,flat,flat]
    norm_num [Complex.normSq_apply]
  have h : W * star W = 1 := by
    dsimp [W]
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

#print axioms unit_three
#print axioms qutrit
end CQC.Trine
