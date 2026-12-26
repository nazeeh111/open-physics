import CQC.EdgeScores

/-! Rescaling the two constraints and matching the signed trial observable. -/

noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset CQC.Testing CQC.Testing.Trial CQC.Cover.Boundary
open scoped Matrix ComplexOrder

variable {x z : ℝ}

theorem CapTests.scaled (H : CapTests) {T U V C : Mat B}
    (he : T*T = C) (p : Edge.Biased x z) (hz : z ≠ 0)
    (a : admissible T ((Edge.gain x z / Edge.scale x z) • V) (Edge.orient x • U)) :
    gamma C T (Edge.gain x z • V + (-Edge.scale x z*Edge.orient x) • U +
      (-(Edge.lam*Edge.gain x z*Edge.orient x)/2) • (U*V+V*U)) ≤
      1114/1000*(Edge.gain x z)^2*expect C (V*V) + 30*(Edge.scale x z)^2*expect C (U*U) +
      Edge.lam*Edge.gain x z*z*Edge.orient x*expect C (U*V+V*U) +
      15/1000*(Edge.gain x z)^2*squareTrace V*skew C T U := by
  have ht := H.interpolate p.shift_range.1 p.shift_range.2 a
  unfold comparisonAt at ht
  rw [he,scale_square,scale_square,scale_jordan,tr_scale,skew_scale,(Edge.orient_id x).2] at ht
  have q := p.scale_nonzero hz
  have hb := mul_le_mul_of_nonneg_left ht (sq_nonneg (Edge.scale x z))
  rw [← gamma_scale,mix_scale _ _ q] at hb
  apply hb.trans_eq
  have cost (v w h a b : ℝ) :
      (Edge.scale x z)^2 * (1114/1000*( (Edge.gain x z/Edge.scale x z)^2 * v) +
      30*(1*w) + Edge.shift x z*(Edge.gain x z/Edge.scale x z * Edge.orient x * h) +
      15/1000*((Edge.gain x z/Edge.scale x z)^2*a)*(1*b)) =
      1114/1000*(Edge.gain x z)^2*v + 30*(Edge.scale x z)^2*w +
      Edge.lam*Edge.gain x z*z*Edge.orient x*h + 15/1000*(Edge.gain x z)^2*a*b := by
    rw [show Edge.lam*Edge.gain x z*z = Edge.shift x z*Edge.scale x z*Edge.gain x z by
      rw [p.shift_scale]; ring]
    field_simp
    ring
  exact cost (expect C (V*V)) (expect C (U*U))
    (expect C (U*V+V*U)) (squareTrace V) (skew C T U)

theorem support_input (p : Edge.Biased x z) :
    ∃ l m : ℝ, ∀ u v : ℝ, u^2+v^2 < 1 →
      corrected (79/100) x z + l*(u-x) + m*(v-z) +
        2*Edge.price x z*(u-x)*(v-z) + (38*(Edge.price x z)^2)*(u-x)^2 ≤
          corrected (79/100) u v := by
  refine ⟨Edge.priceU x z,Edge.priceV x z,fun u v hd => ?_⟩
  rw [cost_agrees,cost_agrees]
  exact Edge.minorant p.large p.disk hd

variable {Q R : Setting} {M : Mat AB}

theorem cap_signal (hp : unbiased Q.first R.first) (hi : Interior M)
    (p : Edge.Biased (mean (bornTable Q M)) (mean (bornTable R M))) :
    let x := mean (bornTable Q M)
    let z := mean (bornTable R M)
    let U := centeredScore Q M
    let V := centeredScore R M
    (1-Edge.c*(Edge.trialJ x z)^2/3)*variance (bornTable R M) +
      38*(Edge.price x z)^2*variance (bornTable Q M) -
      (Edge.c*Edge.trialJ x z*z/3)*expect (redB M) (U*V+V*U) -
      gamma (redB M) (qroot (redB M)) (Edge.gain x z • V + (-Edge.scale x z*Edge.orient x) • U +
       (-(Edge.lam*Edge.gain x z*Edge.orient x)/2) • (U*V+V*U)) ≤
      2*(Real.log 2*defect Q R M) := by
  have h := cap_trial hp hi _ _ (Edge.trialJ (mean (bornTable Q M)) (mean (bornTable R M))) (support_input p)
  dsimp only at h ⊢
  have e : mean (bornTable R M)^2 < 1 := by linarith only [p.disk,sq_nonneg (mean (bornTable Q M))]
  rw [d_agrees e,mul_assoc (2:ℝ) (Real.log 2)] at h
  obtain ⟨a,b,c',_⟩ := p.substitute
  unfold Edge.c at a b c' ⊢
  rw [a,b,c'] at h
  exact h

end CQC.Cover.Physical.Bloch
