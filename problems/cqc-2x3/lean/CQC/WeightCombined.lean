import CQC.WeightJensen
import CQC.WeightOne
import CQC.WeightTwo

/-! The entropy calculation on the qubit columns is unconditional.
For the two-party application we separate the pinching inequality
and the weighted qutrit data processing inequality as hypotheses. -/

noncomputable section
namespace CQC.Hidden.Weights
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {x y z : ℝ}

theorem relative_columns (Q : ClosedLaw ι z x y) :
    76/77*single Q.p Q.u z+23/27*single Q.p Q.v x+23/27*single Q.p Q.w y ≤ chi Q :=
  weights Q (by norm_num) (by norm_num) (by norm_num) relative_good

theorem crossed_columns (Q : ClosedLaw ι z x y) :
    24/25*single Q.p Q.u z+323/359*single Q.p Q.v x+323/359*single Q.p Q.w y ≤ chi Q :=
  weights Q (by norm_num) (by norm_num) (by norm_num) crossed_good

theorem single_nonneg {p u : ι → ℝ} {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) (hm : ∑ i, p i*u i = t)
    (hu : ∀ i, u i^2 ≤ 1) : 0 ≤ single p u t := by
  let W : ClosedLaw ι t 0 0 := {
    p := p, u := u, v := fun _ => 0, w := fun _ => 0
    pos := hp, mass := h, first := hm
    second := by simp
    third := by simp
    ball := fun i => by simpa using hu i }
  have hr := relative_columns W
  have hχ : chi W = single p u t := by
    simpa only [chi,W,zero_pow (by decide : 2 ≠ 0),add_zero] using (single_eq p u t).symm
  rw [hχ] at hr
  have h₀ : single p (fun _ => 0) 0 = 0 := by simp [single,CQC.MomentLift.g]
  change 76/77*single p u t+23/27*single p (fun _ => 0) 0+
    23/27*single p (fun _ => 0) 0 ≤ single p u t at hr
  linarith only [h₀,hr]

theorem last_nonneg (Q : ClosedLaw ι z x y) : 0 ≤ single Q.p Q.w y :=
  single_nonneg Q.pos Q.mass Q.third (fun i => by
    linarith only [Q.ball i,sq_nonneg (Q.u i),sq_nonneg (Q.v i)])

def matched (Q : ClosedLaw ι z x y) (R : ClosedLaw κ x z y) :=
  single R.p R.u x+single Q.p Q.u z

def crossed (Q : ClosedLaw ι z x y) (R : ClosedLaw κ x z y) :=
  single Q.p Q.v x+single R.p R.v z

def third (Q : ClosedLaw ι z x y) (R : ClosedLaw κ x z y) :=
  single Q.p Q.w y+single R.p R.w y

def Trade (r q h : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a+b-2*a*b/3 ≤ 1 → a*r+b*q ≤ h

structure Inputs (Q : ClosedLaw ι z x y) (R : ClosedLaw κ x z y) (I hX hZ : ℝ) : Prop where
  qutritX : Trade (single R.p R.u x) (single Q.p Q.v x) hX
  qutritZ : Trade (single Q.p Q.u z) (single R.p R.v z) hZ
  pinchX : hX + chi Q - single Q.p Q.v x ≤ I
  pinchZ : hZ + chi R - single R.p R.v z ≤ I

variable {Q : ClosedLaw ι z x y} {R : ClosedLaw κ x z y} {I hX hZ : ℝ}

theorem relative_bound (H : Inputs Q R I hX hZ) :
    10861/11242*matched Q R+23/54*third Q R ≤ I := by
  have h₁ := H.qutritX (69/73) (4/27) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := H.qutritZ (69/73) (4/27) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold matched third
  linarith only [relative_columns Q,relative_columns R,h₁,h₂,H.pinchX,H.pinchZ]

theorem crossed_bound (H : Inputs Q R I hX hZ) :
    452/525*matched Q R+4269/22258*crossed Q R+323/718*third Q R ≤ I := by
  have h₁ := H.qutritX (16/21) (15/31) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := H.qutritZ (16/21) (15/31) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  unfold matched crossed third
  linarith only [crossed_columns Q,crossed_columns R,h₁,h₂,H.pinchX,H.pinchZ]

theorem from_third (H : Inputs Q R I hX hZ)
    (h : 2*matched Q R ≤ 25*third Q R) :
    matched Q R + 1391/7588350*matched Q R ≤ I := by
  linarith only [relative_bound H,h]

theorem from_crossed (H : Inputs Q R I hX hZ)
    (h : 29*matched Q R ≤ 40*crossed Q R) :
    matched Q R + 433/93483600*matched Q R ≤ I := by
  have h₀ : 0 ≤ third Q R := add_nonneg (last_nonneg Q) (last_nonneg R)
  linarith only [crossed_bound H,h,h₀]

end CQC.Hidden.Weights
