import CQC.TrineCurvature
import CQC.TrineProjection

/-! Sharp binary information bounds for three equiprobable signals
on the same latitude. The observable can be tilted relative to the
axis of the three signals. Entropy values in this file are in nats. -/
open CQC.Hidden
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2200000

def retained (m s : ℝ) :=
  (energy (m^2+s^2)-energy (m^2+s^2/4))/3

def floorAt (s : ℝ) := (energy (s^2)-energy (s^2/4))/3

variable {m s x y u v w : ℝ}

theorem sharp (h : Angles u v w) (hr : m^2+s^2 ≤ 1) (hx : x^2+y^2=1) :
    retained m s ≤ available m s - visible m s x y u v w := by
  have p := three hr hx h.center h.bound h.turn.bound h.turn.turn.bound
  have q := h.maximum (sq_nonneg m) (sq_nonneg s) hr
  unfold available retained
  linarith only [p,q]

theorem half (h : Angles u v w) (hr : m^2+s^2 ≤ 1) (hx : x^2+y^2=1) :
    visible m s x y u v w + s^4/96 ≤ available m s/2 := by
  have p := sharp h hr hx
  unfold available retained at p
  unfold available
  linarith only [p,bend_quarter (sq_nonneg m) (sq_nonneg s) hr]

theorem coherence (h : Angles u v w) (hr : m^2+s^2 ≤ 1) (hx : x^2+y^2=1) :
    floorAt s ≤ available m s - visible m s x y u v w := by
  refine le_trans ?_ (sharp h hr hx)
  unfold retained floorAt
  exact div_le_div_of_nonneg_right (translate (sq_nonneg m) (sq_nonneg s) hr) (by norm_num)

theorem equator (s : ℝ) :
    available 0 s - visible 0 s 0 1 1 (-1/2) (-1/2) = floorAt s := by
  have hu : readout 0 s 0 1 1 = s := by unfold readout; ring
  have hv : readout 0 s 0 1 (-1/2) ^ 2 = s^2/4 := by unfold readout; ring
  simp only [available,visible,hu,hv,zero_mul,zero_pow (by decide : 2≠0),
    zero_add,floorAt]
  ring

theorem general_gap {J IR h₀ : ℝ} (IQ : ℝ)
    (h : Angles u v w) (hr : m^2+s^2 ≤ 1) (hx : x^2+y^2=1)
    (hs : J = h₀ + available m s) (ht : IR = visible m s x y u v w) :
    (h₀-IQ) + retained m s ≤ J-IQ-IR ∧
    (h₀-IQ) + available m s/2 + s^4/96 ≤ J-IQ-IR ∧
    (h₀-IQ) + floorAt s ≤ J-IQ-IR := by
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,ht,sharp h hr hx]
  · linarith only [hs,ht,half h hr hx]
  · linarith only [hs,ht,coherence h hr hx]

#print axioms sharp
#print axioms half
#print axioms coherence
#print axioms equator
#print axioms general_gap
end CQC.Trine
