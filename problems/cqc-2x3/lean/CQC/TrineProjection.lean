import CQC.HiddenComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! A finite ensemble of points with a common axial component.
Remove the transverse component orthogonal to the measured plane.
The resulting ensemble has the same binary table. Here the entropy
inequality is obtained from the closed-coordinate theorem by taking
its first coordinate identically zero. -/
open Finset CQC.Hidden
noncomputable section
namespace CQC.Trine

set_option maxHeartbeats 3000000

def readout (m s x y u : ℝ) := m*x+s*y*u
def unused (m s x y u : ℝ) := m*y-s*x*u

theorem rotation (m s u : ℝ) {x y : ℝ} (h : x^2+y^2=1) :
    readout m s x y u ^ 2 + unused m s x y u ^ 2 = m^2+s^2*u^2 := by
  unfold readout unused
  linear_combination (m^2+s^2*u^2)*h

/-- A projective readout of any such ensemble. The inputs are normalized
weights and centered transverse projections in the interval [-1,1]. -/
theorem projection {ι : Type*} [Fintype ι] {p c : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hc : ∑ i, p i*c i = 0) (hb : ∀ i, c i^2 ≤ 1)
    {m s x y : ℝ} (hr : m^2+s^2 ≤ 1) (hx : x^2+y^2 = 1) :
    holevo p (fun i => readout m s x y (c i)^2) ((m*x)^2) ≤
    holevo p (fun i => m^2+s^2*(c i)^2) (m^2) := by
  let Q : ClosedLaw ι 0 (m*x) (m*y) :=
    { p := p
      u := fun _ => 0
      v := fun i => readout m s x y (c i)
      w := fun i => unused m s x y (c i)
      pos := hp
      mass := hm
      first := by simp
      second := by
        simp only [readout,mul_add,mul_left_comm (p _) (s*y),sum_add_distrib,
          ← sum_mul,← mul_sum,hc,hm,mul_zero,add_zero,one_mul]
      third := by
        simp only [unused,mul_sub,mul_left_comm (p _) (s*x),sum_sub_distrib,
          ← sum_mul,← mul_sum,hc,hm,mul_zero,sub_zero,one_mul]
      ball := by
        intro i
        rw [zero_pow (by decide : 2 ≠ 0),zero_add,rotation _ _ _ hx]
        linarith only [hr,mul_le_of_le_one_right (sq_nonneg s) (hb i)] }
  have h := discarded_coordinate Q
  have e : (m*x)^2+(m*y)^2=m^2 := by
    rw [mul_pow,mul_pow,← mul_add,hx,mul_one]
  simp only [Q,zero_pow (by decide : 2 ≠ 0),zero_add,rotation _ _ _ hx,e] at h
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr cStar_lt)
  linarith only [h]

def visible (m s x y u v w : ℝ) :=
  (energy (readout m s x y u ^ 2)+energy (readout m s x y v ^ 2)+
   energy (readout m s x y w ^ 2)-3*energy ((m*x)^2))/6

def available (m s : ℝ) := (energy (m^2+s^2)-energy (m^2))/2

theorem three {m s x y u v w : ℝ} (hr : m^2+s^2 ≤ 1) (hx : x^2+y^2=1)
    (hc : u+v+w=0) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) (hw : w^2 ≤ 1) :
    6*visible m s x y u v w ≤
    energy (m^2+s^2*u^2)+energy (m^2+s^2*v^2)+energy (m^2+s^2*w^2)-3*energy (m^2) := by
  let p : Fin 3 → ℝ := fun _ => 1/3
  let c : Fin 3 → ℝ := ![u,v,w]
  have hm : ∑ i, p i = 1 := by norm_num [p,Fin.sum_univ_three]
  have hz : ∑ i, p i*c i = 0 := by
    simp [c,p,Fin.sum_univ_three]
    linarith only [hc]
  have hb : ∀ i, c i^2 ≤ 1 := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have q := projection (p := p) (fun _ => by norm_num [p]) hm hz hb hr hx
  simp [holevo,c,p,Fin.sum_univ_three] at q
  unfold visible
  linarith only [q]

#print axioms rotation
#print axioms projection
#print axioms three
end CQC.Trine
