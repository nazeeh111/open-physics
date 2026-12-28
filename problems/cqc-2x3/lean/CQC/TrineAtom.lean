import CQC.PlaneSpin
import CQC.TrineProjection
import CQC.TiltTable

/-! Entropy of a two-dimensional block, including weight zero.
No ordering of the two eigenvalues is assumed. -/
open Matrix CQC.Entropy CQC.Hidden CQC.Cover.Physical
open scoped ComplexConjugate Matrix ComplexOrder
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 2600000

structure Sector where
  weight : ℝ
  m : ℝ
  s : ℝ
  unit : ℂ
  nonneg : 0 ≤ weight
  transverse : 0 ≤ s
  radius : m^2+s^2 ≤ 1
  modulus : Complex.normSq unit = 1

namespace Sector

def kernel (D : Sector) : Mat (Fin 2) :=
  !![((D.weight*((1+D.m)/2) : ℝ) : ℂ), ((D.weight*D.s/2 : ℝ) : ℂ)*D.unit;
     ((D.weight*D.s/2 : ℝ) : ℂ)*conj D.unit, ((D.weight*((1-D.m)/2) : ℝ) : ℂ)]

def H (w u : ℝ) := w*(Real.log 2 - energy u/2)+Tilt.term w

theorem pair_value {p : Fin 2 → ℝ} {w t : ℝ}
    (h₁ : p 0+p 1=w) (h₂ : p 0-p 1=w*t) :
    entropy p = H w (t^2) := by
  have e : entropy p = Tilt.term (p 0) + Tilt.term (p 1) := by
    rw [entropy,Fin.sum_univ_two,Tilt.term,Tilt.term]
    ring
  have u : p 0 = w*((1+t)/2) := by linarith only [h₁,h₂]
  have v : p 1 = w*(1-((1+t)/2)) := by linarith only [h₁,h₂]
  have q := Tilt.atom w ((1+t)/2)
  rw [Tilt.bin_signal] at q
  rw [e,u,v,H]
  linarith only [q]

variable (D : Sector)

theorem diagonal (i : Fin 2) :
    observed 1 D.kernel i =
      if i=0 then D.weight*((1+D.m)/2) else D.weight*((1-D.m)/2) := by
  fin_cases i <;> simp [observed,coordinates,kernel]

theorem mass : Bloch.mass D.kernel = D.weight := by
  rw [Bloch.mass_eq (1 : Frame (Fin 2))]
  simp only [diagonal,if_true,if_neg (show (1:Fin 2) ≠ 0 by decide)]
  ring

theorem difference : Bloch.pol 1 D.kernel = D.weight * D.m := by
  rw [Bloch.pol]
  simp only [diagonal,if_true,if_neg (show (1:Fin 2) ≠ 0 by decide)]
  ring

theorem diagonal_entropy : entropy (observed 1 D.kernel) = H D.weight (D.m^2) :=
  pair_value ((Bloch.mass_eq 1 _).symm.trans D.mass) D.difference

theorem transverse_square :
    4*Complex.normSq (coordinates 1 D.kernel 0 1) = D.weight^2*D.s^2 := by
  have h : coordinates 1 D.kernel 0 1 = ((D.weight*D.s/2 : ℝ) : ℂ)*D.unit := by
    simp [coordinates,kernel]
  rw [h,map_mul,D.modulus,Complex.normSq_ofReal]
  ring

theorem block_entropy (hp : D.kernel.PosSemidef) :
    vonNeumann D.kernel = H D.weight (D.m^2+D.s^2)/Real.log 2 := by
  obtain ⟨U,d,hd,_⟩ := state_spectrum hp
  have sum : d 0 + d 1 = D.weight := by
    have h := Bloch.mass_eq U D.kernel
    rw [D.mass, observed_spectrum hd] at h
    exact h.symm
  have h := Bloch.purity_coord U hp
  have h0 : coordinates U D.kernel 0 1 = 0 := by
    rw [show coordinates U D.kernel = _ from hd]
    simp [diagR,diagonal_apply]
  rw [h0,map_zero,mul_zero,add_zero,Bloch.pol,observed_spectrum hd] at h
  have q := Bloch.purity_coord 1 hp
  rw [D.difference,D.transverse_square] at q
  let t := Real.sqrt (D.m^2+D.s^2)
  have ht : t^2=D.m^2+D.s^2 := Real.sq_sqrt (by positivity)
  have hh : (d 0-d 1)^2=(D.weight*t)^2 := by
    rw [mul_pow,ht]
    linarith only [q,h]
  rw [entropy_eq hp.isHermitian hd,bits]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with e|e
  · rw [pair_value sum e,ht]
  · rw [← mul_neg] at e
    rw [pair_value sum e,neg_sq,ht]

theorem entropy_increase (hp : D.kernel.PosSemidef) :
    bits (observed 1 D.kernel)-vonNeumann D.kernel =
      D.weight*available D.m D.s / Real.log 2 := by
  rw [bits,D.diagonal_entropy,D.block_entropy hp]
  unfold H available
  ring

#print axioms pair_value
#print axioms mass
#print axioms diagonal_entropy
#print axioms block_entropy
#print axioms entropy_increase
end Sector
end CQC.Trine
