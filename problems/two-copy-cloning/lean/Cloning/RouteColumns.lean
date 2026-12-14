import Cloning.Weighted

/-! # Local unitary decoding of two nonorthogonal pairings -/
namespace Cloning.Game.Triangle
open Matrix
open Cloning.Circuit (Local)
noncomputable section

def point (x : Q) (r : Q) : Local := if x=0 then (0,r,0) else (r,0,0)

def port (x : Q) : Matrix Local Q ℂ :=
  fun i r => if i = point x r then 1 else 0

def signal (t : ℝ) (x : Q) : Matrix Local Q ℂ := fun i r =>
  let f := i.2.2
  let p := if x = 0 then i.1 else i.2.1
  let q := if x = 0 then i.2.1 else i.1
  (if p=f ∧ q=r then ↑t else 0) + (if p=r ∧ q=f then 1 else 0)

theorem point_inj (x : Q) : Function.Injective (point x) := by
  intro i j h
  by_cases h0 : x=0 <;> simpa [point,h0] using h

theorem port_isometry (x : Q) : (port x)ᴴ * port x = 1 := by
  ext p q
  simp [Matrix.mul_apply,port,Matrix.one_apply,(point_inj x).eq_iff,eq_comm]

set_option maxHeartbeats 800000 in
theorem signal_inner (t : ℝ) (x : Q) :
    (signal t x)ᴴ * signal t x = Complex.ofReal (2*(t^2+t+1)) • (1 : Mat Q) := by
  have qtwo : ∀ r : Q, r=0 ∨ r=1 := by decide
  ext i j
  by_cases x0 : x=0 <;>
    rcases qtwo i with rfl | rfl <;> rcases qtwo j with rfl | rfl <;>
    norm_num [signal,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,x0,Matrix.one_apply] <;> ring

theorem decode (t : ℝ) (x : Q) :
    ∃ (U : Mat Local) (v : ℂ), reversible U ∧ U * signal t x = v • port x := by
  let v : ℂ := ↑(Real.sqrt (2*(t^2+t+1)))
  have z : (0:ℝ) < 2*(t^2+t+1) := by nlinarith [sq_nonneg (t+1/2)]
  have h : v^2 = Complex.ofReal (2*(t^2+t+1)) := by
    unfold v
    rw [← Complex.ofReal_pow,Real.sq_sqrt z.le]
  have vs : star v = v := by simp [v]
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z).ne'
  have hU : (v⁻¹ • signal t x)ᴴ * (v⁻¹ • signal t x) = 1 := by
    rw [conjTranspose_smul,star_inv₀,vs,Matrix.smul_mul,Matrix.mul_smul,
      signal_inner,← h,smul_smul,smul_smul,sq,mul_assoc,inv_mul_cancel_left₀ hv,inv_mul_cancel₀ hv,one_smul]
  obtain ⟨U,u,k⟩ := extendColumns _ _ hU (port_isometry x)
  refine ⟨U,v,u,?_⟩
  rw [← k,Matrix.mul_smul,smul_inv_smul₀ hv]

end
end Cloning.Game.Triangle
