import CQC.TrialLabel

/-! The Simpson price is positive semidefinite on Hermitian
matrices. Its polarization needs no choice of a spectral basis. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix CQC.Testing CQC.Testing.Trial
open scoped Matrix ComplexOrder

def pricing (C H : Mat B) := gamma C (qroot C) H

def bil (C H K : Mat B) := (pricing C (H+K)-pricing C H-pricing C K)/2

def square (C H : Mat B) := expect C (H*H)

theorem qroot_psd {C : Mat B} (hc : C.PosSemidef) : (qroot C).PosSemidef := by
  rw [qroot,dif_pos hc.isHermitian]
  exact inFrame_psd _ (posSemidef_diagonal_iff.mpr fun i =>
    Complex.le_def.mpr ⟨Real.sqrt_nonneg _,rfl⟩)

theorem square_nonneg {C H : Mat B} (hc : C.PosSemidef) (hh : H.IsHermitian) :
    0 ≤ square C H := by
  have h := CentralMatrix.hs_nonneg (H*qroot C)
  rwa [square_weight hh (qroot_star hc),qroot_square hc] at h

theorem sk_nonneg {C H : Mat B} (hc : C.PosSemidef) (hh : H.IsHermitian) :
    0 ≤ skew C (qroot C) H := by
  have h := skew_nonneg hh (qroot_star hc)
  rwa [qroot_square hc] at h

theorem price_le {C H : Mat B} (hc : C.PosSemidef) (hh : H.IsHermitian) :
    pricing C H ≤ square C H := by
  rw [pricing,gamma,square]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sk_nonneg hc hh))

theorem sandwiched {T H : Mat B} (ht : T.PosSemidef) (hh : H.IsHermitian) :
    0 ≤ (trace (T*H*T*H)).re := by
  let R := qroot T
  have hr : R.IsHermitian := qroot_star ht
  have h2 : R*R = T := qroot_square ht
  have a : (R*H*R).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hr.eq,hh.eq,Matrix.mul_assoc]
  have b := CentralMatrix.hs_nonneg (R*H*R)
  rw [CentralMatrix.hs,a.eq] at b
  have he : trace (R*H*R*(R*H*R)) = trace (T*H*T*H) := by
    rw [← Matrix.mul_assoc (R*H*R) (R*H),trace_mul_comm _ R,← h2]
    simp only [Matrix.mul_assoc]
  rwa [he] at b

theorem price_nonneg {C H : Mat B} (hc : C.PosSemidef) (hh : H.IsHermitian) :
    0 ≤ pricing C H := by
  have h := square_nonneg hc hh
  rw [square] at h
  rw [pricing,gamma,skew]
  linarith only [h,sandwiched (qroot_psd hc) hh]

theorem bil_formula (C H K : Mat B) :
    bil C H K = (expect C (H*K+K*H) +
      2*((trace (qroot C*H*qroot C*K)).re + (trace (qroot C*K*qroot C*H)).re))/6 := by
  simp only [bil,pricing,gamma,skew,Matrix.mul_add,Matrix.add_mul,exp_add,trace_add,Complex.add_re]
  ring

theorem bil_comm (C H K : Mat B) : bil C H K = bil C K H := by
  rw [bil,bil,add_comm H]
  ring

theorem bil_add (C H K L : Mat B) : bil C H (K+L) = bil C H K + bil C H L := by
  simp only [bil_formula,Matrix.mul_add,Matrix.add_mul,exp_add,trace_add,Complex.add_re]
  ring

theorem bil_scale (C H K : Mat B) (a : ℝ) : bil C H (a • K) = a*bil C H K := by
  simp only [bil_formula,Matrix.mul_smul,Matrix.smul_mul,exp_add,exp_scale,
    trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem price_scale (C H : Mat B) (a : ℝ) : pricing C (a • H) = a^2*pricing C H :=
  gamma_scale _ _ _ _

theorem price_sum (C H K : Mat B) :
    pricing C (H+K) = pricing C H + 2*bil C H K + pricing C K := by
  rw [bil]; ring

theorem price_diff (C H K : Mat B) :
    pricing C (H-K) = pricing C H - 2*bil C H K + pricing C K := by
  rw [show H-K = H+(-1:ℝ) • K by rw [neg_one_smul,sub_eq_add_neg],price_sum,bil_scale,
    price_scale]
  ring

theorem price_weight {C H K : Mat B} (hc : C.PosSemidef)
    (hh : H.IsHermitian) (hk : K.IsHermitian) :
    pricing C (H+K) ≤ 277/200*pricing C H+(1+200/77)*pricing C K := by
  have ha : ((77/200:ℝ) • H-K).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,hh.eq,hk.eq]
  have h := price_nonneg hc ha
  rw [price_diff,price_scale,bil_comm,bil_scale,bil_comm C K H] at h
  rw [price_sum]
  linarith only [h]

end CQC.Cover.Physical.Bloch
