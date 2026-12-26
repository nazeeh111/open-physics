import CQC.MatrixScore
import CQC.CentralMatrix

/-! Identify the trace expressions with the existing Hilbert--Schmidt
and Jordan estimates. In particular, subtracting a scalar identity
from an observable does not change its skew information. -/
noncomputable section
namespace CQC.Testing
open Matrix CQC.Cover.Physical
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι]

theorem square_weight {H T : Mat ι} (hh : H.IsHermitian) (ht : T.IsHermitian) :
    CentralMatrix.hs (H*T) = expect (T*T) (H*H) := by
  rw [CentralMatrix.hs,conjTranspose_mul,hh.eq,ht.eq,expect,← Matrix.mul_assoc,
    trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem square_cycle (H T : Mat ι) :
    CentralMatrix.cyclic (H*T) = (trace (T*H*T*H)).re := by
  rw [CentralMatrix.cyclic,Matrix.mul_assoc H T,trace_mul_comm H]
  simp only [Matrix.mul_assoc]

theorem gamma_central {H T : Mat ι} (hh : H.IsHermitian) (ht : T.IsHermitian) :
    gamma (T*T) T H = CentralMatrix.gamma H T := by
  rw [CentralMatrix.gamma,square_weight hh ht,square_cycle,gamma,skew]
  ring

theorem skew_central {H T : Mat ι} (hh : H.IsHermitian) (ht : T.IsHermitian) :
    skew (T*T) T H = CentralMatrix.skew H T := by
  have a : (trace (T*H*(H*T))).re = expect (T*T) (H*H) := by
    rw [← square_weight hh ht,CentralMatrix.hs,conjTranspose_mul,hh.eq,ht.eq]
  have b : trace (H*T*(T*H)) = trace (T*H*(H*T)) := trace_mul_comm _ _
  have c : (trace (H*T*(H*T))).re = (trace (T*H*T*H)).re := square_cycle _ _
  have d : trace (T*H*(T*H)) = trace (T*H*T*H) := by rw [← Matrix.mul_assoc]
  rw [skew,CentralMatrix.skew,CentralMatrix.hs,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_mul,hh.eq,ht.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,
    trace_sub,trace_sub,b,d,Complex.sub_re,Complex.sub_re,Complex.sub_re,a,c]
  ring

theorem skew_nonneg {H T : Mat ι} (hh : H.IsHermitian) (ht : T.IsHermitian) :
    0 ≤ skew (T*T) T H := by
  rw [skew_central hh ht,CentralMatrix.skew]
  exact div_nonneg (CentralMatrix.hs_nonneg _) (by norm_num)

theorem shift_skew [DecidableEq ι] {H T : Mat ι} (hh : H.IsHermitian) (ht : T.IsHermitian)
    (z : ℝ) : skew (T*T) T (H-z • 1) = skew (T*T) T H := by
  have hd : (H-z • (1:Mat ι)).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,hh.eq]
  rw [skew_central hd ht,skew_central hh ht,CentralMatrix.skew,CentralMatrix.skew,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,Matrix.mul_one,
    sub_sub_sub_cancel_right]

end CQC.Testing
