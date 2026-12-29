import CQC.RigidNorm

/-! The real trace of the Jordan associator. A test of the
off-diagonal block now controls the weighted Jordan product
without assuming that the reduced state is well conditioned. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch.Near
open Matrix CQC.Testing CQC.CentralMatrix
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2400000

theorem associator (A V : Mat B) :
    let P := symmProd A V
    let K := P*V - V*P
    (4 : ℝ) • (symmProd V (symmProd A P) - P*P) = A*K-K*A := by
  dsimp only
  simp only [symmProd,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  module

theorem commute_trace (T A K : Mat B) (ht : T.IsHermitian) (ha : A.IsHermitian) :
    trace (T*T*(A*K-K*A)) = trace ((A*T-T*A)ᴴ * (K*T+T*K)) := by
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ht.eq,ha.eq]
  have a : trace (T*T*K*A) = trace (A*T*T*K) := by
    rw [trace_mul_comm (T*T*K)]
    simp only [Matrix.mul_assoc]
  have b : trace ((T*A-A*T)*(K*T)) = trace (T*(T*A-A*T)*K) := by
    rw [← Matrix.mul_assoc,trace_mul_comm ((T*A-A*T)*K),Matrix.mul_assoc]
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc (T*T),trace_sub,a,
    Matrix.mul_add,trace_add,b]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,trace_sub]
  abel

theorem compare_trace (T A V : Mat B) (ht : T.IsHermitian) (ha : A.IsHermitian) :
    let P := symmProd A V
    let K := P*V - V*P
    4*(expect (T*T) (symmProd V (symmProd A P)) - square (T*T) P) =
      (trace ((A*T-T*A)ᴴ * (K*T+T*K))).re := by
  dsimp only
  rw [← commute_trace T A _ ht ha, ← associator A V,Matrix.mul_smul,trace_smul,
    Complex.smul_re,smul_eq_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rfl

theorem lower (T A V : Mat B) (ht : T.IsHermitian) (ha : A.IsHermitian)
    (hv : V.IsHermitian) (sv : Size V (6/5)) (sp : Size (symmProd A V) (3/2)) :
    let P := symmProd A V
    7/8 * square (T*T) P ≤
      expect (T*T) (symmProd V (symmProd A P)) +
        6 * hs (A*T-T*A) + 1/8 * hs (V*T-T*V) := by
  let P := symmProd A V
  let K := P*V - V*P
  have hp : P.IsHermitian := prod_star ha hv
  have bound := sandwich_cost T ht hv hp sv sp
  have e := compare_trace T A V ht ha
  have test := young (A*T-T*A) (K*T+T*K) 48
  have eq : hs (P*T) = square (T*T) P := square_weight hp ht
  have g := hs_nonneg (P*T)
  have h := hs_nonneg (V*T-T*V)
  dsimp only [K,P,square] at bound e test eq g ⊢
  linarith only [e,bound,test,eq,g,h]

end CQC.Cover.Physical.Bloch.Near
#print axioms CQC.Cover.Physical.Bloch.Near.associator
#print axioms CQC.Cover.Physical.Bloch.Near.commute_trace
#print axioms CQC.Cover.Physical.Bloch.Near.compare_trace
#print axioms CQC.Cover.Physical.Bloch.Near.lower
