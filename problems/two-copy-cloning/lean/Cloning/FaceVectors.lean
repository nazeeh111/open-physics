import Cloning.ThreePairs
import Cloning.RouteColumns

/-! # Accepted vectors for the weighted face 01, 10, 11 -/
namespace Cloning.Game.Triangle
open Matrix
open Circuit (Index Local Free rest good insert)
noncomputable section

def output (x : X) (f : Free → ℂ) : Index → ℂ :=
  fun i => if good x i then f (rest x i) else 0

set_option maxHeartbeats 2000000 in
private theorem inserted : ∀ (x r : X) (f : Free),
    good x (r,insert x r f) = true ∧ rest x (r,insert x r f) = f := by
  decide +kernel

lemma outputFixed (x : X) (f : Free → ℂ) :
    check x *ᵥ output x f = output x f := by
  funext i
  rw [mulVec,dotProduct]
  simp only [Circuit.check_eq]
  by_cases hi : good x i = true
  · rw [Fintype.sum_prod_type]
    simp only [hi,true_and,ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ,
      if_true,output,Circuit.four,(inserted _ _ _).1,(inserted _ _ _).2]
    ring
  · simp [output,hi]

def turn : Equiv.Perm Local where
  toFun := Circuit.flip
  invFun := Circuit.flip
  left_inv _ := rfl
  right_inv _ := rfl

lemma applyGate (p : Equiv.Perm Local) (W : Mat Local)
    (g : Index → ℝ) (r : X) (a b : Local) :
    (both (matrix p) W *ᵥ wave g) (r,a,b) = ∑ i, W b i * ↑(g (r,p a,i)) := by
  simp [Matrix.mulVec,dotProduct,both,matrix,Fintype.sum_prod_type,wave]

lemma enter (A B : X → Mat Local) (x : X) (g : Index → ℝ) (f : Free → ℂ)
    (ha : reversible (A x)) (hb : reversible (B x))
    (h : both (A x) (B x) *ᵥ wave g = output x f) :
    event A B x *ᵥ wave g = wave g := by
  rw [event,pullback,← mulVec_mulVec,← mulVec_mulVec,h,outputFixed,← h,mulVec_mulVec,
    (joint_unitary ha hb).2,one_mulVec]

lemma readR (b : ℝ) (r : X) (i j : Local) :
    (↑(Rvec b (r,i,j)) : ℂ) =
    if i = (r.1,0,0) then signal (2*b) 0 j r.2 else 0 := by
  rcases i with ⟨a,e,h⟩
  rcases j with ⟨u,v,f⟩
  simp only [Rvec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mark,pattern,
    signal,if_true,Prod.mk.injEq]
  split_ifs <;> first | norm_num; done | simp_all [eq_comm]

lemma readS (a : ℝ) (r : X) (i j : Local) :
    (↑(Svec a (r,turn i,j)) : ℂ) =
    if i = (0,r.2,0) then signal (2*a) 1 j r.1 else 0 := by
  rcases i with ⟨y,e,h⟩
  rcases j with ⟨u,v,f⟩
  simp only [Svec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mark,pattern,
    signal,turn,Equiv.coe_fn_mk,Circuit.flip,Prod.mk.injEq, if_neg (by decide : (1:Q) ≠ 0)]
  split_ifs <;> first | norm_num; done | simp_all [eq_comm]

def ready (k : ℂ) (f : Free) := if f = (0,0,0,0) then k else 0

lemma postR (b : ℝ) (U : Mat Local) (v : ℂ) (k : U * signal (2*b) 0 = v • port 0) :
    both (matrix (Equiv.refl _)) U *ᵥ wave (Rvec b) = output (0,1) (ready v) := by
  funext i
  rcases i with ⟨r,a,h⟩
  rw [applyGate]
  simp only [Equiv.refl_apply,readR,mul_ite,mul_zero,← Finset.ite_sum_zero,← Matrix.mul_apply,k]
  rcases a with ⟨t,l,e⟩
  rcases h with ⟨u,w,f⟩
  simp [output,good,rest,Circuit.sel,ready,port,point]
  split_ifs <;> tauto

lemma postS (a : ℝ) (V : Mat Local) (w : ℂ) (k : V * signal (2*a) 1 = w • port 1) :
    both (matrix turn) V *ᵥ wave (Svec a) = output (1,0) (ready w) := by
  funext i
  rcases i with ⟨r,u,h⟩
  rw [applyGate]
  simp only [readS,mul_ite,mul_zero,← Finset.ite_sum_zero,← Matrix.mul_apply,k]
  rcases u with ⟨t,l,e⟩
  rcases h with ⟨i,v,f⟩
  simp [output,good,rest,Circuit.sel,ready,port,point]
  split_ifs <;> tauto

lemma postE (a b : ℝ) :
    both (matrix (Equiv.refl _)) (1 : Mat Local) *ᵥ wave (Evec a b) =
      output (1,1) (fun f => if f.1 = f.2.2.2 ∧ f.2.1 = 0 ∧ f.2.2.1 = 0
        then Complex.ofReal (4*(a*b-1/4)) else 0) := by
  funext i
  rcases i with ⟨⟨r,s⟩,⟨t,l,e⟩,⟨u,w,f⟩⟩
  rw [applyGate]
  simp [Matrix.one_apply,Evec,mark,pattern,output,good,rest,Circuit.sel]
  split_ifs <;> first | norm_num; done | tauto

end
end Cloning.Game.Triangle
