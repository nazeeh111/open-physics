import Cloning.Completion

/-!
# Two word pairs in the mixed response

On a pair of spectator spaces write R for the normalized unitary followed
by a sign change on its second output. The hypotheses below describe an
involution and a lower bound for the real part of the unitary. The paper
obtains these from the two unitary blocks by choosing private bases.
-/

namespace Cloning.Pairs
noncomputable section
open scoped RealInnerProductSpace

theorem halfAngle {e : ℝ} :
    ((1-e^2)/(1+e^2))^2 + (2*e/(1+e^2))^2 = 1 := by
  have h : 0 < 1+e^2 := by positivity
  field_simp
  ring

theorem diagonal {e a b : ℝ} (ha : 0 ≤ a)
    (hb : b^2 ≤ (2*e/(1+e^2))^2) (hc : a^2+b^2 = 1) :
    (1-e^2)/(1+e^2) ≤ a := by
  by_contra! h
  have hn := mul_pos (sub_pos.mpr h) (show 0 < (1-e^2)/(1+e^2)+a by
    linarith only [ha,h])
  linarith only [hn,hc,hb,halfAngle (e:=e)]

theorem subtracted {e : ℝ} (he : 0 ≤ e) (h : e ≤ 1) :
    0 ≤ (1-e^2)/(1+e^2) := by
  have h' : 0 ≤ 1-e^2 := by nlinarith only [he,h]
  positivity

theorem inverseFactors {s t : ℝ} (h : s^3-2*s^2-17*s+2=0)
    (ht : s*t=2) (hs : 1 < s) :
    1/(s^2-1)=(1-t)/16 ∧ s/(s^2-1)=(s-2)/16 := by
  have hr : s^2-1 ≠ 0 := by nlinarith
  constructor
  · apply (div_eq_iff hr).mpr
    linarith only [congrArg (fun x : ℝ => x*t) h,
      congrArg (fun x : ℝ => x*s^2) ht, congrArg (fun x : ℝ => x*s) ht, ht]
  · apply (div_eq_iff hr).mpr
    linarith only [h]

section Vectors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complete the squares with the sum and difference of the two endpoints. -/
theorem eliminate {s : ℝ} (hs : 1 < s) (a b u v : E) :
    2*⟪u,a⟫+2*⟪v,b⟫+2*⟪u,v⟫-s*(‖u‖^2+‖v‖^2) ≤
      (s*(‖a‖^2+‖b‖^2)+2*⟪a,b⟫)/(s^2-1) := by
  have hp : 0 < s-1 := by linarith only [hs]
  have hq : 0 < s+1 := by linarith only [hs]
  have H := Cloning.Routing.young (a+b) (u+v) hp
  have K := Cloning.Routing.young (a-b) (u-v) hq
  rw [inner_add_left, inner_add_right, inner_add_right, norm_add_sq_real, norm_add_sq_real] at H
  rw [inner_sub_left, inner_sub_right, inner_sub_right, norm_sub_sq_real, norm_sub_sq_real] at K
  rw [real_inner_comm a u, real_inner_comm b v]
  rw [le_div_iff₀ (by nlinarith : 0 < s^2-1)]
  rw [← sub_le_iff_le_add, le_div_iff₀ hp] at H
  rw [← sub_le_iff_le_add, le_div_iff₀ hq] at K
  linarith only [mul_le_mul_of_nonneg_right H hq.le,mul_le_mul_of_nonneg_right K hp.le]

/-- A normal form for the response on the third label, with the
second output negated. U and V implement opposite changes of basis. -/
def signedRotation (C S U V : E →ₗ[ℝ] E) : E × E →ₗ[ℝ] E × E where
  toFun x := (C x.1-S (U x.2), -V (S x.1+C (U x.2)))
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add,map_add,Prod.mk_add_mk]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  map_smul' := by
    intro a x
    simp [smul_sub,smul_neg,smul_add]

theorem involution (C S U V : E →ₗ[ℝ] E)
    (hu : ∀ x, U (V x) = x) (hv : ∀ x, V (U x) = x)
    (hc : ∀ x, C (C x)+S (S x) = x) (hc' : ∀ x, C (S x) = S (C x))
    (x : E × E) :
    signedRotation C S U V (signedRotation C S U V x) = x := by
  let a := x.1
  let b := x.2
  have f : C (C a-S (U b))-S (U (-V (S a+C (U b)))) = a := by
    rw [map_sub,map_neg,hu,map_neg,map_add,hc']
    calc
      _ = C (C a)+S (S a) := by abel
      _ = a := hc a
  have g : S (C a-S (U b))+C (U (-V (S a+C (U b)))) = -U b := by
    rw [map_sub,map_neg,hu,map_neg,map_add,hc']
    calc
      _ = -(C (C (U b))+S (S (U b))) := by abel
      _ = -U b := congrArg Neg.neg (hc _)
  apply Prod.ext
  · exact f
  · change -V (S (C a-S (U b))+C (U (-V (S a+C (U b)))))=b
    rw [g,map_neg,neg_neg,hv]

theorem lowerRealPart (C S U V : E →ₗ[ℝ] E) {e : ℝ}
    (hu : ∀ x, ‖U x‖ = ‖x‖) (hv : ∀ x y, ⟪V x,y⟫ = ⟪x,U y⟫)
    (hs : ∀ x y, ⟪S x,y⟫=⟪x,S y⟫)
    (hc : ∀ x, (1-e^2)*‖x‖^2 ≤ (1+e^2)*⟪C x,x⟫) (y : E × E) :
    (1-e^2)*(‖y.1‖^2+‖y.2‖^2) ≤ (1+e^2)*
      (⟪(signedRotation C S U V y).1,y.1⟫-⟪(signedRotation C S U V y).2,y.2⟫) := by
  change _ ≤ (1+e^2)*(⟪C y.1-S (U y.2),y.1⟫-⟪-V (S y.1+C (U y.2)),y.2⟫)
  rw [inner_sub_left,inner_neg_left,hv,inner_add_left, hs (U y.2) y.1,
    real_inner_comm (S y.1) (U y.2)]
  have h := hc (U y.2)
  rw [hu] at h
  linarith only [hc y.1,h]

/-- The two coordinates of x - R x are the first difference and the
second sum. The other pair is obtained by reversing the sign. -/
theorem changes (R : E × E →ₗ[ℝ] E × E) (hR : ∀ x, R (R x)=x)
    {e : ℝ}
    (h : ∀ y : E × E, (1-e^2)*(‖y.1‖^2+‖y.2‖^2) ≤
        (1+e^2)*(⟪(R y).1,y.1⟫-⟪(R y).2,y.2⟫)) (x : E × E) :
    ‖(x-R x).1‖^2 ≤ e^2*‖(x-R x).2‖^2 ∧
    ‖(x+R x).2‖^2 ≤ e^2*‖(x+R x).1‖^2 := by
  have a := h (x-R x)
  have b := h (x+R x)
  have h₀ : R (x-R x) = -(x-R x) := by rw [map_sub,hR,neg_sub]
  have h₁ : R (x+R x) = x+R x := by rw [map_add,hR,add_comm]
  rw [h₀, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at a
  rw [h₁,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at b
  constructor
  · linarith only [a]
  · linarith only [b]

/-- A linear isometry squaring to the identity is self-adjoint. -/
theorem reflection (T : E →ₗ[ℝ] E) (hT : ∀ x, T (T x)=x)
    (hi : ∀ x, ‖T x‖=‖x‖) (x y : E) :
    ⟪T x,y⟫=⟪x,T y⟫ := by
  have h := Cloning.Completion.transfer T hi x (T y)
  rw [hT] at h
  exact h

theorem gramExpansion {ι : Type*} [Fintype ι] (u : ι → E) (a : ι → ℝ) :
    ‖∑ i, a i • u i‖^2 = ∑ i, ∑ j, a i*a j*⟪u i,u j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

/-- A bound valid for every linear combination is valid with a
positive matrix supplied by a Gram factorization. -/
theorem matrixWeight {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u v : ι → E) (a : κ → ι → ℝ) {e : ℝ}
    (h : ∀ z : ι → ℝ, ‖∑ i, z i • u i‖^2 ≤ e^2*‖∑ i, z i • v i‖^2) :
    ∑ i, ∑ j, (∑ k, a k i*a k j)*⟪u i,u j⟫ ≤
      e^2*∑ i, ∑ j, (∑ k, a k i*a k j)*⟪v i,v j⟫ := by
  have eqn (x : ι → E) : (∑ i, ∑ j, (∑ k, a k i*a k j)*⟪x i,x j⟫) =
      ∑ k, ‖∑ i, a k i • x i‖^2 := by
    simp_rw [gramExpansion, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [eqn,eqn,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => h (a k)

/-- Every physical entry is used only once in the enlarged list. -/
theorem residual (D : E →ₗ[ℝ] E) (x k : E) (hk : D k=0)
    (hd : ‖D x‖^2 ≤ ‖x‖^2) {N m : ℝ} (hm : 4*N*m=‖D (x+k)‖^2) :
    4*N*m ≤ ‖x‖^2 := by
  rw [map_add,hk,add_zero] at hm
  exact hm.trans_le hd

end Vectors

theorem margin {r : ℝ} (hr : r ≤ 4/10^10) :
    1/20000000+r ≤ 1/10000000 := by
  linarith only [hr]

theorem score {N W p L m F v c d : ℝ} (hN : 0 < N) (hp : p ≤ W)
    (hw : 16*N*(W-v) ≤ -F) (hc : d*L+4*c*N*m ≤ F) :
    d*L/(16*N)+c*m/4 ≤ v-p := by
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < 16*N)]
  linarith only [hw,hc,mul_le_mul_of_nonneg_left hp hN.le]

end
end Cloning.Pairs
