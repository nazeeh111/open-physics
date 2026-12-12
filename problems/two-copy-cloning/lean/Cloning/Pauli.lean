import Cloning.Estimates
import Mathlib.Tactic.Abel

/-! A real-inner-product formulation of the qubit projection inequality.
For a reflection on a qubit and an arbitrary register, the four signed
sums below are the reflection and its three Pauli conjugates. The three
nonconstant summands include the respective Pauli matrices. -/

namespace Cloning

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Reflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  p : E →ₗ[ℝ] E
  x : E →ₗ[ℝ] E
  y : E →ₗ[ℝ] E
  z : E →ₗ[ℝ] E
  sym : ∀ v w, ⟪p v,w⟫ = ⟪v,p w⟫
  symX : ∀ v w, ⟪x v,w⟫ = ⟪v,x w⟫
  symY : ∀ v w, ⟪y v,w⟫ = ⟪v,y w⟫
  symZ : ∀ v w, ⟪z v,w⟫ = ⟪v,z w⟫
  base : ∀ v, ‖p v + x v + y v + z v‖ = ‖v‖
  flipX : ∀ v, ‖p v + x v - y v - z v‖ = ‖v‖
  flipY : ∀ v, ‖p v - x v + y v - z v‖ = ‖v‖
  flipZ : ∀ v, ‖p v - x v - y v + z v‖ = ‖v‖

namespace Reflection

variable (A B : Reflection E)

def act (v : E) := A.p v + A.x v + A.y v + A.z v

theorem isometry (m : E) : ‖A.act m‖ = ‖m‖ := A.base m

theorem parseval (m : E) :
    ‖A.p m‖^2 + ‖A.x m‖^2 + ‖A.y m‖^2 + ‖A.z m‖^2 = ‖m‖^2 := by
  have h0 := congrArg (fun t : ℝ => t^2) (A.base m)
  have h1 := congrArg (fun t : ℝ => t^2) (A.flipX m)
  have h2 := congrArg (fun t : ℝ => t^2) (A.flipY m)
  have h3 := congrArg (fun t : ℝ => t^2) (A.flipZ m)
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left] at h0 h1 h2 h3
  linarith only [h0,h1,h2,h3]

theorem contraction (v : E) : ‖A.p v‖ ≤ ‖v‖ := by
  nlinarith only [A.parseval v, norm_nonneg v, norm_nonneg (A.p v),
    sq_nonneg ‖A.x v‖,sq_nonneg ‖A.y v‖,sq_nonneg ‖A.z v‖]

/-- Orthogonality in the real scalar product follows from anticommutation. -/
lemma cross (U V : E →ₗ[ℝ] E)
    (hu : ∀ x y, ⟪U x,y⟫ = ⟪x,U y⟫) (hv : ∀ x y, ⟪V x,y⟫ = ⟪x,V y⟫)
    (anti : ∀ x, U (V x) = -V (U x)) (m : E) : ⟪U m,V m⟫ = 0 := by
  have h := hu m (V m)
  rw [anti, inner_neg_right, ← hv m (U m), real_inner_comm (U m) (V m)] at h
  linarith

/-- Only crossed axes on different private systems need anticommute. -/
structure Crossed : Prop where
  xy : ∀ v, A.x (B.y v) = -B.y (A.x v)
  xz : ∀ v, A.x (B.z v) = -B.z (A.x v)
  yx : ∀ v, A.y (B.x v) = -B.x (A.y v)
  yz : ∀ v, A.y (B.z v) = -B.z (A.y v)
  zx : ∀ v, A.z (B.x v) = -B.x (A.z v)
  zy : ∀ v, A.z (B.y v) = -B.y (A.z v)

def delta (m : E) := ‖A.x m-B.x m‖^2 + ‖A.y m-B.y m‖^2 + ‖A.z m-B.z m‖^2

theorem cross_sum (h : Crossed A B) (m : E) :
    ⟪A.act m - A.p m, B.act m - B.p m⟫ =
      ⟪A.x m,B.x m⟫ + ⟪A.y m,B.y m⟫ + ⟪A.z m,B.z m⟫ := by
  simp only [act, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    cross _ _ A.symX B.symY h.xy m, cross _ _ A.symX B.symZ h.xz m,
    cross _ _ A.symY B.symX h.yx m, cross _ _ A.symY B.symZ h.yz m,
    cross _ _ A.symZ B.symX h.zx m, cross _ _ A.symZ B.symY h.zy m]
  ring

set_option maxHeartbeats 1500000 in
/-- Lemma 4.1, in the reflection notation D = 2P-I, E = 2Q-I.
The right side uses (I-D)m and (I-E)m and so contains the factor four. -/
theorem qubitEstimate (h : Crossed A B) (m l : E) :
    -⟪m+l, A.p (m+l)⟫ - ⟪m-l, B.p (m-l)⟫ +
     (‖A.p (m+l)‖^2 + ‖B.p (m-l)‖^2)/10 ≤
       ‖m-A.act m‖^2 + ‖m-B.act m‖^2 + 22*‖l‖^2 := by
  let X := A.p m + B.p m
  let Y := A.p m - B.p m
  let u := m - A.act m + (m - B.act m)
  let v := B.act m - A.act m
  have ref : 4*⟪m,u⟫ = ‖u‖^2 + ‖v‖^2 := by
    have ha := congrArg (fun t : ℝ => t^2) (A.isometry m)
    have hb := congrArg (fun t : ℝ => t^2) (B.isometry m)
    simp only [u,v, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_comm] at ha hb ⊢
    linarith only [ha,hb]
  have expan : -4*⟪m,u⟫ - 4*⟪m,X⟫ + ‖u+X‖^2 =
       -2*⟪m,X⟫ + ⟪X,u⟫ + ⟪Y,v⟫ - delta A B m := by
    have ha := congrArg (fun t : ℝ => t^2) (A.isometry m)
    have hb := congrArg (fun t : ℝ => t^2) (B.isometry m)
    have pa := A.parseval m
    have pb := B.parseval m
    have hh := cross_sum A B h m
    simp only [X,Y,u,v,delta, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_comm] at ha hb pa pb hh ⊢
    linarith only [ha,hb,pa,pb,hh]
  have coeff : ‖Y+v‖^2 ≤ 3 * delta A B m := by
    have ht : Y+v = -(A.x m - B.x m + (A.y m - B.y m) + (A.z m - B.z m)) := by
      dsimp [Y,v,act]
      abel
    rw [ht, norm_neg]
    exact threeAxes _ _ _
  have mass : (‖A.p (m+l)‖^2 + ‖B.p (m-l)‖^2)/10 ≤ (‖X‖^2+‖Y‖^2)/16 + ‖l‖^2 := by
    rw [map_add,map_sub]
    exact twoContractions _ _ _ _ _ (A.contraction l) (B.contraction l)
  have loss : -⟪m+l,A.p (m+l)⟫ - ⟪m-l,B.p (m-l)⟫ ≤
      -⟪m,X⟫ - 2*⟪Y,l⟫ + 2*‖l‖^2 := by
    have ha := (abs_le.mp (abs_real_inner_le_norm l (A.p l))).1
    have hb := (abs_le.mp (abs_real_inner_le_norm l (B.p l))).1
    have ca := mul_le_mul_of_nonneg_left (A.contraction l) (norm_nonneg l)
    have cb := mul_le_mul_of_nonneg_left (B.contraction l) (norm_nonneg l)
    have sa := A.sym m l
    have sb := B.sym m l
    simp only [X,Y,map_add,map_sub,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,real_inner_comm] at ha hb sa sb ⊢
    linarith only [ha,hb,ca,cb,sa,sb]
  have bound := pauliEstimate X Y u v l _ _ _ _ _ ref expan coeff mass loss
  have iden : (‖u‖^2+‖v‖^2)/2 = ‖m-A.act m‖^2+‖m-B.act m‖^2 := by
    simp only [u,v, ← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right]
    ring
  rw [iden] at bound
  exact bound

end Reflection
end
end Cloning
