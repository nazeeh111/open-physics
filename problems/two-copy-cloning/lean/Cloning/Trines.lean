import Cloning.Resolvent

/-!
# Local identities for triples of quaternion directions

These lemmas treat real Euclidean directions and the projection
calculation in the multiplicity spaces. The decomposition of a
physical strategy into these spaces is a hypothesis of this part.
-/
namespace Cloning.Trines
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem diagonal {a b : ℝ} (hx : 2*b = 1-a) (hy : 2*a = 1-b) :
    a=1/3 ∧ b=1/3 := by
  constructor <;> linarith only [hx,hy]

theorem adjacent {a b c : ℝ} (hx : 2*c*b = -a) (hy : 2*c*a = -b)
    (ha : a ≠ 0) : 2*c = 1 ∨ 2*c = -1 := by
  have h : ((2*c-1)*(2*c+1))*a = 0 := by
    linarith only [hx,congrArg (fun t : ℝ => 2*c*t) hy]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha) with h₁|h₁
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (by linarith only [h₁])

theorem zeroSum (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hxy : ⟪x,y⟫ = -1/2) (hyz : ⟪y,z⟫ = -1/2)
    (hxz : ⟪x,z⟫ = -1/2) : x+y+z=0 := by
  have h : ‖x+y+z‖^2 = 0 := by
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,hx,hy,hz,hxy,hyz,hxz]
    norm_num
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem uniqueThird (x y z w : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hxy : ⟪x,y⟫ = -1/2)
    (hyz : ⟪y,z⟫ = -1/2) (hxz : ⟪x,z⟫ = -1/2)
    (hyw : ⟪y,w⟫ = -1/2) (hxw : ⟪x,w⟫ = -1/2) : z = w :=
  add_left_cancel ((zeroSum x y z hx hy hz hxy hyz hxz).trans
    (zeroSum x y w hx hy hw hxy hyw hxw).symm)

/-- Averaging the two sign equations removes the sum of the bad paths. -/
theorem cancelPaths (x good bad : E)
    (h : x = good + bad) (g : x = good - bad) : x = good := by
  have he : bad = -bad := add_left_cancel (h.symm.trans (g.trans (sub_eq_add_neg _ _)))
  have ht : (2:ℝ) • bad = 0 := by
    rw [two_smul]
    exact (congrArg (fun v => bad + v) he).trans (add_neg_cancel _)
  have hz : bad = 0 := (smul_eq_zero.mp ht).resolve_left (by norm_num)
  rw [h,hz,add_zero]

/-- Off-diagonal blocks may be rectangular and of different sizes.
The letters d,e,f are the three reverse blocks. -/
theorem threeBlocks {X Y Z : Type*}
    (a : Y → X) (b : Z → X) (c : Y → Z)
    (d : X → Y) (e : Z → Y) (f : X → Z)
    (ha : ∀ y, a y = b (c y)) (hb : ∀ z, b z = a (e z))
    (hc : ∀ y, c y = f (a y)) (hd : ∀ x, d x = e (f x)) :
    ∀ y, a (d (a y)) = a y := by
  intro y
  calc
    _ = a (e (f (a y))) := by rw [hd]
    _ = b (c y) := by rw [← hb,← hc]
    _ = _ := (ha y).symm

/-- A compression that is a projection forces invariance. -/
theorem invariant (P Q : E → E)
    (hp : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫)
    (hq : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (pp : ∀ x, P (P x) = P x) (qq : ∀ x, Q (Q x) = Q x)
    (h : ∀ x, P (Q (P (Q (P x)))) = P (Q (P x))) (x : E) :
    P (Q (P x)) = Q (P x) := by
  have i : ⟪P (Q (P x)), Q (P x)⟫ = ⟪x,P (Q (P x))⟫ := by
    rw [hp,hq,hp,h]
  have v : ‖P (Q (P x)) - Q (P x)‖^2 = 0 := by
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    have j : ⟪Q (P x),P (Q (P x))⟫ = ⟪x,P (Q (P x))⟫ :=
      (real_inner_comm _ _).trans i
    have k : ⟪Q (P x), Q (P x)⟫ = ⟪x, P (Q (P x))⟫ := by
      rw [hq,qq,hp]
    rw [hp,pp,j,i,k]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp v))

theorem commute (P Q : E → E)
    (hp : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫)
    (hq : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (pp : ∀ x, P (P x) = P x) (qq : ∀ x, Q (Q x) = Q x)
    (h : ∀ x, P (Q (P (Q (P x)))) = P (Q (P x))) (x : E) :
    P (Q x) = Q (P x) := by
  have left := invariant P Q hp hq pp qq h
  have t (y : E) : ⟪P (Q x),y⟫ = ⟪Q (P x),y⟫ := by
    rw [hp,hq,← left y,← hp,← hq,← hp,left x]
  have k : ‖P (Q x) - Q (P x)‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,t,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp k))

end
end Cloning.Trines
