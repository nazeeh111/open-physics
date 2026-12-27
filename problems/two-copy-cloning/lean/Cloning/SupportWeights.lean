import Cloning.TwoLabels

/-!
# Support conditions for weighted cloning

We prove the projection estimate for two arrays, the treatment of the
private transpose, and the scalar implication of the summed cell bound.
Hypotheses on the arrays and on the sum are explicit. Their construction
from game records is part of the paper.
-/
namespace Cloning.SupportWeights
noncomputable section
open scoped RealInnerProductSpace

section Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The residual is killed by the first projection. -/
theorem kill (P Q : E →ₗ[ℝ] E)
    (pp : ∀ x, P (P x) = P x)
    (pqp : ∀ x, P (Q (P x)) = (1/4:ℝ) • P x) (x : E) :
    P (x - (4/3:ℝ) • (P x + Q x - P (Q x) - Q (P x))) = 0 := by
  simp only [map_sub, map_smul, map_add, pp, pqp]
  module

/-- A projection identity used with the two row and column tests. -/
theorem projection (P Q : E →ₗ[ℝ] E)
    (ps : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫)
    (qs : ∀ x y, ⟪x,Q y⟫ = ⟪Q x,y⟫)
    (pp : ∀ x, P (P x) = P x) (qq : ∀ x, Q (Q x) = Q x)
    (pqp : ∀ x, P (Q (P x)) = (1/4:ℝ) • P x)
    (qpq : ∀ x, Q (P (Q x)) = (1/4:ℝ) • Q x) (x : E) :
    4*(‖P x‖^2 + ‖Q x‖^2 - 2*⟪P x,Q x⟫) ≤ 3*‖x‖^2 := by
  let r := (4/3:ℝ) • (P x + Q x - P (Q x) - Q (P x))
  have hp : P (x-r) = 0 := kill P Q pp pqp x
  have hq : Q (x-r) = 0 := by
    dsimp only [r]
    rw [add_comm (P x), sub_right_comm (Q x + P x)]
    exact kill Q P qq qpq x
  have hr : ⟪x-r,r⟫ = 0 := by
    have a : ∀ y, ⟪x-r,P y⟫ = 0 := fun y => by rw [ps,hp,inner_zero_left]
    have b : ∀ y, ⟪x-r,Q y⟫ = 0 := fun y => by rw [qs,hq,inner_zero_left]
    change ⟪x-r,(4/3:ℝ) • (P x + Q x - P (Q x) - Q (P x))⟫ = 0
    simp only [real_inner_smul_right,inner_sub_right,inner_add_right,a,b]
    ring
  have a : ⟪x,P x⟫ = ‖P x‖^2 := by
    rw [← real_inner_self_eq_norm_sq (P x), ← ps, pp]
  have b : ⟪x,Q x⟫ = ‖Q x‖^2 := by
    rw [← real_inner_self_eq_norm_sq (Q x), ← qs, qq]
  have e : ⟪x,r⟫ = 4/3*(‖P x‖^2+‖Q x‖^2-2*⟪P x,Q x⟫) := by
    dsimp only [r]
    rw [real_inner_smul_right,inner_sub_right,inner_sub_right,inner_add_right,
        a,b,ps x (Q x),qs x (P x),real_inner_comm (P x) (Q x)]
    ring
  have h := sq_nonneg ‖x-r‖
  rw [norm_sub_sq_real] at h
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hr
  linarith only [h,hr,e]

/-- Apply the array estimate, retaining the transpose rather than discarding it. -/
theorem array (U V : E) (P Q : E →ₗ[ℝ] E) {D J : ℝ}
    (mass : ‖U‖^2 + ‖V‖^2 = D)
    (rows : ‖P (V-U)‖^2 + ‖Q (V-U)‖^2 = D/4)
    (joint : ⟪P (V-U),Q (V-U)⟫ = -J/8)
    (proj : ∀ x, 4*(‖P x‖^2 + ‖Q x‖^2 - 2*⟪P x,Q x⟫) ≤ 3*‖x‖^2) :
    6*⟪U,V⟫ ≤ 2*D-J := by
  have h := proj (V-U)
  rw [rows,joint,norm_sub_sq_real,real_inner_comm U V] at h
  linarith only [h,mass]

theorem transposeCost {D C J Z : ℝ} (X Y : E)
    (ha : 6*C ≤ 2*D-J) (hz : Z-J = 2*⟪X,Y⟫) :
    6*C ≤ 2*D-Z+‖X+Y‖^2/2 := by
  have h := sq_nonneg ‖X-Y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith only [ha,hz,h]

end Projection

/-- The scalar comparison after applying the four positive matrices. -/
theorem combine {s d σ ε N r G H D Z C ℓ K : ℝ}
    (cell : 4*r + 2*(d-σ)*H - ℓ*Z - 6*ℓ*C ≤
      s*N - (d+σ)*G - (ε+2*ℓ)*D)
    (arrayBound : 6*C ≤ 2*D-Z+K/2)
    (hl : 0 ≤ ℓ) (hk : 0 ≤ K) (fee : ℓ/2 ≤ d^2/(d+4)) :
    σ*(G-2*H)+ε*D ≤ s*N-4*r-d*(G+2*H)+d^2/(d+4)*K := by
  linarith only [cell,mul_le_mul_of_nonneg_left arrayBound hl,
    mul_le_mul_of_nonneg_right fee hk]

/-- The two rational functions used in the piecewise answer. -/
def one (s : ℝ) := 4*(s^2-4)/(7*s+10)
def two (s : ℝ) := (s-2)*(s+1)/(2*s)
def coeff (s : ℝ) := 2*(s-2)*(s^2-s-10)/((2*s+3)*(s+1))

theorem crossover {s : ℝ} (hs : 2 < s) :
    one s - two s = (s-2)*(s^2-s-10)/(2*s*(7*s+10)) := by
  have : 0 < s := by linarith
  unfold one two
  field_simp
  ring

theorem sign {s : ℝ} (hs : 2 < s) (hc : 0 ≤ s^2-s-10) :
    0 ≤ coeff s := by
  have : 0 < s := by linarith
  have hh : 0 < s-2 := sub_pos.mpr hs
  exact div_nonneg (mul_nonneg (by positivity) hc) (by positivity)

theorem uniform {s : ℝ} (hs : 5 < s) (root : s^3-2*s^2-17*s+2=0) :
    two s = 8/(s-1) ∧ 0 < coeff s := by
  have h : 0 < s := by linarith
  have hk : 0 < s-1 := by linarith
  have hc : 0 < s^2-s-10 := by nlinarith [sq_nonneg (s-5)]
  have ht : 0 < s-2 := by linarith
  constructor
  · unfold two
    field_simp
    linarith only [root]
  · unfold coeff
    positivity


section Matrices

def form (a b c u v : ℝ) := a*u^2 + 2*b*u*v+c*v^2

theorem det {a b c : ℝ} (ha : 0 < a) (hd : b^2 ≤ a*c) (u v : ℝ) :
    0 ≤ form a b c u v := by
  apply nonneg_of_mul_nonneg_right _ ha
  unfold form
  nlinarith only [sq_nonneg (a*u+b*v),mul_le_mul_of_nonneg_right hd (sq_nonneg v)]

/-- The diagonal cells use the sum and difference of their two blocks. -/
theorem same {a b c p q r : ℝ}
    (plus : ∀ u v, 0 ≤ form (a+p) (b+q) (c+r) u v)
    (minus : ∀ u v, 0 ≤ form (a-p) (b-q) (c-r) u v)
    (w x y z : ℝ) :
    2*(p*w*y+q*(w*z+x*y)+r*x*z) ≤ form a b c w x + form a b c y z := by
  have h := plus (w-y) (x-z)
  have k := minus (w+y) (x+z)
  unfold form at *
  linarith only [h,k]

theorem firstCell {a b m h R : ℝ}
    (hh : 0 ≤ h) (ha : 0 < 2*a-h)
    (hd : (2*b+h*R)^2 ≤ (2*a-h)*(2*m-h*R^2)) (w x y z : ℝ) :
    2*((a-h)*w*y+(b+h*R)*(w*z+x*y)+(m-h*R^2)*x*z) ≤
      form a b m w x + form a b m y z := by
  apply same
  · intro u v
    have k := det ha hd u v
    unfold form at *
    linarith only [k]
  · intro u v
    unfold form
    linarith only [mul_nonneg hh (sq_nonneg (u-R*v))]

theorem lastCell {m j s f B : ℝ}
    (hs : 2 < s) (hd : 16 ≤ f*(s+2))
    (hn : 2*m-f = (s-2)*B^2) (hj : 2*j-4 = (s-2)*B)
    (w x y z : ℝ) :
    2*((f-m)*w*y+(4-j)*(w*z+x*y)+2*x*z) ≤
      form m j s w x + form m j s y z := by
  apply same
  · intro u v
    have h : (4:ℝ)^2 ≤ (s+2)*f := by linarith only [hd]
    have k := det (by linarith only [hs] : 0 < s+2) h v u
    unfold form at *
    linarith only [k]
  · intro u v
    unfold form
    rw [show m-(f-m) = (s-2)*B^2 by linarith only [hn],
        show j-(4-j) = (s-2)*B by linarith only [hj]]
    linarith only [mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (B*u+v))]

/-- Both branches have a common null vector in the mixed block. -/
theorem mixed {x c m j s v R B : ℝ}
    (hs : 0 < s) (hd : 4 ≤ x*s) (hm : v ≤ m)
    (h₁ : 3*R*x = 2*c+6*B) (h₂ : 3*R*c = m+v+3*B*j)
    (h₃ : 6*R = 2*j+3*B*s) (a b p q : ℝ) :
    2*(c*a*p+2*a*q+v*b*p+j*b*q) ≤ form x c m a b + form m j s p q := by
  have h := det hs (by linarith only [hd] : (-2:ℝ)^2 ≤ s*x)
      (q+3*B*(b-p)/2) (a+3*R*(b-p)/2)
  have k := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (b+p))
  unfold form at *
  linarith only [h,k,congrArg (fun y : ℝ => y*(b-p)*a) h₁,
    congrArg (fun y : ℝ => y*(b-p)*q) h₃,congrArg (fun y : ℝ => y*(b-p)^2) h₂,
    congrArg (fun y : ℝ => y*R*(b-p)^2) h₁,congrArg (fun y : ℝ => y*B*(b-p)^2) h₃]

end Matrices

/-- The five excess coefficients, including the readout difference square. -/
theorem collect {a h c v ρ R ℓ d σ : ℝ}
    (h₀ : a-h+2*ρ = 2+2*(d-σ))
    (h₁ : c+(h/2+ρ)*R = 2+d-σ)
    (h₂ : v+ρ*R^2 = 2+d-σ-ℓ/2)
    (X Y Z C : ℝ) :
    (a-h-2)*X + (2*c+h*R-4)*Y + (2*v-4)*Z - 6*ℓ*C +
    2*ρ*(X+R*Y+R^2*Z) = 2*(d-σ)*(X+Y+Z) - ℓ*Z - 6*ℓ*C := by
  linarith only [congrArg (fun y : ℝ => y*X) h₀,congrArg (fun y : ℝ => y*Y) h₁,
    congrArg (fun y : ℝ => y*Z) h₂]

/-- A comparison for two records in a plane, with a and b scaled by √3. -/
def plane (s d σ a b : ℝ) :=
  (s-2*d-1/2)*3*a^2 + (s-1/2)*3*b^2 - 9*a*b - 6*(a-b) +
  2*s - 2 - 2*d + 3*(d-σ)/2*(a-1)^2

theorem planeFirst {s : ℝ} (hs : 2 < s) :
    plane s (one s) 0 (2*(s+1)/(s+4)) (2/(s+4)) = 0 := by
  have : 0 < s := by linarith
  unfold plane one
  field_simp
  ring

theorem planeSecond {s : ℝ} (hs : 2 < s) :
    plane s (two s) 0 (1+4*(s-1)/((2*s+3)*(s+1))) ((s+9)/((2*s+3)*(s+1))) =
    coeff s := by
  have : 0 < s := by linarith
  unfold plane two coeff
  field_simp
  ring

theorem cycle {s : ℝ} (hs : 2 < s) :
    s*(4+2*(2/s)^2)-4*(1+2*(2/s))-8*two s = 0 := by
  have : 0 < s := by linarith
  unfold two
  field_simp
  ring


/-- Scalar data for the paired-label test. The two null-vector coordinates
are shared with the plane example. -/
structure Weights where
  h : ℝ
  ell : ℝ
  rho : ℝ
  R : ℝ
  B : ℝ
  x : ℝ
  c : ℝ
  j : ℝ
  m : ℝ
  v : ℝ

def Weights.f (a : Weights) := 4-3*a.ell+a.h*a.R^2

structure Valid (s d σ ε : ℝ) (a : Weights) : Prop where
  gt : 2 < s
  hpos : 0 ≤ a.h
  ellpos : 0 ≤ a.ell
  rhopos : 0 ≤ a.rho
  fee : a.ell/2 ≤ d^2/(d+4)
  diag₀ : a.x+a.rho = s-d-σ
  diag₁ : 2*a.m+a.rho*a.R^2+2*a.ell+ε = 2*s-d-σ
  eq₀ : a.x-a.h+2*a.rho = 2+2*(d-σ)
  eq₁ : a.c+(a.h/2+a.rho)*a.R = 2+d-σ
  eq₂ : a.v+a.rho*a.R^2 = 2+d-σ-a.ell/2
  lead : 0 < 2*a.x-a.h
  pos₀ : (2*a.c+a.h*a.R)^2 ≤ (2*a.x-a.h)*(2*a.m-a.h*a.R^2)
  pos₁ : 16 ≤ a.f*(s+2)
  dif₀ : 2*a.m-a.f = (s-2)*a.B^2
  dif₁ : 2*a.j-4 = (s-2)*a.B
  cross : 4 ≤ a.x*s
  price : a.v ≤ a.m
  null₀ : 3*a.R*a.x = 2*a.c+6*a.B
  null₁ : 3*a.R*a.c = a.m+a.v+3*a.B*a.j
  null₂ : 6*a.R = 2*a.j+3*a.B*s
  exactPlane : plane s d σ a.R a.B = ε

/-- The last mixed test follows by exchanging the arguments. -/
theorem blocks {s d σ ε : ℝ} {u : Weights} (p : Valid s d σ ε u) (w x y z : ℝ) :
    2*((u.x-u.h)*w*y+(u.c+u.h*u.R)*(w*z+x*y)+(u.m-u.h*u.R^2)*x*z) ≤
        form u.x u.c u.m w x + form u.x u.c u.m y z ∧
    2*((u.f-u.m)*w*y+(4-u.j)*(w*z+x*y)+2*x*z) ≤
        form u.m u.j s w x + form u.m u.j s y z ∧
    2*(u.c*w*y+2*w*z+u.v*x*y+u.j*x*z) ≤
        form u.x u.c u.m w x + form u.m u.j s y z :=
  ⟨firstCell p.hpos p.lead p.pos₀ w x y z,
   lastCell p.gt p.pos₁ p.dif₀ p.dif₁ w x y z,
   mixed (lt_trans (by norm_num : (0:ℝ) < 2) p.gt)
     p.cross p.price p.null₀ p.null₁ p.null₂ w x y z⟩

/-- Sum the cost terms assuming the trace identities and the projected inequalities. -/
theorem certified {s d σ ε : ℝ} {u : Weights} (p : Valid s d σ ε u)
    {n r g D X Y Z C K : ℝ}
    (cell : 4*r + (u.x-u.h-2)*X + (2*u.c+u.h*u.R-4)*Y + (2*u.v-4)*Z - 6*u.ell*C ≤
      u.x*g + 2*u.m*D + s*n)
    (readout : 2*(X+u.R*Y+u.R^2*Z) ≤ g+u.R^2*D)
    (arrayBound : 6*C ≤ 2*D-Z+K/2) (hk : 0 ≤ K) :
    σ*((g+D)-2*(X+Y+Z))+ε*D ≤ s*(n+g+2*D)-4*r-d*((g+D)+2*(X+Y+Z))+d^2/(d+4)*K := by
  apply combine _ arrayBound p.ellpos hk p.fee
  linarith only [cell, mul_le_mul_of_nonneg_left readout p.rhopos,
    collect p.eq₀ p.eq₁ p.eq₂ X Y Z C,
    congrArg (fun z : ℝ => z*g) p.diag₀,congrArg (fun z : ℝ => z*D) p.diag₁]


/-- Coefficients of the single-label branch in the shifted variable y = s-2. -/
def low (y : ℝ) : Weights :=
  let d := 24+7*y
  let A := 3+y
  let B := 6+y
  ⟨y*(8-3*y-y^2)*B/(2*d*A^2),2*y^3*(14+3*y)/(d*B^2),
   y*(480+368*y+99*y^2+9*y^3)/(2*d*A^2),2*A/B,2/B,
   (864+492*y+46*y^2-19*y^3-3*y^4)/(2*d*A^2),
   3*(576+312*y+18*y^2-19*y^3-3*y^4)/(2*d*A*B),3*(4+y)/B,
   (1728+1176*y+220*y^2-37*y^3-10*y^4)/(d*B^2),
   (1728+696*y-184*y^2-134*y^3-17*y^4)/(d*B^2)⟩

theorem lowSigns {y : ℝ} (hy : 0 < y) (hh : y < 2) :
    0 < 1728+936*y+102*y^2-29*y^3-5*y^4 ∧
    0 < 165888*y+509184*y^2+373344*y^3+102860*y^4+1898*y^5-4732*y^6-919*y^7-55*y^8 ∧
    0 < 1920*y+1088*y^2+2*y^3-77*y^4-10*y^5 := by
  have h (k : ℕ) : y^(k+1) ≤ y^k*2 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hh.le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [(show y^3 ≤ y^2*2 from h 2),(show y^4 ≤ y^3*2 from h 3),hy,sq_nonneg y]
  · linarith only [(show y^5 ≤ y^4*2 from h 4),(show y^6 ≤ y^5*2 from h 5),(show y^7 ≤ y^6*2 from h 6),(show y^8 ≤ y^7*2 from h 7),hy,sq_nonneg y,
      (by positivity : 0 < y^3),(by positivity : 0 < y^4),(by positivity : 0 < y^5)]
  · linarith only [(show y^3 ≤ y^2*2 from h 2),(show y^4 ≤ y^3*2 from h 3),(show y^5 ≤ y^4*2 from h 4),hy,sq_nonneg y,(by positivity : 0 < y^3)]

set_option maxHeartbeats 3000000 in
theorem lowValid {y : ℝ} (hy : 0 < y) (hc : 0 ≤ 8-3*y-y^2) :
    Valid (2+y) (one (2+y)) 0 0 (low y) := by
  have hh : y < 2 := by nlinarith [sq_nonneg (y-2)]
  obtain ⟨a,b,c⟩ := lowSigns hy hh
  have hp : 0 < one (2+y) := by
    unfold one
    have : 0 < (2+y)^2-4 := by nlinarith
    positivity
  constructor
  · linarith
  · dsimp only [low]
    positivity
  · dsimp only [low]
    positivity
  · dsimp only [low]
    positivity
  · have z : 0 < 2 * one (2+y)^2 - (4+one (2+y))*(low y).ell := by
      have h : 2 * one (2+y)^2 - (4+one (2+y))*(low y).ell =
          8*y^2*(2304+1584*y+366*y^2+33*y^3+y^4)/((24+7*y)^2*(6+y)^2) := by
        dsimp only [low,one]
        field_simp
        ring
      rw [h]
      positivity
    rw [le_div_iff₀ (by positivity)]
    linarith only [z]
  · dsimp only [one,low]; field_simp; ring
  · dsimp only [one,low]; field_simp; ring
  · dsimp only [one,low]; field_simp; ring
  · dsimp only [one,low]; field_simp; ring
  · dsimp only [one,low]; field_simp; ring
  · have h : 2*(low y).x-(low y).h =
        (1728+936*y+102*y^2-29*y^3-5*y^4)/(2*(24+7*y)*(3+y)^2) := by
      dsimp only [low]; field_simp; ring
    rw [h]
    positivity
  · rw [← sub_nonneg]
    have h : (2*(low y).x-(low y).h)*(2*(low y).m-(low y).h*(low y).R^2) -
        (2*(low y).c+(low y).h*(low y).R)^2 =
        (165888*y+509184*y^2+373344*y^3+102860*y^4+1898*y^5-4732*y^6-919*y^7-55*y^8) /
        ((24+7*y)^2*(3+y)^2*(6+y)^2) := by
      dsimp only [low]; field_simp; ring
    rw [h]
    positivity
  · rw [← sub_nonneg]
    have h : (low y).f*(2+y+2)-16 =
        2*(1920*y+1088*y^2+2*y^3-77*y^4-10*y^5)/((24+7*y)*(6+y)^2) := by
      dsimp only [Weights.f,low]; field_simp; ring
    rw [h]
    positivity
  · dsimp only [Weights.f,low]; field_simp; ring
  · dsimp only [low]; field_simp; ring
  · rw [← sub_nonneg]
    have h : (low y).x*(2+y)-4 = (low y).h*(3*(2+y)^2+4*(2+y)+4)/(2+y+4) := by
      dsimp only [low]; field_simp; ring
    rw [h]
    dsimp only [low]
    positivity
  · rw [← sub_nonneg]
    have h : (low y).m-(low y).v =
        (480*y+404*y^2+97*y^3+7*y^4)/((24+7*y)*(6+y)^2) := by
      dsimp only [low]; field_simp; ring
    rw [h]
    positivity
  · dsimp only [low]; field_simp; ring
  · dsimp only [low]; field_simp; ring
  · dsimp only [low]; field_simp; ring
  · dsimp only [low,plane,one]; field_simp; ring


/-- Write w = z-1 in the three-cycle branch. -/
def denom (s w : ℝ) : ℝ := (4*s-2)*w+4*s+4

def trade (s w : ℝ) : ℝ :=
  (s-2)/s*(s-3-2*(s-1)*(w+4)/denom s w)

def high (s w : ℝ) : Weights :=
  let g := denom s w
  let j := 2+(s-2)*(w+4)/g
  let ℓ := 8*(s-2)*(s-1)^2*w*(1+w)/(s*g^2)
  let m := 2-3*ℓ/2+2*(s-2)*(w+4)^2/g^2
  ⟨0,ℓ,(s-2)*(1+w)/s,1+4*(s-1)/g,2*(w+4)/g,
    4/s,2*j/s,j,m,2*j^2/s-m⟩

theorem largeDenom {s w : ℝ} (hs : 2 < s) (hw : 0 ≤ w) :
    0 < denom s w ∧ 4*(s-1)*(1+w) < denom s w := by
  have : 0 < s := by linarith
  unfold denom
  constructor
  · have : 0 < 4*s-2 := by linarith
    positivity
  · linarith only [hw]

theorem highBounds {s w : ℝ} (hs : 2 < s) (hw : 0 ≤ w) :
    0 ≤ (high s w).ell ∧ (high s w).ell ≤ (s-2)/s/2 ∧
      (high s w).v ≤ (high s w).m := by
  have ha : 0 < s := by linarith
  have hb : 0 < s-1 := by linarith
  have ht : 0 < s-2 := sub_pos.mpr hs
  obtain ⟨hg,hu⟩ := largeDenom hs hw
  let u := 4*(s-1)*(1+w)/denom s w
  have u₀ : 0 ≤ u := by unfold u; positivity
  have u₁ : u ≤ 1 := (div_le_iff₀ hg).mpr (by linarith only [hu])
  have u₂ : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ u₀ u₁ 2
  have h : (high s w).ell = (s-2)/s/2*(u^2*(w/(1+w))) := by
    dsimp only [high,u]
    field_simp
    ring
  have l : (high s w).ell ≤ (s-2)/s/2 := by
    rw [h]
    apply mul_le_of_le_one_right (by positivity)
    have key : w/(1+w) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact mul_le_one₀ u₂ (by positivity) key
  refine ⟨by rw [h]; positivity, l, ?_⟩
  have r : (high s w).m - (high s w).v =
      (s-2)/s*((1+u)^2+2*s*((w+4)/denom s w)^2)-3*(high s w).ell := by
    dsimp only [high,u]
    field_simp
    unfold denom
    ring
  have lu : (high s w).ell ≤ (s-2)/s/2*u^2 := by
    rw [h, ← mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hq : 0 ≤ 1+2*u-u^2/2+2*s*((w+4)/denom s w)^2 := by
    have hx : 0 ≤ 2*s*((w+4)/denom s w)^2 := by positivity
    linarith only [u₀,u₂,hx]
  linarith only [r,lu,mul_nonneg (by positivity : 0 ≤ (s-2)/s) hq]

set_option maxHeartbeats 3000000 in
theorem highValid {s w : ℝ} (hs : 2 < s) (hc : 0 ≤ s^2-s-10) (hw : 0 ≤ w) :
    Valid s (two s) (two s-(s-2)*w/s) (trade s w) (high s w) := by
  have ht : 0 < s-2 := sub_pos.mpr hs
  have ha : 0 < s := by linarith
  have hg := (largeDenom hs hw).1
  obtain ⟨h₀,h₁,h₂⟩ := highBounds hs hw
  have hd : 1 ≤ two s := by
    unfold two
    rw [le_div_iff₀ (by positivity)]
    have hs' : 0 ≤ (s-3)^2 := sq_nonneg _
    linarith only [hc,hs']
  have he : (s-2)/s/4 ≤ two s/5 := by
    unfold two
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k : (s-2)*10 ≤ (s-2)*(s+1)*4 := by
      linarith only [hs,sq_nonneg (s-2)]
    linarith only [mul_le_mul_of_nonneg_right k ha.le]
  constructor
  · exact hs
  · exact le_rfl
  · exact h₀
  · dsimp only [high]
    positivity
  · have hk : two s/5 ≤ (two s)^2/(two s+4) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hd,sq_nonneg (two s-1)]
    linarith only [h₁,he,hk]
  · dsimp only [high,two]; field_simp; ring
  · dsimp only [high,two,trade]; field_simp; unfold denom; ring
  · dsimp only [high,two]; field_simp; ring
  · dsimp only [high,two]; field_simp; unfold denom; ring
  · dsimp only [high,two]; field_simp; unfold denom; ring
  · dsimp only [high]
    try rw [sub_zero]
    positivity
  · have e : 2*(high s w).j^2/s-(high s w).m ≤ (high s w).m := h₂
    rw [sub_le_iff_le_add] at e
    have k := (div_le_iff₀ ha).mp e
    change (2*(2*(high s w).j/s)+0*(high s w).R)^2 ≤
      (2*(4/s)-0)*(2*(high s w).m-0*(high s w).R^2)
    rw [zero_mul, zero_mul, add_zero, sub_zero, sub_zero]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right k ha.le]
  · have h : 16 ≤ (4-3*((s-2)/s/2))*(s+2) := by
      field_simp
      rw [le_div_iff₀ (by positivity)]
      linarith only [hs,sq_nonneg (s-2)]
    change 16 ≤ (4-3*(high s w).ell+0*(high s w).R^2)*(s+2)
    linarith only [h,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ s+2)]
  · dsimp only [high,Weights.f]; field_simp; ring
  · dsimp only [high]; field_simp; ring
  · dsimp only [high]; rw [div_mul_cancel₀ _ ha.ne']
  · exact h₂
  · dsimp only [high]; field_simp; unfold denom; ring
  · dsimp only [high]; field_simp; unfold denom; ring
  · dsimp only [high]; field_simp; unfold denom; ring
  · dsimp only [high,plane,two,trade]; field_simp; unfold denom; ring

theorem tradeZero {s : ℝ} (hs : 2 < s) :
    trade s ((s+1)/2) = coeff s := by
  have ha : 0 < s := by linarith
  have hg := (largeDenom hs (by positivity : 0 ≤ (s+1)/2)).1
  unfold trade coeff
  field_simp
  unfold denom
  ring

theorem tradeFull {s : ℝ} (hs : 2 < s) :
    trade s 0 = (s-2)*(s^2-4*s-1)/(s*(s+1)) := by
  have ha : 0 < s := by linarith
  have hg := (largeDenom hs (le_refl 0)).1
  unfold trade
  field_simp
  unfold denom
  ring


/-- Both coefficient families give the smaller rational function with a
nonnegative residual when the readout difference has weight zero. -/
theorem envelope {s : ℝ} (hs : 2 < s) :
    ∃ (ε : ℝ) (u : Weights), 0 ≤ ε ∧ Valid s (min (one s) (two s)) 0 ε u := by
  have hs' : 0 < s := by linarith
  have ht : 0 < s-2 := sub_pos.mpr hs
  rcases le_total (s^2-s-10) 0 with hc | hc
  · have h : one s ≤ two s := by
      rw [← sub_nonpos, crossover hs]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le hc)
        (by positivity)
    rw [min_eq_left h]
    refine ⟨0, low (s-2), le_rfl, ?_⟩
    have hx := lowValid ht (by linarith only [hc])
    rw [show 2+(s-2) = s by ring] at hx
    exact hx
  · have h : two s ≤ one s := by
      rw [← sub_nonneg, crossover hs]
      exact div_nonneg (mul_nonneg ht.le hc) (by positivity)
    rw [min_eq_right h]
    refine ⟨coeff s, high s ((s+1)/2), sign hs hc, ?_⟩
    have hx := highValid hs hc (by positivity : 0 ≤ (s+1)/2)
    have e : two s-(s-2)*((s+1)/2)/s = 0 := by
      unfold two
      field_simp
    rw [e,tradeZero hs] at hx
    exact hx

end
end Cloning.SupportWeights
