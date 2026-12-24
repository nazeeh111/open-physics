import Cloning.Pinching
import Mathlib.Tactic.LinearCombination

/-!
# The parity case in the commuting-readout qubit game

The local scalar comparison allows arbitrary complex gates before
taking absolute values. The passage from the physical projections to
these real scalar data is given in the paper.
-/

namespace Cloning.Qubit
noncomputable section

def n (x : ℝ) : ℝ := 2*(1+x)
def H (l x : ℝ) : ℝ := (l+3)^2-8*(l+1)*x^2
def F (l x h : ℝ) : ℝ := n x*(3*l+1+h)
def J (l x h y : ℝ) : ℝ :=
  2*l*n y + (n y)^2/(2*n x)*(l+1+H l y/h)

theorem radicand (l x : ℝ) :
    H l x = (l-1)^2 + 8*(l+1)*(1-x^2) := by
  unfold H
  ring

theorem growthSquare (l x : ℝ) :
    H l x - (l+3-4*x^2)^2 = 16*x^2*(1-x^2) := by
  unfold H
  ring

theorem length {x : ℝ} (hx : 0 ≤ x) : 0 < n x := by
  unfold n
  linarith

theorem quarticFactor {l x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hr : h^2 = H l x) (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) (y : ℝ) :
    2*n x*h*(J l x h x - J l x h y) =
    (n x-n y)^2*(4*(l+1)*x*(n x+2*n y)+2*(l+1)*(n y)^2+2*l*h) := by
  have hn := length hx
  have t : H l y = h^2+8*(l+1)*(x^2-y^2) := by
    rw [hr]
    unfold H
    ring
  have r : 2*n x*h*J l x h y =
      4*n x*h*l*n y+(n y)^2*((l+1)*h+H l y) := by
    unfold J
    field_simp
    ring
  have q : 2*n x*h*J l x h x =
      4*n x*h*l*n x+(n x)^2*((l+1)*h+H l x) := by
    unfold J
    field_simp
    ring
  rw [mul_sub, q, r, ← hr, t]
  unfold n
  linear_combination (4*(x-y)*(2+x+y)) * hs

theorem quarticBound {l x h y : ℝ} (hl : 4 ≤ l) (hx : 0 ≤ x) (hh : 0 < h)
    (hr : h^2 = H l x) (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) (hy : 0 ≤ y) :
    J l x h y ≤ J l x h x := by
  have hn := length hx
  have hm := length hy
  have hp : 0 < l := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*n x*h by positivity)
  rw [quarticFactor hx hh hr hs]
  positivity

theorem quarticAt {l x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hr : h^2 = H l x) :
    J l x h x = 2*l*n x+n x*(l+1+h)/2 := by
  have hn := length hx
  unfold J
  rw [← hr]
  field_simp
  ring

theorem supportSquare {l x h y k : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hk : k^2 = H l y) :
    2*n x*h*(J l x h y+n x*(l+1+h)/2-F l y k) =
        (l+1)*h*(n y-n x)^2+(n y*k-n x*h)^2 := by
  have hn := length hx
  unfold J F
  rw [← hk]
  field_simp
  ring

theorem scalarMaximum {l x h y k : ℝ} (hl : 4 ≤ l) (hx : 0 ≤ x) (hh : 0 < h)
    (hr : h^2 = H l x) (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) (hy : 0 ≤ y)
    (hk : k^2 = H l y) : F l y k ≤ F l x h := by
  have hn := length hx
  have hp : 0 < l := by linarith
  have hq := quarticBound hl hx hh hr hs hy
  rw [quarticAt hx hh hr] at hq
  have he : 0 ≤ J l x h y+n x*(l+1+h)/2-F l y k := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*n x*h by positivity)
    rw [supportSquare hx hh hk]
    positivity
  unfold F at *
  linarith

theorem reflectionStep {H a b u v t : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hl : u+v*a < H) (hr : u+v*b < H) : u+v*t < H := by
  rcases le_total 0 v with hv|hv
  · linarith only [hr, mul_le_mul_of_nonneg_left hb hv]
  · linarith only [hl, mul_le_mul_of_nonpos_left ha hv]

theorem ceilingPrice {K a b : ℕ} (hk : 0 < K)
    (h : K*K ≤ a*b) (m n : ℝ) :
    2*K*m*n ≤ a*m^2+b*n^2 := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun he => by
    rw [he,zero_mul] at h
    exact (Nat.not_lt_of_ge h) (Nat.mul_pos hk hk)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have h' : (K:ℝ)*K ≤ a*b := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ ha'
  nlinarith only [sq_nonneg ((a:ℝ)*m-K*n), mul_le_mul_of_nonneg_right h' (sq_nonneg n)]

theorem projectionSquares (x y z w : ℝ) :
    (x^2+y^2)*(z^2+w^2)+(2*x*y)*(2*z*w)+(x^2-y^2)*(z^2-w^2) =
        2*(x*z+y*w)^2 := by ring

theorem averageNorm (x y z w : ℝ) :
    (x^2+y^2)*(z^2+w^2) - (x*z+y*w)^2 = (x*w-y*z)^2 := by ring

theorem geometry {C S : ℝ} (hc : 0 ≤ C) (hs : 0 ≤ S) (hu : S ≤ 1) :
    (n (C*S))^2*(C*S)^2 ≤ 4*(C+S)^2*C^2 := by
  have ht : 0 ≤ 1-S^2 := by nlinarith
  have h : (1+C*S)*S ≤ C+S := by nlinarith [mul_nonneg hc ht]
  have p : ((1+C*S)*S)^2 ≤ (C+S)^2 := pow_le_pow_left₀ (by positivity) h 2
  unfold n
  nlinarith only [mul_le_mul_of_nonneg_right p (sq_nonneg C)]

theorem geomBound {n0 n1 H D C S : ℝ} (hc : 0 ≤ C) (hs : 0 ≤ S) (hu : S ≤ 1)
    (ha : n0+n1=2*n (C*S)) (hb : n0*n1=4*(C+S)^2)
    (hd : D=(n0-n1)^2/4) (hh : H=n0*n1*(1-C^2)) :
    H+D ≤ (n (C*S))^2*(1-(C*S)^2) := by
  have he : (n (C*S))^2-D-H=4*(C+S)^2*C^2 := by
    rw [hd, hh]
    linear_combination -(n0+n1+2*n (C*S))/4 * ha + C^2 * hb
  linarith only [he,geometry hc hs hu]

theorem productBounds (a b y : ℝ) (hy : 0 < y) :
    a*b ≤ y*a^2+b^2/(4*y) := by
  have h : a*b-y*a^2 ≤ b^2/(4*y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (2*y*a-b)]
  linarith only [h]

theorem collectCoefficients {l b h : ℝ} (hl : 4 ≤ l) (hb : 0 < b) (hh : 0 < h)
    (N u v : ℝ) :
    2*l*N+(l+3)/(b*h)*u +
     (l+1)^2*N^2/(4*(b*(l+1)/2)) +
     (l+1)^2*(u+v)/(4*(b*h*(l+1)/(2*(l+3)))) +
     (l-1)^2*(N^2-u)/(4*(b*h/2)) =
    2*l*N+((l+1)*N^2+((l-1)^2*N^2+8*(l+1)*u+(l+1)*(l+3)*v)/h)/(2*b) := by
  have h₁ : 0 < l+1 := by linarith
  have h₃ : 0 < l+3 := by linarith
  field_simp
  ring

theorem collectFirst {l b h : ℝ} (hl : 4 ≤ l) (u : ℝ) :
    u^2 / ((l+3)/(b*h)) + b*(l+1)/2 +
       b*h*(l+1)/(2*(l+3))*u^2 + b*h/2*(1-u^2) =
       b*(l+1+h)/2 := by
  have h₃ : 0 < l+3 := by linarith
  field_simp
  ring

theorem secondBound {l h x y u v : ℝ} (hl : 4 ≤ l) (hu : l ≤ 5) (hx : 0 ≤ x)
    (hh : 0 < h) (hv : 0 ≤ v) (hg : u+v ≤ (n y)^2*(1-y^2)) :
    2*l*n y+((l+1)*(n y)^2+((l-1)^2*(n y)^2+8*(l+1)*u+
      (l+1)*(l+3)*v)/h)/(2*n x) ≤ J l x h y := by
  have hb := length hx
  have h₁ : 0 < l+1 := by linarith
  have he : (l-1)^2*(n y)^2+8*(l+1)*u+(l+1)*(l+3)*v ≤ (n y)^2 * H l y := by
    rw [radicand]
    nlinarith only [mul_le_mul_of_nonneg_left hg h₁.le,
      mul_nonneg (mul_nonneg h₁.le (sub_nonneg.mpr hu)) hv]
  have hp := div_le_div_of_nonneg_right he hh.le
  have hq := div_le_div_of_nonneg_right (add_le_add_right hp ((l+1)*(n y)^2))
    (show 0 ≤ 2*n x by positivity)
  unfold J
  simp only [div_eq_mul_inv] at hq ⊢
  linarith only [hq]

section Elimination

def P (l : ℝ) : ℝ :=
  32*l^8+32*l^7-640*l^6-939*l^5+2668*l^4+3102*l^3-3956*l^2-1579*l+256

def liftP (x : ℝ) : ℝ :=
   776405*x+1588980*x^2+1198078*x^3+475408*x^4+109141*x^5+
   14592*x^6+1056*x^7+32*x^8

theorem shiftPoly (x : ℝ) : P (4+x) = liftP x-149356 := by
  unfold P liftP
  ring

theorem strictPoly {l r : ℝ} (hl : 4 ≤ l) (hr : l < r) : P l < P r := by
  have h : l-4 < r-4 := by linarith
  have hn : 0 ≤ l-4 := by linarith
  have he (y : ℝ) : P y = liftP (y-4)-149356 := by
    have h0 := shiftPoly (y-4)
    rwa [show 4+(y-4)=y by ring] at h0
  rw [he l, he r]
  unfold liftP
  gcongr

theorem polyBracket {l : ℝ} (hl : 4 ≤ l) (hp : P l = 0) :
    (571538751496186892 : ℝ)/10^18 < (l+5)/16 ∧
      (l+5)/16 < (571538751496186893 : ℝ)/10^18 := by
  let u : ℝ := 16*((571538751496186892 : ℝ)/10^18)-5
  let v : ℝ := 16*((571538751496186893 : ℝ)/10^18)-5
  have hu : P u < 0 := by norm_num [u, P]
  have hv : 0 < P v := by norm_num [v, P]
  have hlu : u < l := by
    by_contra! hf
    rcases hf.eq_or_lt with he|he
    · rw [← he, hp] at hu
      exact (lt_irrefl _ hu)
    · exact (lt_asymm (strictPoly hl he) (by linarith only [hu,hp]))
  have hlv : l < v := by
    by_contra! hf
    rcases hf.eq_or_lt with he|he
    · rw [he, hp] at hv
      exact (lt_irrefl _ hv)
    · have hv' : 4 ≤ v := by norm_num [v]
      exact (lt_asymm (strictPoly hv' he) (by linarith only [hv,hp]))
  dsimp [u] at hlu
  dsimp [v] at hlv
  constructor <;> linarith

def d (l : ℝ) : ℝ := l*(l-1)*(3*l+1)
def e (l : ℝ) : ℝ := l^2*(l-1)^2*(l+1)
def f (l m : ℝ) : ℝ := 32*m^4-64*m^3+32*l*m^2-4*d l*m+e l
def g (l m : ℝ) : ℝ := 32*m^3-48*m^2+16*l*m-d l

theorem doubleRoot {l x h : ℝ} (hl : 4 ≤ l) (he : F l x h = l*(l^2-1))
    (hr : h^2 = H l x) (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) :
    f l (1+x) = 0 ∧ g l (1+x) = 0 := by
  have hp : 0 < l+1 := by linarith
  unfold F n at he
  unfold H at hr
  unfold f g e d
  constructor
  · apply (mul_eq_zero.mp (show (l+1) * (32*(1+x)^4-64*(1+x)^3+32*l*(1+x)^2-
        4*(l*(l-1)*(3*l+1))*(1+x)+l^2*(l-1)^2*(l+1)) = 0 from ?_)).resolve_left hp.ne'
    linear_combination -(l*(l^2-1)-2*(1+x)*(3*l+1)+2*(1+x)*h)*he +
      4*(1+x)^2 * hr
  · apply (mul_eq_zero.mp (show (l+1) * (32*(1+x)^3-48*(1+x)^2+16*l*(1+x)-
        l*(l-1)*(3*l+1)) = 0 from ?_)).resolve_left hp.ne'
    linear_combination (3*l+1)*he - 2*(1+x)*hs + 2*(1+x)*hr

def aa (l : ℝ) : ℝ := 32*l-48
def bb (l : ℝ) : ℝ := 16*l-6*d l
def cc (l : ℝ) : ℝ := 2*e l-d l
def rr (l : ℝ) : ℝ := 32*((bb l)^2-aa l*cc l)+48*aa l*bb l+16*l*(aa l)^2
def tt (l : ℝ) : ℝ := (32*bb l+48*aa l)*cc l-d l*(aa l)^2

set_option maxHeartbeats 750000 in
theorem resultantIdentity (l : ℝ) :
    aa l * (tt l)^2 - bb l * rr l * tt l + cc l * (rr l)^2 =
    65536*l^3*(l-1)^4*(2*l-3)^2*P l := by
  unfold P rr tt aa bb cc d e
  ring

theorem eliminate {l m : ℝ} (hl : 4 ≤ l) (hf : f l m = 0) (hg : g l m = 0) :
    P l = 0 := by
  have hq : aa l*m^2+bb l*m+cc l = 0 := by
    unfold f at hf
    unfold g at hg
    unfold aa bb cc
    linear_combination 2*hf+(1-2*m)*hg
  have ht : rr l*m+tt l = 0 := by
    unfold rr tt
    unfold g at hg
    linear_combination (aa l)^2 * hg - (32*aa l*m-32*bb l-48*aa l) * hq
  have hv : aa l * (tt l)^2 - bb l * rr l * tt l + cc l * (rr l)^2 = 0 := by
    linear_combination (rr l)^2 * hq +
      (aa l*(tt l-rr l*m)-bb l*rr l)*ht
  rw [resultantIdentity] at hv
  have h₁ : 0 < l := by linarith
  have h₂ : 0 < l-1 := by linarith
  have h₃ : 0 < 2*l-3 := by linarith
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

theorem exactScore {l x h : ℝ} (hl : 4 ≤ l) (he : F l x h = l*(l^2-1))
    (hr : h^2 = H l x) (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) :
    P l = 0 ∧ (571538751496186892 : ℝ)/10^18 < (l+5)/16 ∧
      (l+5)/16 < (571538751496186893 : ℝ)/10^18 := by
  obtain ⟨hf,hg⟩ := doubleRoot hl he hr hs
  have hp := eliminate hl hf hg
  exact ⟨hp, polyBracket hl hp⟩

end Elimination

section Assembly

theorem threeSquares {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (α β v k L R S : ℝ) :
    α*β*(L+R*v+S*k) ≤
    (a+b*v^2+c*k^2)*α^2 + (L^2/(4*a)+R^2/(4*b)+S^2/(4*c))*β^2 := by
  have h0 := productBounds α (β*L) a ha
  have h1 := productBounds (α*v) (β*R) b hb
  have h2 := productBounds (α*k) (β*S) c hc
  simp only [div_eq_mul_inv] at h0 h1 h2 ⊢
  linarith only [h0,h1,h2]

set_option maxHeartbeats 550000 in
theorem localBound {l x h y H0 D r u v m : ℝ} (hl : 4 ≤ l) (hu : l ≤ 5)
    (hx : 0 ≤ x) (hh : 0 < h) (hr : h^2 = H l x)
    (hs : (3*l+1+h)*h = 8*(l+1)*x*(1+x)) (hy : 0 ≤ y)
    (hd : 0 ≤ D) (hg : H0+D ≤ (n y)^2*(1-y^2))
    (hm : m^2 = 1-r^2) (hp : u^2 = H0+D) (hq : v^2 = (n y)^2-H0)
    (α β : ℝ) :
    (r^2/((l+3)/(n x*h))) * α^2 + (2*l*n y+(l+3)/(n x*h)*H0)*β^2 +
      α*β*((l+1)*n y+(l+1)*u*r+(l-1)*v*m) ≤
       n x*(l+1+h)/2*α^2+(2*l*n x+n x*(l+1+h)/2)*β^2 := by
  have hn := length hx
  have h1 : 0 < l+1 := by linarith
  have h2 : 0 < l+3 := by linarith
  have hw := threeSquares (a:=n x*(l+1)/2) (b:=n x*h*(l+1)/(2*(l+3)))
    (c:=n x*h/2) (by positivity) (by positivity) (by positivity)
    α β r m ((l+1)*n y) ((l+1)*u) ((l-1)*v)
  rw [hm, mul_pow (l+1) (n y), mul_pow (l+1) u, mul_pow (l-1) v, hp, hq] at hw
  have h0 := collectFirst (b:=n x) (h:=h) hl r
  have h3 := collectCoefficients hl hn hh (n y) H0 D
  have h4 := secondBound hl hu hx hh hd hg
  have h5 := quarticBound hl hx hh hr hs hy
  rw [quarticAt hx hh hr] at h5
  have ha := congrArg (fun z : ℝ => z*α^2) h0
  have hb := mul_le_mul_of_nonneg_right
    (le_trans h3.le (le_trans h4 h5)) (sq_nonneg β)
  dsimp only at ha
  linarith only [ha,hb,hw]

theorem closeTwoSides {l x h f0 f1 : ℝ} (α β : ℝ)
    (he : F l x h = l*(l^2-1))
    (h0 : f0 ≤ n x*(l+1+h)/2*α^2+(2*l*n x+n x*(l+1+h)/2)*β^2)
    (h1 : f1 ≤ n x*(l+1+h)/2*β^2+(2*l*n x+n x*(l+1+h)/2)*α^2) :
    f0+f1 ≤ l*(l^2-1)*(α^2+β^2) := by
  rw [← he]
  unfold F
  linarith only [h0,h1]

theorem endpointCriterion {a b l X Y Z : ℝ} (hl : 1 < l)
    (hp : X ≤ a+b+Y+Z) (hz : (l^2-1)*(Y-l*Z) ≤ l*(l^2-1)*(a+b)) :
    X ≤ (1+l)*(a+b+Z) := by
  have h0 : 0 < l^2-1 := by nlinarith
  rw [show l*(l^2-1)*(a+b)=(l^2-1)*(l*(a+b)) by ring] at hz
  linarith only [hp, le_of_mul_le_mul_left hz h0]

theorem twoCapValues :
    ((4:ℚ)*10^7+51568000-111)/(16*10^7)=57229930625/10^11 ∧
    ((4:ℚ)*10^7+51264000-6245)/(16*10^7)=57036096875/10^11 := by
  norm_num

end Assembly

end
end Cloning.Qubit
