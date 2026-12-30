import Q733.GramAxes
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
An algebraic part of the three-versus-four argument, followed by the
inequalities that use the certificate outputs. The local symmetry equations,
the spin identities and the integer certificate values are inputs.
-/
namespace Q733.PairSpectrum
noncomputable section
open Finset
set_option maxHeartbeats 1800000

/- A traceless complex matrix with rows (x,y) and (z,-x). -/
structure Coeff where
  x : ℂ
  y : ℂ
  z : ℂ

variable {ι : Type}

abbrev Rows (α : Type) := Bool → α → ℂ
abbrev Tensor (α : Type) := Rows (Bool × Bool × α)

def act (m : Coeff) (h : Rows ι) : Rows ι
  | false, u => m.x*h false u + m.y*h true u
  | true, u => m.z*h false u - m.x*h true u

def full (h : Rows ι) : Prop :=
  ∃ i j, h false i*h true j - h false j*h true i ≠ 0

def symmetric (h t : Rows ι) : Prop :=
  ∀ i j, h false i*t true j - h false j*t true i +
    t false i*h true j - t false j*h true i = 0

theorem local_action (h t : Rows ι) (hf : full h) (hs : symmetric h t) :
    ∃ m : Coeff, act m h = t := by
  obtain ⟨r,s,hd⟩ := hf
  let a := h false
  let b := h true
  let c := t false
  let d := t true
  let D := a r*b s-a s*b r
  let x := c r*b s-c s*b r
  let y := a r*c s-a s*c r
  let z := d r*b s-d s*b r
  have nz : D ≠ 0 := hd
  have cr (j : ι) : x*a j+y*b j = D*c j := by
    dsimp [x,y,D,a,b,c]
    linear_combination (h false j) * hs r s - (h false s) * hs r j +
      (h false r) * hs s j
  have dr (j : ι) : z*a j-x*b j = D*d j := by
    dsimp [z,x,D,a,b,c,d]
    linear_combination -(h true s) * hs r j + (h true r) * hs s j
  refine ⟨⟨x/D,y/D,z/D⟩, ?_⟩
  funext i j
  cases i
  · change x/D*a j+y/D*b j=c j
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, cr,
      mul_comm D, mul_div_cancel_right₀ _ nz]
  · change z/D*a j-x/D*b j=d j
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, dr,
      mul_comm D, mul_div_cancel_right₀ _ nz]

theorem row_unique (h : Rows ι) (hf : full h) (x y : ℂ)
    (e : ∀ j, x*h false j + y*h true j = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨i,j,n⟩ := hf
  constructor
  · apply (mul_eq_zero.mp (show x*(h false i*h true j-h false j*h true i) = 0 by
      linear_combination h true j * e i - h true i * e j)).resolve_right n
  · apply (mul_eq_zero.mp (show y*(h false i*h true j-h false j*h true i) = 0 by
      linear_combination h false i * e j - h false j * e i)).resolve_right n

theorem minors (h : Rows ι) (hf : full h) (m n : Coeff)
    (e : act m (act n h) = act n (act m h)) :
    m.y*n.z-n.y*m.z = 0 ∧ m.x*n.y-n.x*m.y = 0 ∧ m.z*n.x-n.z*m.x = 0 := by
  have p := row_unique h hf (m.y*n.z-n.y*m.z) (2*(m.x*n.y-n.x*m.y)) (by
    intro j
    have t := congrFun (congrFun e false) j
    simp only [act] at t
    linear_combination t)
  have q := row_unique h hf (2*(m.z*n.x-n.z*m.x)) (m.z*n.y-n.z*m.y) (by
    intro j
    have t := congrFun (congrFun e true) j
    simp only [act] at t
    linear_combination t)
  exact ⟨p.1,by linear_combination p.2 / 2,by linear_combination q.1 / 2⟩

theorem proportional (h : Rows ι) (m n : Coeff)
    (hm : act m h ≠ 0) (h₁ : m.y*n.z-n.y*m.z = 0)
    (h₂ : m.x*n.y-n.x*m.y = 0) (h₃ : m.z*n.x-n.z*m.x = 0) :
    ∃ r : ℂ, act n h = r • act m h := by
  have aux : ∃ r : ℂ, n.x = r*m.x ∧ n.y = r*m.y ∧ n.z = r*m.z := by
    by_cases hx : m.x = 0
    · by_cases hy : m.y = 0
      · have hz : m.z ≠ 0 := by
          intro hz
          apply hm
          funext i j
          cases i <;> simp [act,hx,hy,hz]
        refine ⟨n.z/m.z, ?_, ?_, div_mul_cancel₀ _ hz |>.symm⟩
        · rw [div_mul_eq_mul_div,eq_div_iff hz]
          linear_combination h₃
        · rw [div_mul_eq_mul_div,eq_div_iff hz]
          linear_combination -h₁
      · refine ⟨n.y/m.y, ?_, (div_mul_cancel₀ _ hy).symm, ?_⟩
        · rw [div_mul_eq_mul_div,eq_div_iff hy]
          linear_combination -h₂
        · rw [div_mul_eq_mul_div,eq_div_iff hy]
          linear_combination h₁
    · refine ⟨n.x/m.x,(div_mul_cancel₀ _ hx).symm, ?_, ?_⟩
      · rw [div_mul_eq_mul_div,eq_div_iff hx]
        linear_combination h₂
      · rw [div_mul_eq_mul_div,eq_div_iff hx]
        linear_combination -h₃
  obtain ⟨r,rx,ry,rz⟩ := aux
  refine ⟨r,?_⟩
  funext i j
  cases i <;> simp only [act, Pi.smul_apply, smul_eq_mul,rx,ry,rz] <;> ring

def second (h : Tensor ι) : Tensor ι :=
  fun b u => h u.1 (b,u.2.1,u.2.2)

def third (h : Tensor ι) : Tensor ι :=
  fun c u => h u.2.1 (u.1,c,u.2.2)

def two (m : Coeff) (h : Tensor ι) : Tensor ι := second (act m (second h))
def three (m : Coeff) (h : Tensor ι) : Tensor ι := third (act m (third h))

theorem distinct12 (h : Tensor ι) (m n : Coeff) :
    act m (two n h) = two n (act m h) := by
  funext a u
  rcases u with ⟨b,c,t⟩
  cases a <;> cases b <;> simp only [two,second,act] <;> ring

theorem distinct13 (h : Tensor ι) (m n : Coeff) :
    act m (three n h) = three n (act m h) := by
  funext a u
  rcases u with ⟨b,c,t⟩
  cases a <;> cases c <;> simp only [three,third,act] <;> ring

theorem distinct23 (h : Tensor ι) (m n : Coeff) :
    two m (three n h) = three n (two m h) := by
  funext a u
  rcases u with ⟨b,c,t⟩
  cases b <;> cases c <;> simp only [two,three,second,third,act] <;> ring

/-- Any two solutions of the local symmetry equations are proportional
provided the first solution is nonzero and three sites have full rank. -/
theorem tensor_line (h x y : Tensor ι) (hn : x ≠ 0)
    (h₁ : full h) (h₂ : full (second h)) (h₃ : full (third h))
    (u : symmetric h x) (v : symmetric h y)
    (p : symmetric (third h) (third x)) (q : symmetric (second h) (second y)) :
    ∃ r : ℂ, y = r • x := by
  obtain ⟨m,hm⟩ := local_action h x h₁ u
  obtain ⟨n,hn'⟩ := local_action h y h₁ v
  obtain ⟨m',hs⟩ := local_action _ _ h₃ p
  obtain ⟨n',ht⟩ := local_action _ _ h₂ q
  have h3 : three m' h = x := by
    rw [three, hs]
    rfl
  have h2 : two n' h = y := by
    rw [two, ht]
    rfl
  have e : act m (act n h) = act n (act m h) := by
    rw [hn', ← h2, distinct12, hm, ← h3, distinct23, h2, ← hn',
        ← distinct13, h3]
  obtain ⟨a,b,c⟩ := minors h h₁ m n e
  rw [← hm, ← hn']
  exact proportional h m n (by rwa [hm]) a b c

theorem line_energy {b c : ℝ} (cert : (271:ℝ)/1000 < 192+100*c+7*b) :
    (108271:ℝ)/1000 < 100*(3+c)+7*b := by linarith only [cert]

theorem kernel_pairs {b c : ℝ} (cert : (271:ℝ)/1000 < 192+100*c+7*b)
    (zero : 3+c = 0) : (773:ℝ)/50 < b := by linarith only [cert,zero]

theorem paired_gap {a b c : ℝ} (cert : (62:ℝ)/1000 < 47+16*c)
    (h : a+b = 2*(3+c)) (hle : a ≤ b) : 1/16 < b := by
  linarith only [cert,h,hle]

theorem zero_pair_gap {a b c : ℝ} (cert : (62:ℝ)/1000 < 47+16*c)
    (h : a+b = 2*(3+c)) (hz : a=0) : 1/8 < b := by
  linarith only [cert,h,hz]

theorem small_singular_values {x y z : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    6*x*y*z ≤ 3*(y^2+z^2) := by
  nlinarith only [mul_nonneg hx (sq_nonneg (y-z)),
    mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (sq_nonneg y) (sq_nonneg z))]

theorem outside_pairs {a b d u w : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4)
    (hd : d ≤ 3*(3-a)) (hu : u ≤ 6) (hw : w = u+a*b) :
    w ≤ 18 - 4*d/3 := by
  linarith only [hd,hu,hw,mul_nonneg ha (sub_nonneg.mpr hb)]

theorem product_separation {b d w : ℝ} (hb : 0 ≤ b)
    (hw : w ≤ 18-4*d/3) (hc : 243*b-4*d < 53) : b*w < 393/100 := by
  have h0 := mul_le_mul_of_nonneg_left hw hb
  by_cases ht : 18-4*d/3 ≤ 0
  · linarith only [h0,mul_nonpos_of_nonneg_of_nonpos hb ht]
  have h1 := mul_lt_mul_of_pos_right hc (lt_of_not_ge ht)
  nlinarith only [h0,h1,sq_nonneg (d-1/8)]

theorem triple_exclusion {ι : Type} [Fintype ι] (r t : ι → ℝ)
    (d : ℝ) (bound : ∑ i, (t i)^2 ≤ 18-4*d/3)
    (cert : 243*(∑ i, (r i)^2)-4*d < 53) : ∑ i, r i*t i ≠ -2 := by
  have hb := sum_nonneg (s := univ) (fun i _ => sq_nonneg (r i))
  have p := product_separation hb bound cert
  intro h
  have c := sum_mul_sq_le_sq_mul_sq univ r t
  rw [h] at c
  linarith only [c,p]

/-- A sum of positive tests with a signed error, in the convention of
the split data file. -/
theorem residual_bound {ι : Type} [Fintype ι] (r m : ι → ℝ)
    {q b d k p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hm : ∀ i, |m i| ≤ 1)
    (hi : q*(243*b-4*d) + p = k + ∑ i, r i*m i)
    (hc : k + ∑ i, |r i| < 53*q) : 243*b-4*d < 53 := by
  have h : ∑ i, r i*m i ≤ ∑ i, |r i| := by
    refine sum_le_sum (fun i _ => ?_)
    calc
      _ ≤ |r i*m i| := le_abs_self _
      _ = |r i| * |m i| := abs_mul _ _
      _ ≤ |r i| * 1 := mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)
      _ = _ := mul_one _
  apply lt_of_mul_lt_mul_left _ hq.le
  linarith only [hp,hi,h,hc]

/-- On the three singular values at each of the three pairs. -/
theorem determinant_budget (x y z d r : Fin 3 → ℝ)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ 1)
    (maj : ∀ i, (r i)^2 ≤ (x i)^2)
    (det : ∀ i, d i ≤ 6*x i*y i*z i)
    (norm : ∑ i, ((x i)^2+(y i)^2+(z i)^2) = 3) :
    ∑ i, d i ≤ 3*(3 - ∑ i, (r i)^2) := by
  have h : ∑ i, d i ≤ ∑ i, 3*((x i)^2+(y i)^2+(z i)^2-(r i)^2) := by
    refine sum_le_sum (fun i _ => ?_)
    linarith only [det i,maj i,small_singular_values (y := y i) (z := z i) (lo i) (hi i)]
  rwa [← mul_sum, sum_sub_distrib, norm] at h

theorem outer_magnetization {l t : ℝ} (hl : l = 5) (ht : -2 ≤ t) :
    0 < (l^2+1)/2+l*t - (5+3*t) := by
  rw [hl]
  linarith only [ht]

end
end Q733.PairSpectrum
