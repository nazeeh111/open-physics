import CQC.Radial

/-! Reduction to the ten pairs of vertices in the mixed moment estimate.
The data name the coefficients of the trace forms. Their nonnegativity
at the vertices and the initial entropy estimate are external inputs. -/

noncomputable section
namespace CQC.MomentCost

def c (l g : ℝ) := l/3+(2-l)*g

def fee (g : ℝ) := (195/87)*g

structure Data where
  fixed : ℝ
  pj : ℝ
  pe : ℝ
  jj : ℝ
  ej : ℝ
  ee : ℝ
  ee_nonneg : 0 ≤ ee

def phi (d : Data) (l g : ℝ) :=
  d.fixed + 2*l*d.pj + 2*c l g*d.pe - 7/5*d.jj - fee g*d.ee -
    60/17*(d.jj-2*g*d.ej+g^2*d.ee)

def box (l g : ℝ) : Prop :=
  1 ≤ l ∧ l ≤ 41/40 ∧ 0 ≤ g ∧ g ≤ 87/10000

def corner (l g : ℝ) : Prop :=
  (l = 1 ∨ l = 41/40) ∧ (g = 0 ∨ g = 87/10000)

theorem slope {l g : ℝ} (h : box l g) : 0 ≤ c l g ∧ c l g ≤ 351/1000 := by
  rcases h with ⟨hl,hl',hg,hg'⟩
  unfold c
  have hp := mul_nonneg (by linarith : 0 ≤ 2-l) hg
  have hq := mul_le_of_le_one_left hg (by linarith : 2-l ≤ 1)
  constructor <;> linarith

theorem norm_test {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/5) (hz : z ≤ 1/5) :
    94/1000+99/1000*z+110/1000*x+303/1000*x*z ≤ 148/1000 := by
  linarith only [hx',hz,mul_le_mul_of_nonneg_left hz hx]

theorem square_cost {x l g : ℝ} (h : box l g) (hx : x^2/5 ≤ g) :
    (1+200/77)*(c l g)^2*x^2 ≤ fee g := by
  have hc := pow_le_pow_left₀ (slope h).1 (slope h).2 2
  unfold fee
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg x),hx,sq_nonneg x]

def skewCharge : ℝ := (3/2)*(277/200)*(148/1000)^2

theorem weighted_cost {x l g u v w : ℝ} (h : box l g) (hx : x^2/5 ≤ g)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (277/200)*((201/200)^2*u+(3/2)*(148/1000)^2*w)
      +(1+200/77)*(c l g)^2*x^2*v ≤
      (7/5)*u+fee g*v+skewCharge*w := by
  unfold skewCharge
  linarith only [hu,mul_le_mul_of_nonneg_right (square_cost h hx) hv]

theorem skew {s i j : ℝ} (hs : 0 ≤ s)
    (hi : i ≤ s/25) (hj : j ≤ (1+2/15+1/25)*s) :
    485/100*i+99/1000*j ≤ (1/3-skewCharge/2)*s := by
  unfold skewCharge
  linarith

/-- Algebra of the translated test. The two arguments a and b
represent a centered label and the eigenvalue of the other test
when checking the scalar factors in a trace pairing. -/
theorem translate (x z l g a b : ℝ) :
    (a+l*x)*(b-g*z*a) + x*z*(l/3)*a + g*z*((a+x)^2-x^2)
      = (a+l*x)*b + c l g*x*z*a := by
  unfold c
  ring

theorem first_coordinate (d : Data) (l g : ℝ) :
    (41/40-l)*phi d 1 g + (l-1)*phi d (41/40) g =
      (1/40)*phi d l g := by
  unfold phi c fee
  ring

theorem second_coordinate (d : Data) (l g : ℝ) :
    (87/10000-g)*phi d l 0 + g*phi d l (87/10000) =
    87/10000*phi d l g - 60/17*(87/10000)*g*(87/10000-g)*d.ee := by
  unfold phi c fee
  ring

theorem extend (d : Data) (r : ℝ)
    (h : ∀ l g, corner l g → r ≤ phi d l g) {l g : ℝ} (box0 : box l g) :
    r ≤ phi d l g := by
  rcases box0 with ⟨hl,hl',hg,hg'⟩
  have ha : ∀ t : ℝ, t = 1 ∨ t = 41/40 → r ≤ phi d t g := by
    intro t ht
    have p := mul_le_mul_of_nonneg_left (h t 0 ⟨ht,Or.inl rfl⟩) (sub_nonneg.mpr hg')
    have q := mul_le_mul_of_nonneg_left (h t _ ⟨ht,Or.inr rfl⟩) hg
    have j := mul_nonneg (mul_nonneg hg (sub_nonneg.mpr hg')) d.ee_nonneg
    linarith only [p,q,j,second_coordinate d t g]
  have u := mul_le_mul_of_nonneg_left (ha _ (Or.inl rfl)) (sub_nonneg.mpr hl')
  have v := mul_le_mul_of_nonneg_left (ha _ (Or.inr rfl)) (sub_nonneg.mpr hl)
  linarith only [u,v,first_coordinate d l g]

def paired (d f : Data) (l g m h i j : ℝ) :=
  (phi d l g+phi f m h)/2+485/100*i+99/1000*j

theorem both (d f : Data) (i j L : ℝ)
    (hc : ∀ l g m h, corner l g → corner m h →
      L/2000 ≤ paired d f l g m h i j)
    {l g m h : ℝ} (hd : box l g) (hf : box m h) :
    L/2000 ≤ paired d f l g m h i j := by
  let P := 2*(L/2000-485/100*i-99/1000*j)
  have ht : P - phi f m h ≤ phi d l g := by
    refine extend d _ ?_ hd
    intro a b ha
    have hq : P - phi d a b ≤ phi f m h := by
      refine extend f _ ?_ hf
      intro u v hu
      have hw := hc a b u v ha hu
      unfold paired at hw
      dsimp [P]
      linarith only [hw]
    linarith only [hq]
  dsimp [P] at ht
  unfold paired
  linarith only [ht]

theorem bits (d f : Data) {l g m h i j s L G : ℝ}
    (hd : box l g) (hf : box m h) (hs : 0 ≤ s)
    (hi : i ≤ s/25) (hj : j ≤ (1+2/15+1/25)*s)
    (hc : ∀ a b u v, corner a b → corner u v →
      L/2000 ≤ paired d f a b u v i j)
    (he : (phi d l g+phi f m h)/2+(1/3-skewCharge/2)*s ≤ 2*G) :
    L / (4000 * Real.log 2) ≤ G / Real.log 2 := by
  have h₀ := both d f i j L hc hd hf
  unfold paired at h₀
  have hn : L/4000 ≤ G := by linarith only [h₀,he,skew hs hi hj]
  rw [show L/(4000*Real.log 2) = L/4000/Real.log 2 by ring]
  exact div_le_div_of_nonneg_right hn (Real.log_pos (by norm_num : (1:ℝ)<2)).le

end CQC.MomentCost
