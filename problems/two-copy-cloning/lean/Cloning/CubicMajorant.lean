import Cloning.Cubic

/-!
# Limitation of scalar cubic majorants

The four moments used here are those of the flagged example with a
three-cycle and a partial swap. The matrix-to-moment calculation is
checked separately. Everything below uses ordinary real numbers.
-/

namespace Cloning.CubicMajorant
noncomputable section

def cutoff : ℝ := 3248311/625000
def h : ℝ := -15071056880441/25572963066872
def l : ℝ := 381459838837559201841/527531182460716535296
def m : ℝ := 40042978579385991570493507999/9555076018339637860828412220
def r : ℝ := 10441495679803059784241/968306304956486545920

def swapReal : ℝ := 19/26
def a := 10+6*swapReal
def b := 16+24*swapReal-18*swapReal^3-6*swapReal^4
def c := 4-3*swapReal^4

def eval (u v w z x : ℝ) := u + x*v + x^2*w + x^3*z
def mix (u v w z : ℝ) :=
  (13*(16*u+16*v+48*w+80*z)+3*(a*u+b*v+a*c*w+b*c*z))/16

theorem nodes : -1 < h ∧ h < 0 ∧ 0 < l ∧ 0 < m ∧ 0 < r := by
  norm_num [h,l,m,r]

theorem scale : (4+cutoff)/16 = (5748311:ℝ)/10000000 := by
  norm_num [cutoff]

set_option maxHeartbeats 1100000 in
theorem moments :
    l+m+r = (13*16+3*a)/16 ∧
    -2*l + h*m + 2*r = (13*16+3*b)/16 ∧
    4*l + h^2*m + 4*r = (13*48+3*a*c)/16 ∧
    -8*l + h^3*m + 8*r = (13*80+3*b*c)/16 := by
  norm_num [h,l,m,r,a,b,c,swapReal]

theorem formula (u v w z : ℝ) :
    mix u v w z = l*eval u v w z (-2) + m*eval u v w z h + r*eval u v w z 2 := by
  obtain ⟨ha,hb,hc,hd⟩ := moments
  have h₀ : (l+m+r)*u = ((13*16+3*a)/16)*u := by rw [ha]
  have h₁ : (-2*l+h*m+2*r)*v = ((13*16+3*b)/16)*v := by rw [hb]
  have h₂ : (4*l+h^2*m+4*r)*w = ((13*48+3*a*c)/16)*w := by rw [hc]
  have h₃ : (-8*l+h^3*m+8*r)*z = ((13*80+3*b*c)/16)*z := by rw [hd]
  unfold mix eval
  linarith only [h₀,h₁,h₂,h₃]

theorem strict :
    cutoff + 1/10000000 < 1 + l*(1/(cutoff+2)) + m*(1/(cutoff-h)) +
      r*(1/(cutoff-2)) := by
  norm_num [l,m,r,h,cutoff]

/-- Domination is assumed only at the three displayed eigenvalues. -/
theorem obstruction (s u v w z : ℝ) (hs : 2 < s) (hs' : s ≤ cutoff)
    (hl : 1/(s+2) ≤ eval u v w z (-2)) (hm : 1/(s-h) ≤ eval u v w z h)
    (hr : 1/(s-2) ≤ eval u v w z 2) :
    s+1/10000000 < 1 + mix u v w z := by
  obtain ⟨_,hn,pl,pm,pr⟩ := nodes
  have comp (x : ℝ) (xi : x < s) :
      1/(cutoff-x) ≤ 1/(s-x) :=
    one_div_le_one_div_of_le (sub_pos.mpr xi) (by linarith only [hs'])
  have he := comp (-2) (by linarith only [hs])
  rw [sub_neg_eq_add,sub_neg_eq_add] at he
  have L := mul_le_mul_of_nonneg_left (he.trans hl) pl.le
  have M := mul_le_mul_of_nonneg_left ((comp h (by linarith only [hn,hs])).trans hm) pm.le
  have R := mul_le_mul_of_nonneg_left ((comp 2 hs).trans hr) pr.le
  rw [formula]
  linarith only [L,M,R,hs',strict]

theorem trueSwap :
    1 + ((5197/1000)*a+b)/((5197/1000)^2-c) < 518/100 := by
  norm_num [a,b,c,swapReal]

end
end Cloning.CubicMajorant
