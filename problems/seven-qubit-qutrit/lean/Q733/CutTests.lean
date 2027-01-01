import Q733.LocalFields

/-!
Some algebra in the cut and pair-rank arguments, and the criterion used
by the independent checker for a family of binary quadratics. The
seven-qubit reductions and enumeration are outside this module.
-/
namespace Q733.CutTests
noncomputable section
set_option maxHeartbeats 2400000

/-- A homogeneous quadratic on the proposed product line. -/
def ev (a b c x y : ℂ) : ℂ := a*x^2+b*(x*y)+c*y^2

/-- The three signed minors of two coefficient rows. -/
def left (b c e f : ℂ) := b*f-c*e
def middle (a c d f : ℂ) := c*d-a*f
def right (a b d e : ℂ) := a*e-b*d

/-- At a common zero the vector of minors is proportional to the evaluation vector. -/
theorem proportional (a b c d e f x y : ℂ)
    (u : ev a b c x y=0) (v : ev d e f x y=0) :
    left b c e f*(x*y)=middle a c d f*x^2 ∧
    left b c e f*y^2=right a b d e*x^2 ∧
    middle a c d f*y^2=right a b d e*(x*y) := by
  unfold ev at u v
  unfold left middle right
  refine ⟨?_,?_,?_⟩
  · linear_combination f*u - c*v
  · linear_combination b*v - e*u
  · linear_combination d*u - a*v

/-- The conic equation, including a zero at infinity. -/
theorem conic (A B C x y : ℂ) (nz : x≠0 ∨ y≠0)
    (p : A*(x*y)=B*x^2) (q : A*y^2=C*x^2) (r : B*y^2=C*(x*y)) :
    A*C=B^2 := by
  rcases nz with hx | hy
  · have t : (A*C-B^2)*x^3=0 := by
      linear_combination (B*x+A*y)*p - (A*x)*q
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (pow_ne_zero 3 hx))
  · have t : (A*C-B^2)*y^3=0 := by
      linear_combination (C*y)*q - (B*y+C*x)*r
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (pow_ne_zero 3 hy))

/-- Every remaining equation must vanish at the same projective point. -/
theorem transfer (A B C a b c x y : ℂ) (nz : x≠0 ∨ y≠0)
    (p : A*(x*y)=B*x^2) (q : A*y^2=C*x^2) (r : B*y^2=C*(x*y))
    (h : ev a b c x y=0) : a*A+b*B+c*C=0 := by
  unfold ev at h
  rcases nz with hx | hy
  · have t : (a*A+b*B+c*C)*x^2=0 := by
      linear_combination A*h - b*p - c*q
    exact (mul_eq_zero.mp t).resolve_right (pow_ne_zero 2 hx)
  · have t : (a*A+b*B+c*C)*y^2=0 := by
      linear_combination C*h + a*q + b*r
    exact (mul_eq_zero.mp t).resolve_right (pow_ne_zero 2 hy)

/-- Recover the common root without extracting a square root or dividing. -/
theorem recover (ι : Type) (a b c : ι → ℂ) (A B C : ℂ)
    (nz : A≠0 ∨ B≠0 ∨ C≠0) (eq : A*C=B^2)
    (h : ∀ i, a i*A + b i*B + c i*C=0) :
    ∃ x y : ℂ, (x≠0 ∨ y≠0) ∧ ∀ i, ev (a i) (b i) (c i) x y=0 := by
  by_cases u : A=0
  · rw [u, zero_mul] at eq
    have v : B=0 := by
      by_contra hv
      exact pow_ne_zero 2 hv eq.symm
    have w := (nz.resolve_left (not_not.mpr u)).resolve_left (not_not.mpr v)
    refine ⟨0,1,Or.inr one_ne_zero,?_⟩
    intro i
    have t := h i
    rw [u,v] at t
    have k : c i*C=0 := by linear_combination t
    have l := (mul_eq_zero.mp k).resolve_right w
    simp [ev,l]
  · refine ⟨A,B,Or.inl u,?_⟩
    intro i
    unfold ev
    linear_combination A*(h i) - (c i)*eq

/-- Exact equivalence for any family with two independent coefficient rows. -/
theorem common_root {ι : Type} (a b c : ι → ℂ) (i j : ι)
    (A B C : ℂ) (hA : A=left (b i) (c i) (b j) (c j))
    (hB : B=middle (a i) (c i) (a j) (c j))
    (hC : C=right (a i) (b i) (a j) (b j)) (nz : A≠0 ∨ B≠0 ∨ C≠0) :
    (∃ x y : ℂ, (x≠0 ∨ y≠0) ∧ ∀ t, ev (a t) (b t) (c t) x y=0) ↔
    (A*C=B^2 ∧ ∀ t, a t*A+b t*B+c t*C=0) := by
  constructor
  · rintro ⟨x,y,n,h⟩
    obtain ⟨p,q,r⟩ := proportional _ _ _ _ _ _ _ _ (h i) (h j)
    rw [← hA,← hB] at p
    rw [← hA,← hC] at q
    rw [← hB,← hC] at r
    exact ⟨conic _ _ _ _ _ n p q r,fun t => transfer _ _ _ _ _ _ _ _ n p q r (h t)⟩
  · rintro ⟨eq,h⟩
    exact recover ι a b c A B C nz eq h

/-- The two selected rows cut out a nonzero complementary factor. -/
theorem complementary (a b c d x y : ℂ) (det : a*d-b*c ≠ 0) (nz : x≠0 ∨ y≠0) :
    (a*x+b*y)*c-(c*x+d*y)*a ≠ 0 ∨ (a*x+b*y)*d-(c*x+d*y)*b ≠ 0 := by
  rcases nz with hx | hy
  · right
    rw [show (a*x+b*y)*d-(c*x+d*y)*b=(a*d-b*c)*x by ring]
    exact mul_ne_zero det hx
  · left
    rw [show (a*x+b*y)*c-(c*x+d*y)*a= -((a*d-b*c)*y) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero det hy)

/-- The exceptional case of the quartic calculation. -/
theorem quartic (a b d c u x : ℂ) (nz : x≠0)
    (h : 2*a*u= -c*x) (k : c*u=2*b*d*x) : c^2= -4*a*b*d := by
  have r : (c^2+4*a*b*d)*x=0 := by linear_combination c*h - 2*a*k
  have t := (mul_eq_zero.mp r).resolve_right nz
  linear_combination t

/-- All three indices give the same mixed term. -/
theorem equal_mixed (a b c L : ℂ) (p : a+b= -L) (q : a+c= -L) (r : b+c= -L) :
    2*a= -L ∧ 2*b= -L ∧ 2*c= -L := by
  exact ⟨by linear_combination p+q-r,by linear_combination p+r-q,by linear_combination q+r-p⟩

/-- The three different leaf parameters give an invertible system. -/
theorem three_leaves (a b c x y z : ℂ) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (p : x+y+z=0) (q : a*x+b*y+c*z=0) (r : a^2*x+b^2*y+c^2*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have h : (a-b)*(a-c)*x=0 := by linear_combination r - (b+c)*q + b*c*p
  have k : (b-a)*(b-c)*y=0 := by linear_combination r - (a+c)*q + a*c*p
  have u := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ac))
  have v := (mul_eq_zero.mp k).resolve_left (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ab)) (sub_ne_zero.mpr bc))
  exact ⟨u,v,by linear_combination p-u-v⟩

/-- A double and two singletons require all four equations. -/
theorem opposite (H A B C : ℂ) (p : H+A+B+C=0) (q : H-A-B+C=0)
    (r : H-A+B-C=0) (s : H+A-B-C=0) : H=0 := by
  linear_combination (p+q+r+s)/4

/-- Each central pair entry is determined by the top entry. -/
theorem pair_entries (a b x y z t : ℂ) (p : a*(x+y)+b*t=0)
    (q : a*(x+z)+b*t=0) (r : a*(y+z)+b*t=0) :
    2*a*x= -b*t ∧ 2*a*y= -b*t ∧ 2*a*z= -b*t := by
  exact ⟨by linear_combination p+q-r,by linear_combination p+r-q,by linear_combination q+r-p⟩

open Q733.LocalFields

/-- The five-site version of the shift in the one-dimensional kernel. -/
theorem five_shift (a b c d e f x y z t : ℂ) (hm : minor a b c d e ≠ 0)
    (h : hit a b c d e f x (2*y) (3*z) (4*t))
    (g : hit a b c d e f 0 (3*x) (2*y) z) :
    x=0 ∧ y=0 ∧ z=0 := by
  by_cases ht : 4*t=0
  · rw [ht] at h
    obtain ⟨p,q,r⟩ := zero_last a b c d e f _ _ _ hm h
    exact ⟨p,by linear_combination q/2,by linear_combination r/3⟩
  obtain ⟨l,m,n⟩ := g
  obtain ⟨p,q,r⟩ := h
  have aux : hit a b c d e f (z*x) (z*(2*y)-4*t*(3*x)) (z*(3*z)-4*t*(2*y)) 0 := by
    refine ⟨?_,?_,?_⟩
    · linear_combination z*p - (4*t)*l
    · linear_combination z*q - (4*t)*m
    · linear_combination z*r - (4*t)*n
  obtain ⟨i,j,k⟩ := zero_last a b c d e f _ _ _ hm aux
  by_cases hz : z=0
  · rw [hz] at j k
    have u : 4*t*(3*x)=0 := by linear_combination -j
    have v : 4*t*(2*y)=0 := by linear_combination -k
    have x0 := (mul_eq_zero.mp u).resolve_left ht
    have y0 := (mul_eq_zero.mp v).resolve_left ht
    exact ⟨by linear_combination x0/3,by linear_combination y0/2,hz⟩
  have u := (mul_eq_zero.mp i).resolve_left hz
  rw [u] at j
  have v := (mul_eq_zero.mp (show z*(2*y)=0 from by linear_combination j)).resolve_left hz
  have y0 : y=0 := by linear_combination v/2
  rw [y0] at k
  have w := (mul_eq_zero.mp (show z*(3*z)=0 from by linear_combination k)).resolve_left hz
  exact ⟨u,y0,by linear_combination w/3⟩

/-- The scalar sums and the Hankel equations yield the shifted vector. -/
theorem five_low (a b c d e f x y z t : ℂ) (hm : minor a b c d e ≠ 0)
    (h : hit a b c d e f x (2*y) (3*z) (4*t))
    (p : b*x+c*y+d*z+e*t=0) (q : c*x+d*y+e*z+f*t=0)
    (r : 3*d*x+2*e*y+f*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have s : hit a b c d e f 0 (3*x) (2*y) z := by
    obtain ⟨_,v,w⟩ := h
    refine ⟨?_,?_,?_⟩
    · linear_combination 4*p-v
    · linear_combination 4*q-w
    · linear_combination r
  exact five_shift _ _ _ _ _ _ _ _ _ _ hm h s

end
end Q733.CutTests
