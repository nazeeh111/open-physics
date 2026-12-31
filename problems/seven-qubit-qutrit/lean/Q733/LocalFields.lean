import Q733.BorderRank

/-!
Algebra in the field estimate and the proof for a product slice.
The operator reduction, the earlier bounds on a code, the rank of the
contraction matrix and the binary-form arguments are separate inputs.
-/
namespace Q733.LocalFields

noncomputable section
set_option maxHeartbeats 2200000

/-- The rescaled cost polynomial. -/
def cost (r : ℝ) : ℝ :=
  39256*r^3-15311*r^2-7430*r+2925

/-- Expand about an interior rational point. -/
theorem cost_identity (r : ℝ) :
    cost r = 319276351/31250000 + 1335499/125000*(r-413/1000) +
      (39256*r+2139307/125)*(r-413/1000)^2 := by
  unfold cost
  ring

/-- The tangent and the remaining quadratic term are enough on the whole ray. -/
theorem cost_positive (r : ℝ) (h : 0 ≤ r) : 0 < cost r := by
  rw [cost_identity]
  have a : 0 ≤ 39256*r+2139307/125 := by linarith
  linarith only [h, mul_nonneg a (sq_nonneg (r-413/1000))]

/-- The actual rational objective at the lower endpoint of the first moment. -/
theorem curve_floor (r : ℝ) (a : 0 < r) (b : r < 1) :
    701/1000 < 243/(100*(1-r)*(5+7*r)) + 117/(1600*r) := by
  have d : 0 < 100*(1-r)*(5+7*r) := by
    have h : 0 < 1-r := by linarith
    positivity
  have e : 0 < 1600*r := by positivity
  rw [div_add_div _ _ d.ne' e.ne', lt_div_iff₀ (mul_pos d e)]
  have h := cost_positive r a.le
  unfold cost at h
  linarith only [h]

/-- After completing the square, the range above three fifths. -/
theorem upper_endpoint (r : ℝ) (a : 3/5 ≤ r) (b : r ≤ 1) :
    701/1000*(12*r^2) < (39/40)^2*(7*r^2+10*r-5) := by
  nlinarith only [a, mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

/-- The small fourth-moment case. -/
theorem small_endpoint (s : ℝ) (a : 1/10 ≤ s) :
    701/1000 < 7*(1-s)^2/12+7*(s-1/40)*(1-1/40)/2 := by
  nlinarith only [a, sq_nonneg (s-1/10)]

/-- Equal moments, with the change to z costing at most 1/84. -/
theorem equal_moments (u v : ℝ) (a : 0 < u) (b : 0 < v)
    (bound : u+v ≤ 1+1/84) (s : ℝ) :
    701/1000 < (1-s)^2/u + (s-1/40)^2/v := by
  have h : (39/40)^2*(u*v) ≤
      ((1-s)^2*v+(s-1/40)^2*u)*(u+v) := by
    nlinarith only [sq_nonneg ((1-s)*v-(s-1/40)*u)]
  rw [div_add_div _ _ a.ne' b.ne', lt_div_iff₀ (mul_pos a b)]
  have p : 0 < u+v := by linarith
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [h, mul_le_mul_of_nonneg_left bound (mul_pos a b).le, mul_pos a b]

/-- Sign of the quadratic term in the concavity argument, without division. -/
theorem concave_coefficient (z : ℝ) (a : 1/6 ≤ z) :
    0 < 7*z-1 ∧ 1 ≤ 6*(7*z-1) := by
  constructor <;> linarith

/-- The determinant of the first three columns of the contraction matrix. -/
def minor (a b c d e : ℂ) : ℂ :=
  a*(c*e-d*d)-b*(b*e-c*d)+c*(b*d-c*c)

/-- Four entries in the kernel of the two-site contraction matrix. -/
def hit (a b c d e f u v w z : ℂ) : Prop :=
  a*u+b*v+c*w+d*z=0 ∧ b*u+c*v+d*w+e*z=0 ∧ c*u+d*v+e*w+f*z=0

/-- A vector in this kernel is determined by its last coordinate. -/
theorem zero_last (a b c d e f u v w : ℂ) (hm : minor a b c d e ≠ 0)
    (h : hit a b c d e f u v w 0) : u=0 ∧ v=0 ∧ w=0 := by
  obtain ⟨p,q,r⟩ := h
  have x : minor a b c d e*u=0 := by
    unfold minor
    linear_combination (c*e-d*d)*p + (c*d-b*e)*q + (b*d-c*c)*r
  have y : minor a b c d e*v=0 := by
    unfold minor
    linear_combination (c*d-b*e)*p + (a*e-c*c)*q + (b*c-a*d)*r
  have z : minor a b c d e*w=0 := by
    unfold minor
    linear_combination (b*d-c*c)*p + (b*c-a*d)*q + (a*c-b*b)*r
  exact ⟨(mul_eq_zero.mp x).resolve_left hm, (mul_eq_zero.mp y).resolve_left hm,
    (mul_eq_zero.mp z).resolve_left hm⟩

/-- The unweighted row sums provide the shifted vector. -/
theorem shifted (a b c d e f x y z t : ℂ)
    (h : hit a b c d e f (2*x) (3*y) (4*z) (5*t))
    (p : b*x+c*y+d*z+e*t=0) (q : c*x+d*y+e*z+f*t=0)
    (r : 3*d*x+2*e*y+f*z=0) :
    hit a b c d e f 0 (3*x) (2*y) z := by
  obtain ⟨_,h₂,h₃⟩ := h
  refine ⟨?_,?_,?_⟩
  · linear_combination 5*p - h₂
  · linear_combination 5*q - h₃
  · linear_combination r

/-- The two shifted kernel vectors cannot both survive with a nonzero early entry. -/
theorem kernel_shift (a b c d e f x y z t : ℂ) (hm : minor a b c d e ≠ 0)
    (h : hit a b c d e f (2*x) (3*y) (4*z) (5*t))
    (g : hit a b c d e f 0 (3*x) (2*y) z) :
    x=0 ∧ y=0 ∧ z=0 := by
  by_cases ht : 5*t=0
  · rw [ht] at h
    obtain ⟨p,q,r⟩ := zero_last a b c d e f _ _ _ hm h
    refine ⟨?_,?_,?_⟩
    · linear_combination p/2
    · linear_combination q/3
    · linear_combination r/4
  have he : z=0 := by
    by_contra hz
    obtain ⟨p,q,r⟩ := h
    obtain ⟨l,m,n⟩ := g
    have h' : hit a b c d e f (z*(2*x)) (z*(3*y)-5*t*(3*x))
        (z*(4*z)-5*t*(2*y)) 0 := by
      refine ⟨?_,?_,?_⟩
      · linear_combination z*p - (5*t)*l
      · linear_combination z*q - (5*t)*m
      · linear_combination z*r - (5*t)*n
    obtain ⟨i,j,k⟩ := zero_last a b c d e f _ _ _ hm h'
    have hx : x=0 := by
      have s := (mul_eq_zero.mp i).resolve_left hz
      linear_combination s/2
    rw [hx] at j
    have hy : y=0 := by
      have s : z*(3*y)=0 := by linear_combination j
      have w := (mul_eq_zero.mp s).resolve_left hz
      linear_combination w/3
    rw [hy] at k
    exact hz ((mul_eq_zero.mp (show (4:ℂ)*z=0 from by
      have s : z*(4*z)=0 := by linear_combination k
      exact (mul_eq_zero.mp s).resolve_left hz)).resolve_left (by norm_num))
  rw [he] at g
  obtain ⟨_,p,q⟩ := zero_last a b c d e f _ _ _ hm g
  exact ⟨by linear_combination p/3, by linear_combination q/2, he⟩

/-- From the contracted equations to the low layers, without a rank assumption on the code. -/
theorem low_layers (a b c d e f x y z t : ℂ) (hm : minor a b c d e ≠ 0)
    (h : hit a b c d e f (2*x) (3*y) (4*z) (5*t))
    (p : b*x+c*y+d*z+e*t=0) (q : c*x+d*y+e*z+f*t=0)
    (r : 3*d*x+2*e*y+f*z=0) :
    x=0 ∧ y=0 ∧ z=0 ∧ (t=0 ∨ (d=0 ∧ e=0 ∧ f=0)) := by
  obtain ⟨i,j,k⟩ := kernel_shift a b c d e f x y z t hm h (shifted a b c d e f x y z t h p q r)
  refine ⟨i,j,k,?_⟩
  rw [i,j,k] at h
  obtain ⟨u,v,w⟩ := h
  by_cases ht : t=0
  · exact Or.inl ht
  have m : 5*t ≠ 0 := mul_ne_zero (by norm_num) ht
  right
  exact ⟨(mul_eq_zero.mp (show d*(5*t)=0 from by linear_combination u)).resolve_right m,
    (mul_eq_zero.mp (show e*(5*t)=0 from by linear_combination v)).resolve_right m,
    (mul_eq_zero.mp (show f*(5*t)=0 from by linear_combination w)).resolve_right m⟩

end
end Q733.LocalFields
