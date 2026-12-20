import CQC.SeparatedDeterminant

/-! The three by three comparison, as an inequality of quadratic
forms on real triples. Coordinates are in the spectral frame. -/
noncomputable section
namespace CQC.Separated

structure Axis where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (p q : Axis) := p.x*q.x + p.y*q.y + p.z*q.z

def weight (e : ℝ) (p r : Axis) :=
  e/credit * dot r r + main e*(dot p r)^2

def dominates (w e f : ℝ) (p q : Axis) :=
  ∀ r : Axis, weight e p r + k*weight f q r ≤
    floorVal*dot r r + shift w*(r.x^2+r.y^2)

theorem axis_bounds {p q : Axis} (hp : dot p p = 1) (hq : dot q q = 1) :
    dot p q ≤ 1 ∧ p.z^2 ≤ 1 ∧ q.z^2 ≤ 1 ∧
    p.z^2+q.z^2-2*dot p q*p.z*q.z ≤ 1-(dot p q)^2 := by
  unfold dot at hp hq ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hp,hq,sq_nonneg (p.x-q.x),sq_nonneg (p.y-q.y),sq_nonneg (p.z-q.z)]
  · linarith only [hp,sq_nonneg p.x,sq_nonneg p.y]
  · linarith only [hq,sq_nonneg q.x,sq_nonneg q.y]
  · have hp' : 1-p.z^2 = p.x^2+p.y^2 := by linarith only [hp]
    have hq' : 1-q.z^2 = q.x^2+q.y^2 := by linarith only [hq]
    have hi : 0 ≤ (1-p.z^2)*(1-q.z^2)-(p.x*q.x+p.y*q.y)^2 := by
      rw [hp',hq',show (p.x^2+p.y^2)*(q.x^2+q.y^2)-(p.x*q.x+p.y*q.y)^2 =
        (p.x*q.y-p.y*q.x)^2 by ring]
      exact sq_nonneg _
    linarith only [hi]

theorem square_two {X Y Z : ℝ} (hy : 0 < Y) (hd : Z^2 ≤ X*Y) (x y : ℝ) :
    0 ≤ X*x^2 + Y*y^2 - 2*Z*x*y := by
  apply nonneg_of_mul_nonneg_right _ hy
  linarith only [sq_nonneg (Y*y-Z*x),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]

private theorem gram_det {A B m d c a b L J : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hm : 0 < m)
    (hj : 615/1000 * B ≤ J) (hm' : 724/1000 < m)
    (dl : 0 < d) (dh : d < 677/1000) (hbb : b^2 ≤ 1)
    (hs : 0 ≤ m*(L*J-c*(k*c*A*B))-d*(J*A*a^2+k*L*B*b^2+2*(k*c*A*B)*a*b))
    (x y : ℝ) :
    0 ≤ A*(m*L-d*a^2*A)*x^2 + k*B*(m*J-k*d*b^2*B)*y^2 -
        2*(k*A*B*(m*c+d*a*b))*x*y := by
  have hk : 0 < k := by norm_num [k]
  have hw : k*d*b^2 < m*(615/1000) := by
    have hh := mul_le_mul_of_nonneg_left hbb (mul_pos hk dl).le
    unfold k at hh ⊢
    linarith only [hh,dh,hm']
  have hr : 0 < m*J-k*d*b^2*B := by
    linarith only [mul_lt_mul_of_pos_right hw hb,mul_le_mul_of_nonneg_left hj hm.le]
  apply square_two (mul_pos (mul_pos hk hb) hr)
  linarith only [mul_nonneg (mul_pos (mul_pos (mul_pos hk ha) hb) hm).le hs]

private theorem along {A B m d c a b : ℝ}
    (x y : ℝ) (h : 0 ≤ A*(m*(m+d-A)-d*a^2*A)*x^2 +
      k*B*(m*(m+d-k*B)-k*d*b^2*B)*y^2 - 2*(k*A*B*(m*c+d*a*b))*x*y) :
    m*((A*x)^2+(k*B*y)^2+2*(A*x)*(k*B*y)*c)+d*(A*x*a+k*B*y*b)^2
       ≤ m*(m+d)*(A*x^2+k*B*y^2) := by
  linarith only [h]

def sumAxis (p q : Axis) (s t : ℝ) : Axis :=
  ⟨s*p.x+t*q.x,s*p.y+t*q.y,s*p.z+t*q.z⟩

theorem norm_sum {p q : Axis} (hp : dot p p = 1) (hq : dot q q = 1) (s t : ℝ) :
    dot (sumAxis p q s t) (sumAxis p q s t) = s^2+t^2+2*s*t*dot p q := by
  simp only [sumAxis,dot] at *
  linarith only [congrArg (fun u => s^2*u) hp,congrArg (fun u => t^2*u) hq]

private theorem inverse {r u : Axis} {m d : ℝ}
    (hm : 0 < m) (hd : 0 < d)
    (h : m*dot u u + d*u.z^2 ≤ m*(m+d)*dot u r) :
    dot u r ≤ m*dot r r + d*(r.x^2+r.y^2) := by
  have hmd : 0 < m+d := by linarith
  apply le_of_mul_le_mul_left _ (mul_pos hm hmd)
  unfold dot at *
  linarith only [h,mul_nonneg hm.le (sq_nonneg ((m+d)*r.x-u.x)),
    mul_nonneg hm.le (sq_nonneg ((m+d)*r.y-u.y)),mul_nonneg hmd.le (sq_nonneg (m*r.z-u.z))]

theorem dominant {w e f : ℝ} {p q : Axis}
    (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (hp : dot p p = 1) (hq : dot q q = 1)
    (hs : 0 ≤ Ptest w e f (dot p q) p.z q.z) : dominates w e f p q := by
  obtain ⟨ha,hb,hm,_,_,hj⟩ := bounds_num wl wh el eh fl fh
  obtain ⟨dl,dh⟩ := bounds_shift wl wh
  have m : 0 < rem e f := by linarith
  have d : 0 < shift w := by linarith
  intro r
  have test := gram_det (L:=lnum w e f) (c:=dot p q) (a:=p.z) (by linarith : 0 < main e) (by linarith : 0 < main f)
    m hj hm d dh (axis_bounds hp hq).2.2.1 hs (dot p r) (dot q r)
  unfold lnum jnum at test
  have h := along _ _ test
  let u := sumAxis p q (main e*dot p r) (k*main f*dot q r)
  have hu : dot u r = main e*(dot p r)^2+k*main f*(dot q r)^2 := by
    simp only [u,sumAxis,dot]
    ring
  have z : rem e f*dot u u + shift w*u.z^2 ≤ rem e f*(rem e f+shift w)*dot u r := by
    rw [hu,show dot u u = _ from norm_sum hp hq (main e*dot p r) (k*main f*dot q r)]
    exact h
  have g := inverse m d z
  rw [hu] at g
  unfold weight
  unfold rem at g
  rw [add_div, mul_div_assoc] at g
  linarith only [g]

/-- The choice of order is independent of the vector on which the
matrices are evaluated. The angle condition is symmetric in p and q. -/
theorem comparison {w e f : ℝ} {p q : Axis}
    (wl : 2/5 ≤ w) (wh : w ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ cap) (fl : 0 ≤ f) (fh : f ≤ cap)
    (hp : dot p p = 1) (hq : dot q q = 1) (tl : 0 ≤ dot p q)
    (hc : w^2*((p.z+q.z)^2/2-2*((p.z-q.z)^2/2)) ≤
      (1-3*dot p q)*(1-w^2)+2*(1+w)*(e+f)/(1-cap)) :
    dominates w e f p q ∨ dominates w f e q p := by
  have ht : dot q p = dot p q := by unfold dot; ring
  rcases le_total (q.z^2) (p.z^2) with h|h
  · obtain ⟨th,_,_,h'⟩ := axis_bounds hp hq
    rcases two_orders wl wh el eh fl fh tl th h h' hc with g|g
    · exact Or.inl (dominant wl wh el eh fl fh hp hq g)
    · rw [← ht] at g
      exact Or.inr (dominant wl wh fl fh el eh hq hp g)
  · obtain ⟨th,_,_,h'⟩ := axis_bounds hq hp
    rw [add_comm p.z q.z, ← sub_sq_comm q.z p.z,← ht,add_comm e f] at hc
    rcases two_orders wl wh fl fh el eh (ht.symm ▸ tl) th h h' hc with g|g
    · exact Or.inr (dominant wl wh fl fh el eh hq hp g)
    · rw [ht] at g
      exact Or.inl (dominant wl wh el eh fl fh hp hq g)

end CQC.Separated
