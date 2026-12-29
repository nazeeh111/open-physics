import Triangle

/-!
# Boundary certificates and ingredients of the strip search

This supplement proves the consecutive-row test for an exposed
edge, sign preservation by the perturbation and elementary slope
and growth bounds used during strip search. The six-row certificate
itself is independent of the search.
-/

noncomputable section
open Finset
namespace TrianglePrice

variable {q k : ℤ} {n h : ℕ} {D M : Domain} {a b c u v w z : Point}
variable {f g : Cost} {p : Price} {o : Oracle}

/-! ## Boundary lines and consecutive lattice rows

A proper face of the count polygon can force every row onto one
integer line. The following gives an exact optimality certificate
when the line is parametrized by two consecutive integer points.
-/

def OnLine (a b v : Point) := ∃ t, v = move a (b-a) t

theorem line_coords {t : ℤ} (h : v = move a (b-a) t) :
    Coordinates a b b v (1-t) t 0 := by
  rw [h]
  constructor
  · omega
  · simp only [move,scale,Prod.fst_sub,Prod.fst_add]
    ring
  · simp only [move,scale,Prod.snd_sub,Prod.snd_add]
    ring

theorem adjacent_lower (closed : Closed D) (conv : Jensen D f)
    (ha : D a) (hb : D b) (hv : D v)
    (price : Aff g) (ea : g a = f a) (eb : g b = f b)
    (onLine : OnLine a b v) : g v ≤ f v := by
  obtain ⟨t,h⟩ := onLine
  have coords := line_coords h
  by_cases left : t ≤ 0
  · exact one_positive closed conv price hb hb hv ea eb eb coords left le_rfl
  · exact one_positive closed conv price hb ha hv eb eb ea (coord_rotate coords)
      le_rfl (by omega)

def Exposed (D : Domain) (a b : Point) :=
  ∃ l : Cost, Aff l ∧ l a = 0 ∧ l b = 0 ∧ (∀ v, D v → 0 ≤ l v) ∧
    ∀ v, D v → l v = 0 → OnLine a b v

section Boundary

variable {m : Point} {S : Plan n} {T : Plan h}

theorem forced_line (ex : Exposed D a b) (hs : Feasible D k m S)
    (used : ∀ i, S.row i = a ∨ S.row i = b) (ht : Feasible D k m T) :
    ∀ i, OnLine a b (T.row i) := by
  obtain ⟨l,aff,atA,atB,valid,forces⟩ := ex
  have h0 : total S l = 0 := by
    apply sum_eq_zero
    intro i _
    rcases used i with e | e
    · rw [e,atA,mul_zero]
    · rw [e,atB,mul_zero]
  rw [affine_invariant aff hs ht] at h0
  intro i
  apply forces _ (ht.1 i).1
  have l0 : (T.times i:ℝ)*l (T.row i) ≤ total T l :=
    single_le_sum (f := fun j => (T.times j:ℝ)*l (T.row j))
      (fun j _ => mul_nonneg (Int.cast_nonneg.mpr (ht.1 j).2.le) (valid _ (ht.1 j).1))
      (mem_univ i)
  rw [h0] at l0
  apply le_antisymm _ (valid _ (ht.1 i).1)
  have hi : (0:ℝ) < T.times i := by exact_mod_cast (ht.1 i).2
  exact (mul_le_mul_left hi).mp (by simpa only [mul_zero] using l0)

theorem adjacent_optimal (closed : Closed D) (conv : Jensen D f) (ex : Exposed D a b)
    (ha : D a) (hb : D b) (distinct : a ≠ b) (hs : Feasible D k m S)
    (used : ∀ i, S.row i = a ∨ S.row i = b) : Optimal D k m f S := by
  obtain ⟨c,_,indep⟩ := third_anchor (q := 1) le_rfl distinct
  let l := interp a b c f
  have aff : Aff l := interp_aff _ _ _ _
  have ea : l a = f a := interp_touch indep _ (Or.inl rfl)
  have eb : l b = f b := interp_touch indep _ (Or.inr (Or.inl rfl))
  have eq : total S l = total S f := by
    apply total_eq
    intro i
    rcases used i with e | e
    · rw [e,ea]
    · rw [e,eb]
  refine ⟨hs,?_⟩
  intro r T ht
  rw [← eq,affine_invariant aff hs ht]
  exact total_mono ht fun i =>
    adjacent_lower closed conv ha hb (ht.1 i).1 aff ea eb (forced_line ex hs used ht i)

end Boundary

theorem horizontal_line (ab : b.1 = a.1 + 1) (h : b.2 = a.2) (same : v.2 = a.2) :
    OnLine a b v := by
  refine ⟨v.1-a.1,?_⟩
  apply Prod.ext <;> simp only [move,scale,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    ab,h,same] <;> ring

theorem vertical_line (ab : b.2 = a.2 + 1) (h : b.1 = a.1) (same : v.1 = a.1) :
    OnLine a b v := by
  refine ⟨v.2-a.2,?_⟩
  apply Prod.ext <;> simp only [move,scale,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    ab,h,same] <;> ring

theorem sloping_line (ab : b.1 = a.1 + 1) (h : b.2 = a.2 - 1)
    (same : v.1+v.2 = a.1+a.2) : OnLine a b v := by
  refine ⟨v.1-a.1,?_⟩
  apply Prod.ext <;> simp only [move,scale,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    ab,h] <;> linarith only [same]

theorem exposed_by_site (j : Fin 3) (ht : copies q b j = copies q a j)
    (equality : ∀ v, D v → copies q v j = copies q a j → OnLine a b v)
    (side : (∀ v, D v → copies q a j ≤ copies q v j) ∨
      (∀ v, D v → copies q v j ≤ copies q a j)) : Exposed D a b := by
  let f : Cost := fun v => (copies q v j : ℝ)
  have aff : Aff f := count_aff q j
  have eq : f b = f a := by simp [f,ht]
  have factor {v} (h : f v = f a) : copies q v j = copies q a j := Int.cast_injective h
  rcases side with low | high
  · refine ⟨fun v => f v + -f a,add_aff aff (const_aff _),by simp,by simp [eq],?_,?_⟩
    · intro v hv
      have le : f a ≤ f v := Int.cast_le.mpr (low v hv)
      dsimp only
      linarith only [le]
    · intro v hv h
      dsimp only at h
      exact equality _ hv (factor (by linarith only [h]))
  · refine ⟨fun v => f a + (-1) * f v,add_aff (const_aff _) (times_aff _ aff),
      by simp,by simp [eq],?_,?_⟩
    · intro v hv
      have le : f v ≤ f a := Int.cast_le.mpr (high v hv)
      dsimp only
      linarith only [le]
    · intro v hv h
      dsimp only at h
      exact equality _ hv (factor (by linarith only [h]))

/-! ## Integer geometry used during the search -/

theorem midpoint_jensen (closed : Closed D) (conv : Jensen D f)
    (ha : D a) (hb : D b) (mid : a+b = scale 2 c) : 2 * f c ≤ f a + f b := by
  have affine := const_aff 0
  have hx : 1*a.1 + 1*b.1 + 0*b.1 = 2*c.1 := by
    simpa [scale] using congrArg Prod.fst mid
  have hy : 1*a.2 + 1*b.2 + 0*b.2 = 2*c.2 := by
    simpa [scale] using congrArg Prod.snd mid
  have h := (tri_jensen closed conv affine ha hb hb
    (by decide : (0:ℤ) < 2) (by decide : (0:ℤ) ≤ 1)
    (by decide : (0:ℤ) ≤ 1) le_rfl (by decide) hx hy).2
  simpa using h

/-- Two different strict improvements from the same triangle
would contradict midpoint convexity at their common vertex. -/
theorem unique_improvement (closed : Closed D) (conv : Jensen D f)
    (d : D (flip a b c)) (e : D (flip b c a))
    (better : f c + f (flip a b c) < f a + f b) :
    f b + f c < f a + f (flip b c a) := by
  have eq : flip a b c + flip b c a = scale 2 b := by
    apply Prod.ext <;> simp only [flip,scale,Prod.fst_add,Prod.fst_sub,
      Prod.snd_add,Prod.snd_sub] <;> ring
  linarith only [midpoint_jensen closed conv d e eq,better]

theorem strip_slope (closed : Closed D) (conv : Jensen D f)
    {i : ℤ} (hi : D (move a b i)) (hj : D (move a b (i+2))) :
    f (move a b (i+1)) - f (move a b i) ≤
      f (move a b (i+2)) - f (move a b (i+1)) := by
  have eq : move a b i + move a b (i+2) = scale 2 (move a b (i+1)) := by
    apply Prod.ext <;> simp only [move,scale,Prod.fst_add,Prod.snd_add] <;> ring
  linarith only [midpoint_jensen closed conv hi hj eq]

/-- The two integer indices in consecutive pieces either advance
on the upper line or retreat on the lower one. Hence the difference
of the two marginal costs cannot decrease. -/
theorem slope_order {i j : ℤ} (closed : Closed D) (conv : Jensen D f)
    (high : D (move a c i)) (high2 : D (move a c (i+2)))
    (low : D (move b c (j-1))) (low2 : D (move b c (j+1))) :
    let margin := fun x y => f (move a c (x+1)) - f (move a c x) -
      (f (move b c (y+1)) - f (move b c y))
    margin i j ≤ margin (i+1) j ∧ margin i j ≤ margin i (j-1) := by
  have l := strip_slope closed conv high high2
  have h2 : D (move b c (j-1+2)) := by rw [show j-1+2=j+1 by ring]; exact low2
  have h := strip_slope closed conv low h2
  rw [sub_add_cancel,show j-1+2=j+1 by ring] at h
  dsimp only
  rw [sub_add_cancel,show i+1+1=i+2 by ring]
  exact ⟨sub_le_sub l le_rfl,sub_le_sub le_rfl h⟩

theorem cross_det (u v : Point) (h : ℤ) :
    det (move u v h) (move u v (h-1)) = -det u v := by
  simp only [det,move,scale,Prod.fst_add,Prod.snd_add]
  ring

theorem dot_on_ray (u v : Point) (a b : ℤ) :
    dot (move u v a) (move u v b) = sq u + (a+b)*dot u v + a*b*sq v := by
  simp only [dot,sq,move,scale,Prod.fst_add,Prod.snd_add]
  ring

theorem square_nonnegative (u : Point) : 0 ≤ sq u :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem cross_angle {u v : Point} {h : ℤ} (acute : 0 ≤ dot u v) (pos : 1 ≤ h) :
    sq u ≤ dot (move u v h) (move u v (h-1)) := by
  rw [dot_on_ray]
  have p := mul_nonneg (show 0 ≤ h + (h-1) by omega) acute
  have r := mul_nonneg (mul_nonneg (show 0 ≤ h by omega)
    (show 0 ≤ h-1 by omega)) (square_nonnegative v)
  linarith only [p,r]

theorem cross_lengths {u v : Point} {h : ℤ} (acute : 0 ≤ dot u v) (pos : 1 ≤ h) :
    sq u ≤ sq (move u v (h-1)) ∧ sq (move u v (h-1)) ≤ sq (move u v h) ∧
      h^2 * sq v ≤ sq (move u v h) := by
  have identity (t : ℤ) : sq (move u v t) = sq u + (t+t)*dot u v + t*t*sq v :=
    dot_on_ray u v t t
  rw [identity,identity]
  have h1 := mul_nonneg (show 0 ≤ (h-1)+(h-1) by omega) acute
  have h2 := mul_nonneg (mul_self_nonneg (h-1)) (square_nonnegative v)
  have h3 := mul_nonneg (show 0 ≤ 2*h-1 by omega) (square_nonnegative v)
  have h4 := mul_nonneg (show 0 ≤ h+h by omega) acute
  constructor
  · linarith only [h1,h2]
  constructor
  · linarith only [acute,h3]
  · linarith only [square_nonnegative u,h4]

/-- After two changes of direction the long edge has at least
doubled in length. We compare squared integer lengths. -/
theorem double_length {u v : Point} {h j : ℤ} (acute : 0 ≤ dot u v)
    (pos : 1 ≤ h) (pos' : 1 ≤ j) :
    4 * sq u ≤ sq (move (move u v h) (move u v (h-1)) j) := by
  let a := move u v h
  let b := move u v (h-1)
  have ha : sq u ≤ sq a :=
    (cross_lengths acute pos).1.trans (cross_lengths acute pos).2.1
  have hb : sq u ≤ sq b := (cross_lengths acute pos).1
  have hc : sq u ≤ dot a b := cross_angle acute pos
  have h1 : 2*sq u ≤ (j+j)*dot a b :=
    mul_le_mul (by omega) hc (square_nonnegative u) (by omega)
  have h2 : sq u ≤ j*j*sq b := hb.trans
    (le_mul_of_one_le_left (square_nonnegative _)
      (one_le_mul_of_one_le_of_one_le pos' pos'))
  have eq : sq (move a b j) = sq a + (j+j)*dot a b + j*j*sq b := dot_on_ray a b j j
  change 4 * sq u ≤ sq (move a b j)
  linarith only [eq,ha,hb,h1,h2]

/-! ## Perturbing the mean and advancing between consecutive pieces -/

def heightScale (k q : ℤ) := 10*k*(q+1)

def ratioScale (k q : ℤ) := heightScale k q * (10*(q+1))

def perturbed (k q : ℤ) (m : Point) :=
  scale (ratioScale k q) m + (heightScale k q,1)

def residual (a : Point) (b : ℤ) (m : Point) (k : ℤ) := dot a m - k*b

theorem scale_factor (k q : ℤ) :
    k * ratioScale k q = heightScale k q ^ 2 := by
  unfold ratioScale heightScale
  ring

theorem perturb_identity (m a : Point) (b k q : ℤ) :
    residual a b (perturbed k q m) (heightScale k q ^ 2) =
      ratioScale k q * residual a b m k + a.1 * heightScale k q + a.2 := by
  rw [residual,residual,perturbed,dot_add,dot_scale,← scale_factor]
  simp only [dot]
  ring

theorem height_positive (hk : 0 < k) (hq : 0 ≤ q) : q < heightScale k q := by
  have low : 1 ≤ k := by omega
  unfold heightScale
  linarith only [mul_le_mul_of_nonneg_right low hq,low,hq]

theorem perturb_error (hk : 0 < k) (hq : 0 ≤ q)
    (hx : |a.1| ≤ q) (hy : |a.2| ≤ q) :
    |a.1 * heightScale k q + a.2| < ratioScale k q := by
  have gt := height_positive hk hq
  have pos := hq.trans gt.le
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg pos,ratioScale]
  linarith only [hy,gt,hq,mul_nonneg hq pos,mul_le_mul_of_nonneg_right hx pos]

theorem perturb_positive {m : Point} {b : ℤ} (hk : 0 < k) (hq : 0 ≤ q)
    (hx : |a.1| ≤ q) (hy : |a.2| ≤ q) (sign : 0 < residual a b m k) :
    0 < residual a b (perturbed k q m) (heightScale k q ^ 2) := by
  rw [perturb_identity]
  have le := perturb_error hk hq hx hy
  have pos : 0 ≤ ratioScale k q := (abs_nonneg _).trans le.le
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ residual a b m k by omega) pos
  linarith only [(abs_lt.mp le).1,h]

theorem perturb_negative {m : Point} {b : ℤ} (hk : 0 < k) (hq : 0 ≤ q)
    (hx : |a.1| ≤ q) (hy : |a.2| ≤ q) (sign : residual a b m k < 0) :
    residual a b (perturbed k q m) (heightScale k q ^ 2) < 0 := by
  rw [perturb_identity]
  have le := perturb_error hk hq hx hy
  have pos : 0 ≤ ratioScale k q := (abs_nonneg _).trans le.le
  have h := mul_le_mul_of_nonneg_left (show residual a b m k ≤ -1 by omega) pos
  linarith only [(abs_lt.mp le).2,h]

theorem perturb_nonzero (m : Point) (b : ℤ) (hk : 0 < k) (hq : 0 ≤ q)
    (hx : |a.1| ≤ q) (hy : |a.2| ≤ q) (ne : a ≠ 0) :
    residual a b (perturbed k q m) (heightScale k q ^ 2) ≠ 0 := by
  rcases lt_trichotomy (residual a b m k) 0 with neg | zero | pos
  · exact (perturb_negative hk hq hx hy neg).ne
  · rw [perturb_identity,zero,mul_zero,zero_add]
    by_cases h1 : a.1 = 0
    · have h2 : a.2 ≠ 0 := fun e => ne (Prod.ext h1 e)
      rwa [h1,zero_mul,zero_add]
    have gt := height_positive hk hq
    have hn : 1 ≤ |a.1| := by have := abs_pos.mpr h1; omega
    have hs : q < |a.1 * heightScale k q| := by
      rw [abs_mul,abs_of_nonneg (hq.trans gt.le)]
      exact gt.trans_le (le_mul_of_one_le_left (hq.trans gt.le) hn)
    intro eq
    have same : a.1 * heightScale k q = -a.2 := eq_neg_of_add_eq_zero_left eq
    rw [same,abs_neg] at hs
    exact (not_lt_of_ge hy) hs
  · exact (perturb_positive hk hq hx hy pos).ne'

/-- Incrementing the piece index either advances the upper index
or decrements the lower one, with no other possibilities. -/
theorem piece_step {B H T : ℤ} (t : ℤ) (hp : 0 < H) (ht : H < T) :
    let i := (B+H*t)/T
    let j := (B+H*(t+1))/T
    (j = i+1 ∧ j-(t+1) = i-t) ∨ (j = i ∧ j-(t+1) = i-t-1) := by
  have pt : 0 < T := hp.trans ht
  have l := Int.ediv_le_ediv pt (show B+H*t ≤ B+H*(t+1) by linarith only [hp])
  have u := Int.ediv_le_ediv pt
    (show B+H*(t+1) ≤ B+H*t+1*T by linarith only [ht])
  rw [Int.add_mul_ediv_right _ _ pt.ne'] at u
  dsimp only
  omega

/-! ## End-to-end comparison for a triangle with rounded heights -/

section Rounded

variable {S : Plan n} {T : Plan h} {m : Point} {Z : Sites} {L : ℝ}

theorem raised_gap (h : Enclosed D q (logCost Z L q) o)
    (opt : Optimal D k m (fun v => raised o v) S) (ht : Feasible D k m T) :
    L * (Real.log (ratio Z q k m S) - Real.log (ratio Z q k m T)) ≤
      ((k*allowance q : ℤ) : ℝ) := by
  have lower := raised_floor h opt ht
  have upper : total S (logCost Z L q) ≤ (sumInt S (raised o) : ℝ) := by
    have hi := (raised_totals h opt.1).1
    refine le_trans ?_ (Int.cast_le.mpr hi)
    rw [cast_total]
    exact total_mono opt.1 (fun i => h.high _ (opt.1.1 i).1)
  rw [Int.cast_sub] at lower
  rw [mul_sub,← full_log opt.1,← full_log ht]
  linarith only [lower,upper]

/-- The current verifier can accept either the true edge signs
or the raised edge signs. In both cases the physical product
of row norms is within the promised logarithmic error. -/
theorem triangle_accuracy {K Q β γ r : ℕ}
    (hk : K < 2^β) (hq : Q < 2^γ)
    (scale : L = 2^(r + β + 2*γ + 4))
    (h : Enclosed D Q (logCost Z L Q) o)
    (closed : Closed D) (ha : D a) (hb : D b) (hc : D c) (unimod : |area a b c| = 1)
    (hs : Feasible D K m S) (used : Used S (InTriple a b c))
    (accepted : Checks D (logCost Z L Q) a b c 0 ∨ Checks D (fun v => raised o v) a b c 0)
    (ht : Feasible D K m T) :
    Real.log (ratio Z Q K m S) - Real.log (ratio Z Q K m T) ≤ ((2:ℝ)^r)⁻¹ := by
  have pos : 0 < L := by rw [scale]; positivity
  rcases accepted with exactSigns | lifted
  · have exactLe := six_exact_ratio h.counts pos closed ha hb hc unimod hs used exactSigns ht
    have logs := Real.log_le_log (zero_lt_one.trans_le (one_le hs h.counts Z)) exactLe
    exact (sub_nonpos.mpr logs).trans (by positivity)
  · have opt := raised_optimal h (true_convex Z pos.le h.counts)
      closed ha hb hc unimod hs used lifted
    have gap := raised_gap h opt ht
    have guard : ((K:ℤ) * allowance Q : ℤ) ≤ 2^(β+2*γ+4) := by
      have := raised_bits hk hq
      omega
    have guard' : (((K:ℤ) * allowance Q : ℤ) : ℝ) ≤ 2^(β+2*γ+4) := by exact_mod_cast guard
    apply (mul_le_mul_left pos).mp
    refine (gap.trans guard').trans_eq ?_
    rw [scale,show r+β+2*γ+4 = (β+2*γ+4)+r by omega,
      pow_add (2:ℝ) (β+2*γ+4) r,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

end Rounded

#print axioms line_coords
#print axioms adjacent_lower
#print axioms forced_line
#print axioms adjacent_optimal
#print axioms horizontal_line
#print axioms vertical_line
#print axioms sloping_line
#print axioms exposed_by_site
#print axioms midpoint_jensen
#print axioms unique_improvement
#print axioms strip_slope
#print axioms slope_order
#print axioms cross_det
#print axioms dot_on_ray
#print axioms square_nonnegative
#print axioms cross_angle
#print axioms cross_lengths
#print axioms double_length
#print axioms scale_factor
#print axioms perturb_identity
#print axioms height_positive
#print axioms perturb_error
#print axioms perturb_positive
#print axioms perturb_negative
#print axioms perturb_nonzero
#print axioms piece_step
#print axioms raised_gap
#print axioms triangle_accuracy

end TrianglePrice
