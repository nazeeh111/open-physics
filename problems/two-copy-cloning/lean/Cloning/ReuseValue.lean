import Cloning.WeightedCycle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reusing one decoded digit in weighted two-copy cloning

The four questions have arbitrary positive weights. We work on underlying
real inner product spaces. The two local bounds and the interchange of
tensor factors are explicit overlap hypotheses. The upper bound uses a
two-dimensional generalized eigenvalue, with no square root of an operator.
At equality the mixed overlap is maximal and the two endpoint lengths
are nonzero with a prescribed ratio. The reverse test builds an attaining
overlap array in three real dimensions.

The interpretation of the array by Bell insertions, the three-qudit
implementation, full state classification and extension to zero
probabilities are in the paper.
-/

namespace Cloning.ReuseValue

noncomputable section
open scoped RealInnerProductSpace

/-! ## The two prices after eliminating the mixed questions -/

/-- Determinant of the mixed block with off-diagonal entry `-c`. -/
def gap (s t c : ℝ) : ℝ := s*t - c^2

/-- The form of the two logical embeddings, whose inner product is 1/d. -/
def plane (d x y : ℝ) : ℝ := x^2 + y^2 + 2*(1/d)*x*y

def discr (d s t : ℝ) : ℝ :=
  (s+t+2)^2 - 4 * gap s t d * (1-(1/d)^2)

/-- Largest generalized eigenvalue of the embedding Gram matrix against
the mixed block at maximal overlap. -/
def peak (d s t : ℝ) : ℝ :=
  (s+t+2+Real.sqrt (discr d s t))/(2 * gap s t d)

def tracePrice (d s t : ℝ) : ℝ := d^2*(s+t+2)/gap s t d

def crossPrice (d s t : ℝ) : ℝ := 1 + d^2*peak d s t

/-- The two mixed prices s and t must lie beyond their joint threshold. -/
structure Mixed (d s t : ℝ) : Prop where
  dim : 1 < d
  first : 0 < s
  second : 0 < t
  det : 0 < gap s t d

variable {d s t c m a b e f : ℝ}

theorem Mixed.dim_pos (h : Mixed d s t) : 0 < d := lt_trans zero_lt_one h.dim

theorem Mixed.discr_pos (h : Mixed d s t) : 0 < discr d s t := by
  have eq : discr d s t =
      (s-t)^2 + 4*(s+t+1+d^2) + 4 * gap s t d * (1/d)^2 := by
    unfold discr gap
    ring
  rw [eq]
  have hs := h.first
  have ht := h.second
  have hk := h.det
  positivity

theorem Mixed.peak_pos (h : Mixed d s t) : 0 < peak d s t := by
  have hs := h.first
  have ht := h.second
  have hk := h.det
  unfold peak
  positivity

theorem Mixed.trace_eq (h : Mixed d s t) :
    gap s t d * tracePrice d s t = d^2*(s+t+2) := by
  rw [tracePrice, mul_div_cancel₀ _ h.det.ne']

theorem Mixed.peak_eq (h : Mixed d s t) :
    2 * gap s t d * peak d s t = s+t+2+Real.sqrt (discr d s t) := by
  rw [peak, mul_div_cancel₀ _ (mul_pos (by norm_num) h.det).ne']

theorem Mixed.peak_det (h : Mixed d s t) :
    (peak d s t * s - 1) * (peak d s t * t - 1) = (peak d s t * d + 1/d)^2 := by
  have r : (2 * gap s t d * peak d s t - (s+t+2))^2 = discr d s t := by
    rw [h.peak_eq, add_sub_cancel_left, Real.sq_sqrt h.discr_pos.le]
  have q : gap s t d * (peak d s t)^2 - (s+t+2)*peak d s t + 1-(1/d)^2 = 0 := by
    apply (mul_eq_zero.mp (show 4 * gap s t d *
      (gap s t d * (peak d s t)^2 - (s+t+2)*peak d s t + 1-(1/d)^2) = 0 by
      unfold discr at r
      linarith only [r])).resolve_left (mul_pos (by norm_num) h.det).ne'
  unfold gap at q
  have z := congrArg (fun u : ℝ => peak d s t * u) (mul_one_div_cancel h.dim_pos.ne')
  dsimp only at z
  linarith only [q,z]

theorem Mixed.first_minor (h : Mixed d s t) : 0 < peak d s t * s - 1 := by
  have hd := h.dim_pos
  have hp := h.peak_pos
  have hs := h.first
  have ht := h.second
  have sum : 2 < peak d s t * (s+t) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) h.det).le
    have z := congrArg (fun v : ℝ => v * (s+t)) h.peak_eq
    dsimp only at z
    have w : 4 * gap s t d < (s+t+2)*(s+t) := by
      unfold gap
      linarith only [sq_nonneg (s-t), sq_nonneg d, hs,ht]
    linarith only [z,w,mul_nonneg (Real.sqrt_nonneg (discr d s t)) (add_pos hs ht).le]
  by_contra! bad
  have prod : 0 < (peak d s t*s-1)*(peak d s t*t-1) := by
    rw [h.peak_det]
    positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg bad
    (show 0 ≤ peak d s t*t-1 by linarith only [bad,sum]))) prod

/-- Sharp scalar inequality, obtained by a single completed square. -/
theorem Mixed.envelope (h : Mixed d s t) (x y : ℝ) :
    plane d x y ≤ peak d s t * (s*x^2 + t*y^2 - 2*d*x*y) := by
  apply le_of_mul_le_mul_left _ h.first_minor
  have id := congrArg (fun z : ℝ => z*y^2) h.peak_det
  dsimp only at id
  unfold plane
  linarith only [id,sq_nonneg ((peak d s t*s-1)*x-(peak d s t*d+1/d)*y)]

/-- Endpoint determinant equation with its two required strict inequalities. -/
structure Balanced (d s t e f : ℝ) : Prop extends Mixed d s t where
  left : tracePrice d s t < e
  right : tracePrice d s t < f
  root : (e-tracePrice d s t)*(f-tracePrice d s t) = (crossPrice d s t)^2

theorem Mixed.cross_pos (h : Mixed d s t) : 0 < crossPrice d s t :=
  add_pos zero_lt_one (mul_pos (sq_pos_of_pos h.dim_pos) h.peak_pos)

theorem Balanced.ratio (h : Balanced d s t e f) :
    ∃ r : ℝ, 0 < r ∧ e-tracePrice d s t = crossPrice d s t*r ∧
      r*(f-tracePrice d s t) = crossPrice d s t := by
  have hb := h.toMixed.cross_pos
  refine ⟨(e-tracePrice d s t)/crossPrice d s t,
    div_pos (sub_pos.mpr h.left) hb, (mul_div_cancel₀ _ hb.ne').symm, ?_⟩
  rw [div_mul_eq_mul_div, h.root, sq, mul_div_cancel_right₀ _ hb.ne']

/-! ## Two-block elimination over a real Hilbert space -/

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J]

/-- Bilinear form of the adjugate of the mixed block. -/
def pair (s t c : ℝ) (x y u v : E) : ℝ :=
  t*⟪x,u⟫ + s*⟪y,v⟫ + c*(⟪x,v⟫+⟪y,u⟫)

def num (s t c : ℝ) (x y : E) : ℝ :=
  t*‖x‖^2 + s*‖y‖^2 + 2*c*⟪x,y⟫

def block (s t c : ℝ) (x y : E) : ℝ :=
  s*‖x‖^2 + t*‖y‖^2 - 2*c*⟪x,y⟫

theorem gap_le (hc : 0 ≤ c) (hd : c ≤ d) :
    gap s t d ≤ gap s t c := by
  unfold gap
  exact sub_le_sub_left (pow_le_pow_left₀ hc hd 2) _

theorem num_split (s t c : ℝ) (x y : E) :
    t * num s t c x y = ‖t • x + c • y‖^2 + gap s t c * ‖y‖^2 := by
  simp only [num, gap, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  ring

theorem num_nonneg (ht : 0 < t) (hk : 0 < gap s t c) (x y : E) :
    0 ≤ num s t c x y := by
  apply nonneg_of_mul_nonneg_right _ ht
  rw [num_split]
  positivity

theorem num_add (s t c : ℝ) (x y u v : E) :
    num s t c (x+u) (y+v) =
      num s t c x y + num s t c u v + 2*pair s t c x y u v := by
  simp only [num, pair, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_comm]
  ring

theorem num_polar (ht : 0 < t) (hk : 0 < gap s t c) (x y u v : E) (r : ℝ) :
    2*r*pair s t c x y u v ≤ num s t c x y + r^2*num s t c u v := by
  have z := num_nonneg ht hk (x-r • u) (y-r • v)
  simp only [num, pair, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm] at z ⊢
  linarith only [z]

theorem adj_pair (s t c : ℝ) (x y : E) :
    ⟪x,t • x + c • y⟫ + ⟪y,c • x + s • y⟫ = num s t c x y := by
  simp only [num, ← real_inner_self_eq_norm_sq, inner_add_right,
    real_inner_smul_right, real_inner_comm]
  ring

theorem adj_block (s t c : ℝ) (x y : E) :
    block s t c (t • x + c • y) (c • x + s • y) =
      gap s t c * num s t c x y := by
  simp only [num, block, gap, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  ring

/-- Mixed cost including the linear terms from both endpoints. -/
def shifted (d s t c : ℝ) (x y u v : E) : ℝ :=
  block s t c u v - 2*d*(⟪x,u⟫+⟪y,v⟫)

set_option maxHeartbeats 800000 in
theorem schur_identity (d s t c : ℝ) (x y u v : E) :
    gap s t c * shifted d s t c x y u v + d^2*num s t c x y =
      num s t c (s • u - c • v - d • x) (t • v - c • u - d • y) := by
  simp only [shifted, num, block, gap, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm]
  ring

theorem schur_lower (ht : 0 < t) (hk : 0 < gap s t c) (d : ℝ) (x y u v : E) :
    0 ≤ gap s t c * shifted d s t c x y u v + d^2*num s t c x y := by
  rw [schur_identity]
  exact num_nonneg ht hk _ _

/-- The actual minimizing mixed vectors, including the factor from the
two Bell overlaps at each mixed question. -/
theorem schur_equal (hk : 0 < gap s t c) (d : ℝ) (x y : E) :
    let u := (d/gap s t c) • (t • x + c • y)
    let v := (d/gap s t c) • (c • x + s • y)
    gap s t c * shifted d s t c x y u v + d^2*num s t c x y = 0 := by
  intro u v
  have unit : (d/gap s t c) * (s*t-c^2) = d := div_mul_cancel₀ _ hk.ne'
  have h₀ : s • u - c • v - d • x = 0 := by
    change s • ((d/gap s t c) • (t • x + c • y)) -
        c • ((d/gap s t c) • (c • x + s • y)) - d • x = 0
    calc
      _ = ((d/gap s t c) * (s*t-c^2)) • x - d • x := by module
      _ = 0 := by rw [unit, sub_self]
  have h₁ : t • v - c • u - d • y = 0 := by
    change t • ((d/gap s t c) • (c • x + s • y)) -
        c • ((d/gap s t c) • (t • x + c • y)) - d • y = 0
    calc
      _ = ((d/gap s t c) * (s*t-c^2)) • y - d • y := by module
      _ = 0 := by rw [unit, sub_self]
  rw [schur_identity, h₀, h₁]
  simp [num]

/-! ## Local estimates with and without interchange of tensor factors -/

/-- Before interchange, the two contractions use the same endpoint vector
of squared length x. Only nonnegative linear combinations are needed. -/
def Direct (d x : ℝ) (u v : E) : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → ‖p • u + q • v‖^2 ≤ x * plane d p q

/-- After interchange the two tested vectors need not be collinear.
The local Bell bound controls the norm of their combined insertion. -/
def Swapped (d y : ℝ) (z w : J) : Prop :=
  ∀ r l : J, (⟪z,r⟫+⟪w,l⟫)^2 ≤ y * plane d ‖r‖ ‖l‖

/-- The direct estimate follows by projecting two equal-length vectors
whose mutual overlap is bounded by a single Bell contraction. -/
theorem direct_of_contraction {x : ℝ} (u v : E) (i j : J)
    (hi : ‖i‖^2 = x) (hj : ‖j‖^2 = x) (hij : ⟪i,j⟫ ≤ x*(1/d))
    (proj : ∀ p q : ℝ, ‖p • u + q • v‖ ≤ ‖p • i + q • j‖) :
    Direct d x u v := by
  intro p q hp hq
  refine (pow_le_pow_left₀ (norm_nonneg _) (proj p q) 2).trans ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_nonneg hq, mul_pow, mul_pow, hi, hj,
    real_inner_smul_left, real_inner_smul_right]
  unfold plane
  linarith only [mul_le_mul_of_nonneg_left hij (mul_nonneg hp hq)]

/-- A common residual vector and two isometries with the local Bell
overlap give the swapped estimate by Cauchy--Schwarz. -/
theorem swapped_of_insertions {y : ℝ} (z w : J) (v : E) (i j : J → E)
    (hv : ‖v‖^2 = y) (hi : ∀ r, ‖i r‖ = ‖r‖) (hj : ∀ r, ‖j r‖ = ‖r‖)
    (hij : ∀ r l, ⟪i r,j l⟫ ≤ (1/d)*‖r‖*‖l‖)
    (left : ∀ r, ⟪z,r⟫ = ⟪v,i r⟫) (right : ∀ l, ⟪w,l⟫ = ⟪v,j l⟫) :
    Swapped d y z w := by
  intro r l
  rw [left, right, ← inner_add_right]
  have z₀ := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v (i r+j l)) 2
  rw [sq_abs, mul_pow, hv] at z₀
  refine z₀.trans (mul_le_mul_of_nonneg_left ?_ (hv ▸ sq_nonneg _))
  rw [norm_add_sq_real, hi, hj]
  unfold plane
  linarith only [hij r l]

theorem Mixed.trace_pos (h : Mixed d s t) : 0 < tracePrice d s t := by
  have hs := h.first
  have ht := h.second
  have pd := h.det
  have hp := h.dim_pos
  unfold tracePrice
  positivity

theorem Mixed.direct_charge (h : Mixed d s t) (hc : 0 ≤ c) (hd : c ≤ d)
    {x : ℝ} (hx : 0 ≤ x) {u v : E} (H : Direct d x u v) :
    d^2 * num s t c u v ≤ gap s t d * tracePrice d s t * x := by
  have hp := h.dim_pos
  have ht := h.second
  have hk : 0 < gap s t c := h.det.trans_le (gap_le hc hd)
  have vv : ‖v‖^2 ≤ x := by
    simpa [plane] using H 0 1 le_rfl zero_le_one
  have raw : num s t c u v ≤ (s+t+2)*x := by
    apply le_of_mul_le_mul_left _ ht
    rw [num_split]
    refine (add_le_add (H t c ht.le hc) (mul_le_mul_of_nonneg_left vv hk.le)).trans ?_
    have cd : c * (1/d) ≤ 1 := by rw [← div_eq_mul_one_div]; exact (div_le_one hp).mpr hd
    have z := mul_le_mul_of_nonneg_left cd (mul_nonneg hx ht.le)
    unfold plane gap
    linarith only [z]
  calc
    _ ≤ d^2 * ((s+t+2)*x) := mul_le_mul_of_nonneg_left raw (sq_nonneg _)
    _ = gap s t d * tracePrice d s t * x := by rw [h.trace_eq]; ring

theorem Mixed.direct_price (h : Mixed d s t) (hc : 0 ≤ c) (hd : c ≤ d)
    {x : ℝ} (hx : 0 ≤ x) {u v : E} (H : Direct d x u v) :
    d^2 * num s t c u v ≤ gap s t c * tracePrice d s t * x := by
  refine (h.direct_charge hc hd hx H).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (gap_le hc hd) h.trace_pos.le) hx

/-- A scalar estimate extends to arbitrary vectors by replacing their
inner product by the product of their lengths. -/
theorem Mixed.block_bound (h : Mixed d s t) (hc : 0 ≤ c) (hd : c ≤ d) (r l : J) :
    plane d ‖r‖ ‖l‖ ≤ peak d s t * block s t c r l := by
  refine (h.envelope ‖r‖ ‖l‖).trans (mul_le_mul_of_nonneg_left ?_ h.peak_pos.le)
  have z := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_real_inner_le_norm r l)) hc
  have d₀ := mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg r) (norm_nonneg l))
  unfold block
  linarith only [z,d₀]

/-- Test the local dual inequality on its own two adjugate columns.
This recovers the spectral coefficient directly, even at zero length. -/
theorem Mixed.swapped_price (h : Mixed d s t) (hc : 0 ≤ c) (hd : c ≤ d)
    {y : ℝ} (hy : 0 ≤ y) {z w : J} (H : Swapped d y z w) :
    num s t c z w ≤ gap s t c * peak d s t * y := by
  have hk : 0 < gap s t c := h.det.trans_le (gap_le hc hd)
  have slope := le_trans (H (t • z + c • w) (c • z + s • w))
    (mul_le_mul_of_nonneg_left (h.block_bound hc hd _ _) hy)
  rw [adj_pair, adj_block] at slope
  by_contra! bad
  have np : 0 < num s t c z w :=
    lt_of_le_of_lt (mul_nonneg (mul_pos hk h.peak_pos).le hy) bad
  linarith only [slope,mul_lt_mul_of_pos_right bad np]

/-! ## The upper test on four simultaneous columns -/

/-- The two endpoint squared lengths and their scaled real overlap are
x, y, j. The mixed vectors are u and v. The contractions against the
endpoints are a₀, a₁ and b₀, b₁. The common space for the interchanged
vectors z₀, z₁ and w₀, w₁ may differ from the mixed space. -/
structure Columns (E J : Type*) where
  x : ℝ
  y : ℝ
  j : ℝ
  c : ℝ
  a₀ : E
  a₁ : E
  b₀ : E
  b₁ : E
  z₀ : J
  z₁ : J
  w₀ : J
  w₁ : J
  u : E
  v : E

/-- The endpoint cross inner product before scaling is j/d². The mixed
cross inner product is c times the real inner product of u,v divided
by d². Four interchange identities retain the tensor structure. -/
structure Overlap (d : ℝ) (o : Columns E J) : Prop where
  left : 0 ≤ o.x
  right : 0 ≤ o.y
  endpoint : o.j^2 ≤ o.x*o.y
  phase : 0 ≤ o.c
  limit : o.c ≤ d
  a : Direct d o.x o.a₀ o.a₁
  b : Direct d o.y o.b₀ o.b₁
  z : Swapped d o.y o.z₀ o.z₁
  w : Swapped d o.x o.w₀ o.w₁
  swap₀₀ : ⟪o.a₀,o.b₀⟫ = ⟪o.z₀,o.w₀⟫
  swap₀₁ : ⟪o.a₀,o.b₁⟫ = ⟪o.z₀,o.w₁⟫
  swap₁₀ : ⟪o.a₁,o.b₀⟫ = ⟪o.z₁,o.w₀⟫
  swap₁₁ : ⟪o.a₁,o.b₁⟫ = ⟪o.z₁,o.w₁⟫

/-- The four-column Gram slack, multiplied by d². -/
def loss (d s t e f : ℝ) (o : Columns E J) : ℝ :=
  e*o.x + f*o.y - 2*o.j +
    shifted d s t o.c (o.a₀+o.b₀) (o.a₁+o.b₁) o.u o.v

theorem endpoint_bound {x y j : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hj : j^2 ≤ x*y)
    (r : ℝ) : 2*r*j ≤ y + r^2*x := by
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz, zero_mul] at hj
    have hj₀ : j = 0 := sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _))
    simpa [← hz, hj₀] using hy
  · apply le_of_mul_le_mul_left _ hp
    linarith only [sq_nonneg (r*x-j),hj]

theorem Overlap.cross {o : Columns E J} (H : Overlap d o) (h : Mixed d s t) (r : ℝ) :
    2*r*pair s t o.c o.a₀ o.a₁ o.b₀ o.b₁ ≤
      gap s t o.c * peak d s t * (o.y+r^2*o.x) := by
  have eq : pair s t o.c o.a₀ o.a₁ o.b₀ o.b₁ =
      pair s t o.c o.z₀ o.z₁ o.w₀ o.w₁ := by
    rw [pair, pair, H.swap₀₀, H.swap₁₁, H.swap₀₁, H.swap₁₀]
  rw [eq]
  have hk := h.det.trans_le (gap_le H.phase H.limit)
  refine (num_polar h.second hk o.z₀ o.z₁ o.w₀ o.w₁ r).trans ?_
  rw [mul_add, mul_left_comm _ (r^2) o.x]
  exact add_le_add (h.swapped_price H.phase H.limit H.right H.z)
    (mul_le_mul_of_nonneg_left (h.swapped_price H.phase H.limit H.left H.w) (sq_nonneg r))

/-- Accounting identity for the five nonnegative costs after elimination.
The variables U and V denote direct contractions, R the interchanged
term, and z the mixed contribution before it is minimized. -/
theorem accounting {r k x y j U V R z : ℝ}
    (he : e-a = (1+d^2*m)*r) (hf : r*(f-a) = 1+d^2*m) :
    r*k*(e*x+f*y-2*j+z) =
      r*(k*z+d^2*(U+V+2*R)) +
      r*(k*a*x-d^2*U) + r*(k*a*y-d^2*V) +
      d^2*(k*m*(y+r^2*x)-2*r*R) + k*(y+r^2*x-2*r*j) := by
  have h₀ := congrArg (fun c : ℝ => r*k*x*c) he
  have h₁ := congrArg (fun c : ℝ => k*y*c) hf
  dsimp only at h₀ h₁
  linarith only [h₀,h₁]

/-- Retain the exact penalty for the failure of the two relative
rotations to align. The second term is the endpoint imbalance.
Either term alone can certify a strict loss. -/
theorem sharp_upper (h : Balanced d s t e f) {o : Columns E J} (H : Overlap d o)
    {r : ℝ} (hr : 0 < r) (he : e-tracePrice d s t = crossPrice d s t*r)
    (hf : r*(f-tracePrice d s t) = crossPrice d s t) :
    r * (d^2 - o.c^2) * tracePrice d s t * (o.x + o.y) +
      gap s t o.c * (o.y + r^2*o.x - 2*r*o.j) ≤
      r * gap s t o.c * loss d s t e f o := by
  have p := h.toMixed
  have hk := p.det.trans_le (gap_le H.phase H.limit)
  have ha := p.direct_charge H.phase H.limit H.left H.a
  have hb := p.direct_charge H.phase H.limit H.right H.b
  have hcross := H.cross p r
  have hs := schur_lower p.second hk d (o.a₀+o.b₀) (o.a₁+o.b₁) o.u o.v
  rw [num_add] at hs
  unfold loss
  unfold crossPrice at he hf
  rw [accounting (U := num s t o.c o.a₀ o.a₁) (V := num s t o.c o.b₀ o.b₁)
    (R := pair s t o.c o.a₀ o.a₁ o.b₀ o.b₁) he hf]
  rw [show d^2-o.c^2 = gap s t o.c - gap s t d by unfold gap; ring]
  linarith only [mul_nonneg hr.le hs, mul_le_mul_of_nonneg_left ha hr.le,
    mul_le_mul_of_nonneg_left hb hr.le, mul_le_mul_of_nonneg_left hcross (sq_nonneg d)]

theorem upper (h : Balanced d s t e f) {o : Columns E J} (H : Overlap d o) :
    0 ≤ loss d s t e f o := by
  obtain ⟨r,hr,he,hf⟩ := h.ratio
  have hk := h.toMixed.det.trans_le (gap_le H.phase H.limit)
  apply nonneg_of_mul_nonneg_right _ (mul_pos hr hk)
  refine le_trans (add_nonneg ?_ ?_) (sharp_upper h H hr he hf)
  · exact mul_nonneg (mul_nonneg (mul_nonneg hr.le
      (sub_nonneg.mpr (pow_le_pow_left₀ H.phase H.limit 2)))
      h.toMixed.trace_pos.le) (add_nonneg H.left H.right)
  · exact mul_nonneg hk.le (sub_nonneg.mpr (endpoint_bound H.left H.right H.endpoint r))

theorem Direct.zero {u v : E} (h : Direct d 0 u v) : u = 0 ∧ v = 0 := by
  have a : ‖u‖^2 ≤ 0 := by simpa using h 1 0 zero_le_one le_rfl
  have b : ‖v‖^2 ≤ 0 := by simpa using h 0 1 le_rfl zero_le_one
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _))),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm b (sq_nonneg _)))⟩

theorem block_zero (hs : 0 < s) (hk : 0 < gap s t c)
    {u v : E} (z : block s t c u v = 0) : u = 0 ∧ v = 0 := by
  have eq : num t s (-c) u v = 0 := by unfold block at z; unfold num; linarith only [z]
  have gg : gap t s (-c) = gap s t c := by unfold gap; ring
  have z' := num_split t s (-c) u v
  rw [gg,eq] at z'
  have hv : ‖v‖^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [z',sq_nonneg ‖s • u + -c • v‖]
  have hv' := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _)))
  rw [block,hv'] at z
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, inner_zero_right,
    sub_zero] at z
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hs.ne')),hv'⟩

/-! ## Conversion between the weighted quotient and the slack -/

variable {p q r u w : ℝ}

/-- Endpoint weights p,q and mixed weights r,u need not sum to one. -/
structure Weights (p q r u : ℝ) : Prop where
  left : 0 < p
  right : 0 < q
  first : 0 < r
  second : 0 < u

/-- A trial w at a question with weight p. -/
def price (d w p : ℝ) : ℝ := d^2*(w/p-1)

/-- The root on the branch where the mixed and endpoint minors are positive. -/
def Root (d p q r u w : ℝ) : Prop :=
  Balanced d (price d w r) (price d w u) (price d w p) (price d w q)

/-- Squared norm of the sum of accepted columns obtained from their
overlaps. The endpoint terms and the two mixed terms are counted once. -/
def total (d : ℝ) (o : Columns E J) : ℝ :=
  o.x+o.y+‖o.u‖^2+‖o.v‖^2 +
    (2*(o.j+o.c*⟪o.u,o.v⟫+
      d*(⟪o.a₀+o.b₀,o.u⟫+⟪o.a₁+o.b₁,o.v⟫)))/d^2

/-- Weighted denominator for the four columns. -/
def mass (p q r u : ℝ) (o : Columns E J) : ℝ :=
  o.x/p + o.y/q + ‖o.u‖^2/r + ‖o.v‖^2/u

def value (d p q r u : ℝ) (o : Columns E J) : ℝ :=
  total d o / mass p q r u o

omit [NormedAddCommGroup J] [InnerProductSpace ℝ J] in
theorem slack_identity (hd : 0 < d) (p q r u w : ℝ) (o : Columns E J) :
    loss d (price d w r) (price d w u) (price d w p) (price d w q) o =
      d^2*(w*mass p q r u o - total d o) := by
  rw [mul_sub (d^2) (w*mass p q r u o), total, mul_add (d^2),
    mul_div_cancel₀ _ (sq_pos_of_pos hd).ne']
  unfold loss price shifted block mass
  simp only [div_eq_mul_inv]
  ring

theorem weighted_upper (h : Root d p q r u w)
    {o : Columns E J} (H : Overlap d o) (hm : 0 < mass p q r u o) :
    value d p q r u o ≤ w := by
  unfold Root at h
  have hd := h.toMixed.dim_pos
  have z := upper h H
  rw [slack_identity hd] at z
  exact (div_le_iff₀ hm).mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right z (sq_pos_of_pos hd)))

omit [NormedAddCommGroup J] [InnerProductSpace ℝ J] in
theorem weighted_equality (hd : 0 < d) {o : Columns E J}
    (hm : 0 < mass p q r u o)
    (zero : loss d (price d w r) (price d w u) (price d w p) (price d w q) o = 0) :
    value d p q r u o = w := by
  rw [slack_identity hd] at zero
  exact (div_eq_iff hm.ne').mpr
    (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sq_pos_of_pos hd).ne')).symm

/-- Equality forces phase alignment and fixes the two nonzero endpoint lengths.
The root equation has a unique positive amplitude ratio. -/
theorem weighted_rigidity (h : Root d p q r u w)
    {o : Columns E J} (H : Overlap d o) (hm : 0 < mass p q r u o)
    (hv : value d p q r u o = w) :
    let s := price d w r
    let t := price d w u
    o.c = d ∧ 0 < o.x ∧ 0 < o.y ∧
      ∃ a : ℝ, 0 < a ∧ price d w p - tracePrice d s t = crossPrice d s t * a ∧
        a * (price d w q - tracePrice d s t) = crossPrice d s t ∧
        o.j = a*o.x ∧ o.y = a^2*o.x := by
  intro s t
  have bal : Balanced d s t (price d w p) (price d w q) := h
  have hmix := bal.toMixed
  have hk := hmix.det.trans_le (gap_le H.phase H.limit)
  have zero : loss d s t (price d w p) (price d w q) o = 0 := by
    unfold s t
    rw [slack_identity hmix.dim_pos,(div_eq_iff hm.ne').mp hv,sub_self,mul_zero]
  obtain ⟨a,ha,hp,hq⟩ := bal.ratio
  have tight := sharp_upper bal H ha hp hq
  rw [zero,mul_zero] at tight
  have d₀ := sub_nonneg.mpr (pow_le_pow_left₀ H.phase H.limit 2)
  have one := mul_nonneg (mul_nonneg (mul_nonneg ha.le d₀)
      hmix.trace_pos.le) (add_nonneg H.left H.right)
  have two := mul_nonneg hk.le (sub_nonneg.mpr (endpoint_bound H.left H.right H.endpoint a))
  have jac : o.y + a^2*o.x - 2*a*o.j = 0 := by
    apply (mul_eq_zero.mp (show gap s t o.c * (o.y + a^2*o.x - 2*a*o.j) = 0 by
      linarith only [tight,one,two])).resolve_left hk.ne'
  have je : o.j = a*o.x := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    have t₁ := congrArg (fun v : ℝ => o.x * v) jac
    dsimp only at t₁
    linarith only [H.endpoint,sq_nonneg (o.j - a*o.x),t₁]
  have ye : o.y = a^2*o.x := by rw [je] at jac; linarith only [jac]
  have xl : 0 < o.x := by
    refine lt_of_le_of_ne H.left ?_
    intro none
    have xa := none.symm
    have yb : o.y = 0 := by rw [ye,xa,mul_zero]
    have xa' := H.a
    have yb' := H.b
    rw [xa] at xa'
    rw [yb] at yb'
    obtain ⟨h₀,h₁⟩ := Direct.zero xa'
    obtain ⟨k₀,k₁⟩ := Direct.zero yb'
    simp only [loss,shifted,je,xa,yb,h₀,h₁,k₀,k₁,mul_zero,add_zero,zero_add,
      sub_zero,inner_zero_left] at zero
    obtain ⟨hu,hv'⟩ := block_zero hmix.first hk zero
    simp [mass,xa,yb,hu,hv'] at hm
  have yr : 0 < o.y := by rw [ye]; exact mul_pos (sq_pos_of_pos ha) xl
  have ce : o.c = d := by
    refine le_antisymm H.limit (le_of_not_gt fun bad => ?_)
    have dd : 0 < d^2 - o.c^2 := by
      linarith only [mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg hmix.dim_pos H.phase)]
    exact (not_lt_of_ge tight) (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (mul_pos ha dd) hmix.trace_pos) (add_pos xl yr)) two)
  exact ⟨ce,xl,yr,a,ha,hp,hq,je,ye⟩

/-! ## A maximizing direction and the balanced lower test -/

/-- In an orthonormal coordinate system aligned with the maximizing
direction, the two logical embeddings are proportional to
(P,Q) and (R,S). Their common squared length is n. -/
structure Direction (d s t : ℝ) where
  P : ℝ
  Q : ℝ
  R : ℝ
  S : ℝ
  n : ℝ
  length : 0 < n
  first : 0 ≤ P
  second : 0 ≤ R
  left : P^2+Q^2 = n
  right : R^2+S^2 = n
  meet : P*R+Q*S = n*(1/d)
  top : t*P^2 + s*R^2 + 2*d*P*R = gap s t d * peak d s t * n

/-- Coordinates of a positive eigenvector from the first row of the
singular two-by-two comparison. -/
theorem Mixed.direction (h : Mixed d s t) : Nonempty (Direction d s t) := by
  have hd := h.dim_pos
  have hm := h.peak_pos
  let x := peak d s t*d+1/d
  let y := peak d s t*s-1
  let g := 1/d
  let h₀ := Real.sqrt (1-g^2)
  let P := x+g*y
  let R := g*x+y
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := h.first_minor
  have hg : 0 < g := by unfold g; positivity
  have hg' : g ≤ 1 := (div_le_one hd).mpr h.dim.le
  have hh : h₀^2 = 1-g^2 := Real.sq_sqrt (by
    have z := pow_le_pow_left₀ hg.le hg' 2
    linarith only [z])
  have first : P = peak d s t * (s*x-d*y) := by
    unfold P x g y
    ring
  have second : R = peak d s t * (t*y-d*x) := by
    unfold R x g y
    linarith only [h.peak_det]
  have p₀ : t*P+d*R = gap s t d * peak d s t * x := by
    rw [first, second, gap]
    ring
  have p₁ : d*P+s*R = gap s t d * peak d s t * y := by
    rw [first, second, gap]
    ring
  refine ⟨⟨P,-h₀*y,R,h₀*x,plane d x y,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · unfold plane
    positivity
  · unfold P
    positivity
  · unfold R
    positivity
  · unfold P g plane
    rw [mul_pow (-h₀), neg_sq, hh]
    unfold g
    ring
  · unfold R g plane
    rw [mul_pow h₀, hh]
    unfold g
    ring
  · have z := congrArg (fun a : ℝ => a*x*y) hh
    dsimp only at z
    unfold P R plane
    change _ = (x^2+y^2+2*g*x*y)*g
    linarith only [z]
  · calc
      _ = (t*P+d*R)*P + (d*P+s*R)*R := by ring
      _ = gap s t d * peak d s t * (x*P+y*R) := by rw [p₀,p₁]; ring
      _ = _ := by unfold P R g plane; ring

theorem Direction.projection (D : Direction d s t) (x y : ℝ) :
    (D.P*x + D.R*y)^2 ≤ D.n * plane d x y := by
  have eq : (D.P*x + D.R*y)^2 + (D.Q*x + D.S*y)^2 = D.n * plane d x y := by
    calc
      _ = (D.P^2+D.Q^2)*x^2 + (D.R^2+D.S^2)*y^2 + 2*(D.P*D.R+D.Q*D.S)*x*y := by ring
      _ = _ := by rw [D.left,D.right,D.meet,plane]; ring
  linarith only [eq, sq_nonneg (D.Q*x + D.S*y)]

theorem Direction.swapped (D : Direction d s t) (a : ℝ) {v : E} (hv : ‖v‖ = 1) :
    Swapped d (a^2*D.n) ((a*D.P) • v) ((a*D.R) • v) := by
  intro x y
  have aux (r : ℝ) (hr : 0 ≤ r) (w : E) : |r*⟪v,w⟫| ≤ r*‖w‖ := by
    have b := abs_real_inner_le_norm v w
    rw [hv,one_mul] at b
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left b hr
  have hh := (abs_add_le (D.P*⟪v,x⟫) (D.R*⟪v,y⟫)).trans
    (add_le_add (aux D.P D.first x) (aux D.R D.second y))
  have hq := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hq
  rw [real_inner_smul_left, real_inner_smul_left]
  calc
    _ = a^2*(D.P*⟪v,x⟫+D.R*⟪v,y⟫)^2 := by ring
    _ ≤ a^2*(D.n*plane d ‖x‖ ‖y‖) := mul_le_mul_of_nonneg_left
      (hq.trans (D.projection ‖x‖ ‖y‖)) (sq_nonneg _)
    _ = _ := by ring

/-- The three directions needed by the contractions of the twelve
columns in the paper. Coordinate zero is shared by both sides. -/
abbrev Residual := EuclideanSpace ℝ (Fin 3)

def axis (i : Fin 3) : Residual := EuclideanSpace.single i 1

def row (i : Fin 3) (a p q : ℝ) : Residual :=
  (a*p) • axis 0 + (a*q) • axis i

theorem row_inner {i : Fin 3} (hi : i ≠ 0) (a p q r u : ℝ) :
    ⟪row i a p q,row i a r u⟫ = a^2*(p*r+q*u) := by
  simp [row,axis,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,
    hi,Ne.symm hi]
  ring

theorem interchanged (a b p q r u : ℝ) :
    ⟪row 1 a p q,row 2 b r u⟫ = ⟪(b*p) • axis 0,(a*r) • axis 0⟫ := by
  norm_num [row,axis,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  ring

theorem Direction.rows (D : Direction d s t) (hd : 0 < d) {i : Fin 3} (hi : i ≠ 0) (a : ℝ) :
    let x := row i a D.P D.Q
    let y := row i a D.R D.S
    Direct d (a^2*D.n) x y ∧ num s t d x y = (s+t+2)*(a^2*D.n) := by
  intro x y
  have hx : ‖x‖^2 = a^2*D.n := by
    rw [← real_inner_self_eq_norm_sq, row_inner hi, ← sq, ← sq, D.left]
  have hy : ‖y‖^2 = a^2*D.n := by
    rw [← real_inner_self_eq_norm_sq, row_inner hi, ← sq, ← sq, D.right]
  have eq : ⟪x,y⟫ = a^2*D.n*(1/d) := by
    rw [row_inner hi, D.meet, mul_assoc]
  constructor
  · exact direct_of_contraction x y x y hx hy eq.le (fun _ _ => le_rfl)
  · rw [num,hx,hy,eq]
    field_simp
    ring

theorem Direction.cross (D : Direction d s t) (a b : ℝ) :
    pair s t d (row 1 a D.P D.Q) (row 1 a D.R D.S)
      (row 2 b D.P D.Q) (row 2 b D.R D.S) =
      gap s t d * peak d s t * (a*b*D.n) := by
  simp only [pair,interchanged,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,axis,EuclideanSpace.norm_single,norm_one]
  have z := congrArg (fun u : ℝ => a*b*u) D.top
  dsimp only at z
  linarith only [z]

/-- The common coordinate is the product of the two maximizing axes.
The other two coordinates put the orthogonal direction on one side
at a time. The mixed vectors minimize the quadratic form. -/
def Direction.witness (D : Direction d s t) (b : ℝ) : Columns Residual Residual :=
  let a₀ := row 1 1 D.P D.Q
  let a₁ := row 1 1 D.R D.S
  let b₀ := row 2 b D.P D.Q
  let b₁ := row 2 b D.R D.S
  let x := a₀+b₀
  let y := a₁+b₁
  ⟨D.n, b^2*D.n, b*D.n, d, a₀, a₁, b₀, b₁,
    (b*D.P) • axis 0, (b*D.R) • axis 0,
    ((1:ℝ)*D.P) • axis 0, ((1:ℝ)*D.R) • axis 0,
    (d/gap s t d) • (t • x + d • y),
    (d/gap s t d) • (d • x + s • y)⟩

theorem Direction.overlap (D : Direction d s t) (h : Mixed d s t) (b : ℝ) :
    Overlap d (D.witness b) := by
  have ha := (D.rows h.dim_pos (by decide : (1 : Fin 3) ≠ 0) 1).1
  have unit : ‖axis 0‖ = 1 := by simp [axis]
  have hsw := D.swapped 1 unit
  rw [one_pow, one_mul] at ha hsw
  refine ⟨D.length.le,mul_nonneg (sq_nonneg b) D.length.le,?_,h.dim_pos.le,le_rfl,
    ha,(D.rows h.dim_pos (by decide : (2 : Fin 3) ≠ 0) b).1,D.swapped b unit,hsw,
    interchanged 1 b D.P D.Q D.P D.Q,interchanged 1 b D.P D.Q D.R D.S,
    interchanged 1 b D.R D.S D.P D.Q,interchanged 1 b D.R D.S D.R D.S⟩
  change (b*D.n)^2 ≤ D.n*(b^2*D.n)
  exact le_of_eq (by ring)

theorem Direction.mass_pos (D : Direction d s t) (b : ℝ) (h : Weights p q r u) :
    0 < mass p q r u (D.witness b) := by
  have hx : 0 < (D.witness b).x := D.length
  have hy : 0 ≤ (D.witness b).y := mul_nonneg (sq_nonneg b) D.length.le
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (div_pos hx h.left) (div_nonneg hy h.right.le))
    (div_nonneg (sq_nonneg _) h.first.le)) (div_nonneg (sq_nonneg _) h.second.le)

theorem Direction.zero (D : Direction d s t) (h : Balanced d s t e f)
    (hb : 0 < b) (he : e-tracePrice d s t = crossPrice d s t*b)
    (hf : b*(f-tracePrice d s t) = crossPrice d s t) :
    loss d s t e f (D.witness b) = 0 := by
  let o := D.witness b
  have hm := h.toMixed
  have hu : num s t d o.a₀ o.a₁ = (s+t+2)*D.n := by
    have z := (D.rows hm.dim_pos (by decide : (1 : Fin 3) ≠ 0) 1).2
    rw [one_pow, one_mul] at z
    exact z
  have hv : num s t d o.b₀ o.b₁ = (s+t+2)*(b^2*D.n) :=
    (D.rows hm.dim_pos (by decide : (2 : Fin 3) ≠ 0) b).2
  have hc : pair s t d o.a₀ o.a₁ o.b₀ o.b₁ =
      gap s t d * peak d s t * (b*D.n) := by
    have z := D.cross 1 b
    rw [one_mul] at z
    exact z
  have hs : gap s t d * shifted d s t d (o.a₀+o.b₀) (o.a₁+o.b₁) o.u o.v +
      d^2*num s t d (o.a₀+o.b₀) (o.a₁+o.b₁) = 0 :=
    schur_equal hm.det d (o.a₀+o.b₀) (o.a₁+o.b₁)
  rw [num_add] at hs
  have id : loss d s t e f o = e*D.n + f*(b^2*D.n) - 2*(b*D.n) +
      shifted d s t d (o.a₀+o.b₀) (o.a₁+o.b₁) o.u o.v := rfl
  apply (mul_eq_zero.mp (show (b*gap s t d) * loss d s t e f o = 0 by
    unfold crossPrice at he hf
    rw [id, accounting (U := num s t d o.a₀ o.a₁) (V := num s t d o.b₀ o.b₁)
      (R := pair s t d o.a₀ o.a₁ o.b₀ o.b₁) he hf, hs, hu, hv, hc, hm.trace_eq]
    ring)).resolve_left (mul_pos hb hm.det).ne'

/-- Lower attainment uses exactly three residual coordinates even for
unequal mixed prices. The decoder realization is a separate step. -/
theorem weighted_lower (hw : Weights p q r u) (h : Root d p q r u w) :
    ∃ o : Columns Residual Residual, Overlap d o ∧
      0 < mass p q r u o ∧ value d p q r u o = w := by
  unfold Root at h
  obtain ⟨D⟩ := h.toMixed.direction
  obtain ⟨b,hb,he,hf⟩ := h.ratio
  have pos := D.mass_pos b hw
  exact ⟨D.witness b,D.overlap h.toMixed b,pos,
    weighted_equality h.toMixed.dim_pos pos (D.zero h hb he hf)⟩

/-- Scores from arbitrary real inner product spaces obey the upper
estimate. Equality needs only this fixed three-dimensional family. -/
def scores (d p q r u : ℝ) : Set ℝ :=
  {w | ∃ o : Columns Residual Residual, Overlap d o ∧
    0 < mass p q r u o ∧ value d p q r u o = w}

theorem greatest (hw : Weights p q r u) (h : Root d p q r u w) :
    IsGreatest (scores d p q r u) w := by
  refine ⟨weighted_lower hw h, ?_⟩
  rintro _ ⟨o,H,hm,rfl⟩
  exact weighted_upper h H hm

theorem unique (hw : Weights p q r u) {v : ℝ}
    (h : Root d p q r u w) (k : Root d p q r u v) : w = v :=
  (greatest hw h).unique (greatest hw k)

/-! ## Existence of the positive root

Multiplying the scalar determinant by the squared mixed determinant
removes its poles. Taking positive parts prevents the wrong branch of
the determinant from supplying a spurious zero.
-/

def margin (d s t e : ℝ) : ℝ := max 0 (gap s t d * e - d^2*(s+t+2))

def coupling (d s t : ℝ) : ℝ :=
  max 0 (gap s t d) + d^2*(s+t+2+Real.sqrt (discr d s t))/2

def crossing (d s t e f : ℝ) : ℝ :=
  margin d s t e * margin d s t f - (coupling d s t)^2

theorem coupling_pos (hd : 1 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 < coupling d s t := by
  have hd₀ := zero_lt_one.trans hd
  exact add_pos_of_nonneg_of_pos (le_max_left _ _) (by positivity)

theorem Mixed.coupling_eq (h : Mixed d s t) :
    coupling d s t = gap s t d * crossPrice d s t := by
  rw [coupling, max_eq_right h.det.le, crossPrice]
  have z := congrArg (fun x : ℝ => d^2*x) h.peak_eq
  dsimp only at z
  linarith only [z]

theorem Mixed.margin_eq (h : Mixed d s t) (he : 0 < margin d s t e) :
    margin d s t e = gap s t d * (e-tracePrice d s t) := by
  have hpos : 0 < gap s t d * e - d^2*(s+t+2) :=
    (lt_max_iff.mp he).resolve_left (lt_irrefl _)
  rw [margin,max_eq_right hpos.le,mul_sub,h.trace_eq]

theorem balanced_of_crossing (hd : 1 < d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (zero : crossing d s t e f = 0) : Balanced d s t e f := by
  have eq : margin d s t e * margin d s t f = (coupling d s t)^2 :=
    sub_eq_zero.mp zero
  have prod : 0 < margin d s t e * margin d s t f :=
    eq.symm ▸ sq_pos_of_pos (coupling_pos hd hs ht)
  have ha := pos_of_mul_pos_left prod (le_max_left _ _ : 0 ≤ margin d s t f)
  have hb := pos_of_mul_pos_right prod ha.le
  have hm : 0 < gap s t d * e - d^2*(s+t+2) :=
    (lt_max_iff.mp ha).resolve_left (lt_irrefl _)
  have hk : 0 < gap s t d := pos_of_mul_pos_left
    ((show 0 ≤ d^2*(s+t+2) by positivity).trans_lt (sub_pos.mp hm)) he
  have hst : 0 < s*t := (sq_nonneg d).trans_lt (sub_pos.mp hk)
  have H : Mixed d s t := ⟨hd,pos_of_mul_pos_left hst ht,pos_of_mul_pos_right hst hs,hk⟩
  rw [H.margin_eq ha,H.margin_eq hb,H.coupling_eq] at eq
  rw [H.margin_eq ha] at ha
  rw [H.margin_eq hb] at hb
  refine ⟨H,sub_pos.mp (pos_of_mul_pos_right ha hk.le),
    sub_pos.mp (pos_of_mul_pos_right hb hk.le),?_⟩
  apply mul_left_cancel₀ (sq_pos_of_pos hk).ne'
  linarith only [eq]

theorem mixed_high (hd : 1 < d) (hs : 4*d^2 ≤ s) (ht : 4*d^2 ≤ t) :
    d^2*(s+t+2) ≤ gap s t d := by
  have hd₀ : 1 < d^2 := one_lt_pow₀ hd (by decide)
  have hst : 3 ≤ s+t := by linarith only [hd₀,hs,ht]
  have hp : 0 ≤ s := le_trans (by positivity) hs
  have hq : 0 ≤ t := le_trans (by positivity) ht
  unfold gap
  linarith only [mul_le_mul_of_nonneg_right hs hq,mul_le_mul_of_nonneg_right ht hp,
    mul_le_mul_of_nonneg_left hst (sq_nonneg d)]

theorem crossing_high (hd : 1 < d) (hs : 4*d^2 ≤ s) (ht : 4*d^2 ≤ t)
    (he : 4*d^2 ≤ e) (hf : 4*d^2 ≤ f) : 0 ≤ crossing d s t e f := by
  have hp : 0 ≤ s := le_trans (by positivity) hs
  have hq : 0 ≤ t := le_trans (by positivity) ht
  have hd₀ := zero_lt_one.trans hd
  have high := mixed_high hd hs ht
  have hk : 0 < gap s t d := lt_of_lt_of_le (by positivity) high
  have hunit : 1/d ≤ 1 := (div_le_one hd₀).mpr hd.le
  have hsmall : 0 ≤ 1-(1/d)^2 := by
    have z := pow_le_pow_left₀ (by positivity) hunit 2
    linarith only [z]
  have bound : Real.sqrt (discr d s t) ≤ s+t+2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact sub_le_self _ (mul_nonneg (by positivity) hsmall)
  have coupling_le : coupling d s t ≤ 2 * gap s t d := by
    rw [coupling,max_eq_right hk.le]
    linarith only [high,mul_le_mul_of_nonneg_left bound (sq_nonneg d)]
  have step (a : ℝ) (h : 4*d^2 ≤ a) : coupling d s t ≤ margin d s t a := by
    have hlarge : 3 ≤ a := by linarith only [h,one_lt_pow₀ hd (by decide : 2 ≠ 0)]
    refine le_trans coupling_le (le_trans ?_ (le_max_right _ _))
    linarith only [high, mul_le_mul_of_nonneg_left hlarge hk.le]
  have pos := coupling_pos hd hp hq
  unfold crossing
  apply sub_nonneg.mpr
  rw [sq]
  exact mul_le_mul (step e he) (step f hf) pos.le (pos.le.trans (step e he))

theorem price_nonneg (hp : 0 < p) (hw : p ≤ w) (d : ℝ) : 0 ≤ price d w p :=
  mul_nonneg (sq_nonneg d) (sub_nonneg.mpr ((one_le_div hp).mpr hw))

theorem price_high (hp : 0 < p) (hw : 5*p ≤ w) (d : ℝ) : 4*d^2 ≤ price d w p := by
  have h : 5 ≤ w/p := (le_div_iff₀ hp).mpr hw
  unfold price
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d)]

def start (p q r u : ℝ) : ℝ := max (max p q) (max r u)

theorem start_le (p q r u : ℝ) :
    p ≤ start p q r u ∧ q ≤ start p q r u ∧ r ≤ start p q r u ∧ u ≤ start p q r u :=
  ⟨le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

def search (d p q r u w : ℝ) : ℝ :=
  crossing d (price d w r) (price d w u) (price d w p) (price d w q)

theorem crossing_low (hd : 1 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hz : s = 0 ∨ t = 0 ∨ e = 0 ∨ f = 0) : crossing d s t e f < 0 := by
  have cost : 0 ≤ d^2*(s+t+2) := by positivity
  have edge : (gap s t d ≤ 0) ∨ (e = 0 ∨ f = 0) := by
    rcases hz with h | h | h
    · exact Or.inl (by rw [gap,h,zero_mul]; linarith only [sq_nonneg d])
    · exact Or.inl (by rw [gap,h,mul_zero]; linarith only [sq_nonneg d])
    · exact Or.inr h
  have single : margin d s t 0 = 0 := by
    rw [margin,mul_zero,max_eq_left (sub_nonpos.mpr cost)]
  have empty : margin d s t e * margin d s t f = 0 := by
    rcases edge with hk|h|h
    · have h' := (mul_nonpos_of_nonpos_of_nonneg hk he).trans cost
      rw [margin,max_eq_left (sub_nonpos.mpr h'),zero_mul]
    · rw [h,single,zero_mul]
    · rw [h,single,mul_zero]
  rw [crossing,empty]
  exact sub_neg.mpr (sq_pos_of_pos (coupling_pos hd hs ht))

theorem search_low (hd : 1 < d) (h : Weights p q r u) :
    search d p q r u (start p q r u) < 0 := by
  obtain ⟨hp,_,hr,hu⟩ := start_le p q r u
  refine crossing_low hd (price_nonneg h.first hr d) (price_nonneg h.second hu d)
    (price_nonneg h.left hp d) ?_
  have vanish (a : ℝ) (ha : 0 < a) : price d a a = 0 := by
    rw [price, div_self ha.ne', sub_self, mul_zero]
  unfold start
  rcases max_choice (max p q) (max r u) with hl|hl
  · rcases max_choice p q with hm|hm
    · exact Or.inr (Or.inr (Or.inl (by rw [hl,hm,vanish p h.left])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hl,hm,vanish q h.right])))
  · rcases max_choice r u with hm|hm
    · exact Or.inl (by rw [hl,hm,vanish r h.first])
    · exact Or.inr (Or.inl (by rw [hl,hm,vanish u h.second]))

theorem continuous_search (d p q r u : ℝ) : Continuous (search d p q r u) := by
  unfold search crossing margin coupling discr gap price
  simp only [div_eq_mul_inv]
  fun_prop

theorem root_exists (hd : 1 < d) (h : Weights p q r u) :
    ∃ w, start p q r u < w ∧ Root d p q r u w := by
  let l := start p q r u
  have pos : 0 < l := h.left.trans_le (start_le p q r u).1
  have order : l ≤ 5*l := by linarith only [pos]
  have hl := search_low hd h
  obtain ⟨hp,hq,hr,hu⟩ := start_le p q r u
  have scale (a : ℝ) (ha : a ≤ l) : 5*a ≤ 5*l :=
    mul_le_mul_of_nonneg_left ha (by norm_num)
  have hh : 0 ≤ search d p q r u (5*l) :=
    crossing_high hd (price_high h.first (scale r hr) d)
      (price_high h.second (scale u hu) d) (price_high h.left (scale p hp) d)
      (price_high h.right (scale q hq) d)
  obtain ⟨w,⟨ha,_⟩,hz⟩ := intermediate_value_Icc order
    (continuous_search d p q r u).continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hh⟩)
  refine ⟨w,lt_of_le_of_ne ha ?_,balanced_of_crossing hd
    (price_nonneg h.first (hr.trans ha) d) (price_nonneg h.second (hu.trans ha) d)
    (price_nonneg h.left (hp.trans ha) d) hz⟩
  intro wrong
  exact hl.ne (by rw [← wrong] at hz; exact hz)

/-- Existence, uniqueness and attainment for every positive weight tuple. -/
theorem reuse_value (hd : 1 < d) (h : Weights p q r u) :
    ∃! w, start p q r u < w ∧ Root d p q r u w ∧ IsGreatest (scores d p q r u) w := by
  obtain ⟨w,hw,hroot⟩ := root_exists hd h
  exact ⟨w,⟨hw,hroot,greatest h hroot⟩,fun _ hy => unique h hy.2.1 hroot⟩

/-! ## From column overlaps to scores of actual projections -/

section Physical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {L R X Y : H}

/-- The data needed from four physical accepted columns in a common
ambient space. The mixed vectors lie in the free space E. -/
structure Realizes (d : ℝ) (o : Columns E J) (L R X Y : H) : Prop where
  left : ‖L‖^2 = o.x
  right : ‖R‖^2 = o.y
  first : ‖X‖^2 = ‖o.u‖^2
  second : ‖Y‖^2 = ‖o.v‖^2
  ends : d^2*⟪L,R⟫ = o.j
  mixed : d^2*⟪X,Y⟫ = o.c*⟪o.u,o.v⟫
  between : d*⟪L+R,X+Y⟫ = ⟪o.a₀+o.b₀,o.u⟫+⟪o.a₁+o.b₁,o.v⟫

omit [NormedAddCommGroup J] [InnerProductSpace ℝ J] in
theorem Realizes.denominator {o : Columns E J} (h : Realizes d o L R X Y) (p q r u : ℝ) :
    ‖L‖^2/p+‖R‖^2/q+‖X‖^2/r+‖Y‖^2/u = mass p q r u o := by
  rw [h.left,h.right,h.first,h.second,mass]

omit [NormedAddCommGroup J] [InnerProductSpace ℝ J] in
theorem Realizes.numerator {o : Columns E J} (h : Realizes d o L R X Y) (hd : 0 < d) :
    ‖L+R+(X+Y)‖^2 = total d o := by
  rw [norm_add_sq_real,norm_add_sq_real L R,norm_add_sq_real X Y,
    h.left,h.right,h.first,h.second,total,← h.ends,← h.mixed,← h.between]
  field_simp
  ring

theorem Root.positive (h : Root d p q r u w) (hw : Weights p q r u) : 0 < w := by
  unfold Root at h
  have hprice := h.toMixed.first
  unfold price at hprice
  have hdiv := pos_of_mul_pos_right hprice (sq_nonneg d)
  exact hw.first.trans ((one_lt_div hw.first).mp (sub_pos.mp hdiv))

/-- Upper score for a unit input and its four projections. The
hypotheses on each projection follow from symmetry and idempotence
by `Cloning.WeightedCycle.projection`. The columns are scaled by
the question weights, as required by the variational test. -/
theorem projected_upper (hw : Weights p q r u) (h : Root d p q r u w) (ψ : H)
    (unit : ‖ψ‖ = 1) (hL : ⟪ψ,L⟫ = ‖L‖^2) (hR : ⟪ψ,R⟫ = ‖R‖^2)
    (hX : ⟪ψ,X⟫ = ‖X‖^2) (hY : ⟪ψ,Y⟫ = ‖Y‖^2)
    {o : Columns E J} (O : Overlap d o)
    (data : Realizes d o (p • L) (q • R) (r • X) (u • Y)) :
    p*‖L‖^2 + q*‖R‖^2 + r*‖X‖^2 + u*‖Y‖^2 ≤ w := by
  have hp := Root.positive h hw
  unfold Root at h
  have hd := h.toMixed.dim_pos
  have z := upper h O
  rw [slack_identity hd] at z
  have a := sub_nonneg.mp (nonneg_of_mul_nonneg_right z (sq_pos_of_pos hd))
  rw [← data.numerator hd,← data.denominator,
    ← WeightedCycle.accepted hw.left hL,← WeightedCycle.accepted hw.right hR,
    ← WeightedCycle.accepted hw.first hX,← WeightedCycle.accepted hw.second hY,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,hL,hR,hX,hY] at a
  have c := sq_nonneg ‖w • ψ - (p • L + q • R + (r • X + u • Y))‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hp,unit,
    real_inner_smul_left,inner_add_right,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,hL,hR,hX,hY] at c
  apply le_of_mul_le_mul_left _ hp
  linarith only [a,c]

omit [NormedAddCommGroup J] [InnerProductSpace ℝ J] in
/-- For any realization of an attaining tuple the sum is nonzero,
and normalizing it gives a score at least the root. Here PL, PR, PX
and PY are the projections of the sum itself. -/
theorem projected_lower (hw : Weights p q r u) (h : Root d p q r u w)
    {o : Columns E J} (hm : 0 < mass p q r u o) (hv : value d p q r u o = w)
    (data : Realizes d o L R X Y) (S PL PR PX PY : H) (sum : L+R+(X+Y) = S)
    (keepL : ⟪PL,L⟫ = ⟪S,L⟫) (keepR : ⟪PR,R⟫ = ⟪S,R⟫)
    (keepX : ⟪PX,X⟫ = ⟪S,X⟫) (keepY : ⟪PY,Y⟫ = ⟪S,Y⟫) :
    0 < ‖S‖^2 ∧ w*‖S‖^2 ≤ p*‖PL‖^2 + q*‖PR‖^2 + r*‖PX‖^2 + u*‖PY‖^2 := by
  have hp := Root.positive h hw
  unfold Root at h
  have z := (div_eq_iff hm.ne').mp hv
  rw [← data.numerator h.toMixed.dim_pos, sum] at z
  refine ⟨z.symm ▸ mul_pos hp hm, ?_⟩
  refine WeightedCycle.score_lower hw.left hw.right hw.first hw.second
    w S L R X Y PL PR PX PY sum keepL keepR keepX keepY ?_
  rw [← data.denominator] at z
  simp only [div_eq_mul_inv] at z ⊢
  linarith only [z]

end Physical

/-! ## Two exact examples -/

/-- At uniform qubit weights the reuse value is the original
Naig--Fenner lower bound. -/
theorem qubit_root :
    Root 2 (1/4) (1/4) (1/4) (1/4) ((5+Real.sqrt 17)/16) := by
  let z := 1+Real.sqrt 17
  have pl : price 2 ((5+Real.sqrt 17)/16) (1/4) = z := by unfold price z; ring
  have eq : z^2 - 2*z - 16 = 0 := by
    unfold z
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)]
  have hz : 0 < z := by unfold z; positivity
  have hk : 0 < gap z z 2 := by unfold gap; linarith only [eq,hz]
  have h : Mixed 2 z z := ⟨by norm_num,hz,hz,hk⟩
  have rhs : Real.sqrt (discr 2 z z) = z+4 := by
    have test : discr 2 z z = (z+4)^2 := by unfold discr gap; ring
    rw [test,Real.sqrt_sq (by positivity)]
  have e : z-tracePrice 2 z z = crossPrice 2 z z := by
    apply mul_left_cancel₀ hk.ne'
    rw [mul_sub,h.trace_eq,← h.coupling_eq,coupling,max_eq_right hk.le,rhs]
    unfold gap
    apply sub_eq_zero.mp
    calc
      _ = (z+1)*(z^2 - 2*z - 16) := by ring
      _ = 0 := by rw [eq, mul_zero]
  have l : tracePrice 2 z z < z := sub_pos.mp (e.symm ▸ h.cross_pos)
  unfold Root
  rw [pl]
  exact ⟨h,l,l,by rw [e,sq]⟩

theorem qubit_uniform :
    IsGreatest (scores 2 (1/4) (1/4) (1/4) (1/4)) ((5+Real.sqrt 17)/16) :=
  greatest (by constructor <;> norm_num) qubit_root

/-- A fully asymmetric qutrit example with normalized probabilities.
The mixed prices are 3 and 21. -/
theorem qutrit_root :
    Root 3 (1026/5331) (1512/5331) (1995/5331) (798/5331) (2660/5331) := by
  have h : Mixed 3 3 21 := by constructor <;> norm_num [gap]
  have hd : Real.sqrt (discr 3 3 21) = 22 := by
    rw [show discr 3 3 21 = (22:ℝ)^2 by norm_num [discr,gap],
      Real.sqrt_sq (by norm_num)]
  have aa : tracePrice 3 3 21 = 13/3 := by norm_num [tracePrice,gap]
  have bb : crossPrice 3 3 21 = 5 := by rw [crossPrice,peak,hd]; norm_num [gap]
  norm_num [Root,price]
  exact ⟨h,by rw [aa]; norm_num,by rw [aa]; norm_num,by rw [aa,bb]; norm_num⟩

theorem qutrit_weighted :
    IsGreatest (scores 3 (1026/5331) (1512/5331) (1995/5331) (798/5331)) (2660/5331) :=
  greatest (by constructor <;> norm_num) qutrit_root

end
end Cloning.ReuseValue
