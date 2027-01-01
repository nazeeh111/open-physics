import Cloning.Cubic
import Cloning.SupportWeights

/-!
# Weighted comparison for the three-cycle decoder

The two mixed questions have scalar prices `s₀,s₁`. Each side of the
decoder supplies three active lengths and the length in the remaining
slot. We prove the six-edge identity, strict positivity on the remaining
slot, and a bound for the full weighted sum of four accepted vectors.
The local estimates on the decoder columns are explicit hypotheses
(`Side`). `from_columns` derives the comparison from the slot expansions
and contractions. Their construction from the physical gates is in the
paper. The lower comparison takes the six-column inner products as inputs.

All vector inequalities are on the underlying real inner product space.
-/

namespace Cloning.WeightedCycle
noncomputable section
open scoped RealInnerProductSpace

/-- Positive parameters in the two mixed rows. The total endpoint
coefficient is `u`, and `h` is the ratio of the strong amplitudes. -/
structure Balance (s₀ s₁ h u : ℝ) : Prop where
  first : 0 < s₀
  second : 0 < s₁
  ratio : 0 < h
  total : 0 < u
  row₀ : s₀ = 2/s₁ + h + u*(1+h)
  row₁ : s₁ = 2/s₀ + 1/h + u*(1+1/h)

variable {s₀ s₁ h u : ℝ}

/-- The product exceeds four strictly even for unequal weights. -/
theorem Balance.product (p : Balance s₀ s₁ h u) : 4 < s₀*s₁ := by
  have hp := p.first
  have hq := p.second
  have hh := p.ratio
  have hu := p.total
  have l : h < s₀-2/s₁ := by
    linarith only [p.row₀, show 0 < u*(1+h) by positivity]
  have r : 1/h < s₁-2/s₀ := by
    linarith only [p.row₁, show 0 < u*(1+1/h) by positivity]
  have htwo : 2 < s₀*s₁ := by
    apply (div_lt_iff₀ hq).mp
    linarith only [l, hh]
  have prod : 1 < (s₀-2/s₁)*(s₁-2/s₀) := by
    calc
      1 = h*(1/h) := by field_simp
      _ < _ := lt_trans (mul_lt_mul_of_pos_right l (by positivity : 0 < 1/h))
        (mul_lt_mul_of_pos_left r (hh.trans l))
  have factor :
      (s₀*s₁-1)*(s₀*s₁-4) =
        s₀*s₁*((s₀-2/s₁)*(s₁-2/s₀)-1) := by
    field_simp
    ring
  have pos : 0 < (s₀*s₁-1)*(s₀*s₁-4) := by
    rw [factor]
    exact mul_pos (by positivity) (sub_pos.mpr prod)
  exact sub_pos.mp (pos_of_mul_pos_right pos (by linarith only [htwo]))

section Edges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic error on a directed edge with positive ratio `r`. -/
def edge (r : ℝ) (x y : E) : ℝ :=
  r*‖x‖^2 + (1/r)*‖y‖^2 - 2*⟪x, y⟫

theorem edge_identity {r : ℝ} (hr : 0 < r) (x y : E) :
    r * edge r x y = ‖r • x - y‖^2 := by
  rw [edge, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    real_inner_smul_left]
  field_simp
  ring

theorem edge_nonneg {r : ℝ} (hr : 0 < r) (x y : E) : 0 ≤ edge r x y := by
  apply nonneg_of_mul_nonneg_right _ hr
  rw [edge_identity hr]
  exact sq_nonneg _

theorem edge_zero {r : ℝ} (hr : 0 < r) (x y : E) :
    edge r x y = 0 ↔ r • x = y := by
  rw [← mul_eq_zero_iff_right hr.ne', mul_comm, edge_identity hr]
  simp [sub_eq_zero]

/-- The two settings interact at each ordered pair of distinct slots. -/
def links (x y : Fin 3 → E) : ℝ :=
  ⟪x 0, y 1⟫ + ⟪x 1, y 0⟫ + ⟪x 0, y 2⟫ +
  ⟪x 1, y 2⟫ + ⟪x 2, y 0⟫ + ⟪x 2, y 1⟫

def strong (x : Fin 3 → E) : ℝ := ‖x 0‖^2 + ‖x 1‖^2

def active (s₀ s₁ h u : ℝ) (x y : Fin 3 → E) : ℝ :=
  (s₀-u*(1+h))*strong x + s₀*‖x 2‖^2 +
  (s₁-u*(1+1/h))*strong y + s₁*‖y 2‖^2 - 2*links x y

theorem active_identity (p : Balance s₀ s₁ h u) (x y : Fin 3 → E) :
    active s₀ s₁ h u x y =
      edge h (x 0) (y 1) + edge h (x 1) (y 0) +
      edge (2/s₁) (x 0) (y 2) + edge (2/s₁) (x 1) (y 2) +
      edge (s₀/2) (x 2) (y 0) + edge (s₀/2) (x 2) (y 1) := by
  have hq := p.second
  have d₀ : s₀-u*(1+h) = h+2/s₁ := by linarith only [p.row₀]
  have d₁ : s₁-u*(1+1/h) = 1/h+2/s₀ := by linarith only [p.row₁]
  have r₀ : 1/(2/s₁) = s₁/2 := by field_simp
  have r₁ : 1/(s₀/2) = 2/s₀ := by simp [div_eq_mul_inv, mul_comm]
  simp only [active, d₀, d₁, strong, links, edge, r₀, r₁]
  ring

theorem active_nonneg (p : Balance s₀ s₁ h u) (x y : Fin 3 → E) :
    0 ≤ active s₀ s₁ h u x y := by
  have hp := p.first
  have hq := p.second
  have hh := p.ratio
  rw [active_identity p]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (edge_nonneg hh _ _) (edge_nonneg hh _ _)) (edge_nonneg (by positivity) _ _))
    (edge_nonneg (by positivity) _ _)) (edge_nonneg (by positivity) _ _))
    (edge_nonneg (by positivity) _ _)

/-- Equality forces the same vector at all vertices, up to the
explicit positive amplitudes of the decoder. -/
theorem active_zero (p : Balance s₀ s₁ h u) (x y : Fin 3 → E) :
    active s₀ s₁ h u x y = 0 ↔
      x 1 = x 0 ∧ x 2 = (2*h/s₀) • x 0 ∧
      y 0 = h • x 0 ∧ y 1 = h • x 0 ∧ y 2 = (2/s₁) • x 0 := by
  have hp := p.first
  have hq := p.second
  have hh := p.ratio
  have h₀ : 0 < 2/s₁ := by positivity
  have h₁ : 0 < s₀/2 := by positivity
  have ident : s₀/2 * (2*h/s₀) = h := by field_simp; ring
  rw [active_identity p]
  constructor
  · intro z
    have e₀ := edge_nonneg hh (x 0) (y 1)
    have e₁ := edge_nonneg hh (x 1) (y 0)
    have e₂ := edge_nonneg h₀ (x 0) (y 2)
    have e₃ := edge_nonneg h₀ (x 1) (y 2)
    have e₄ := edge_nonneg h₁ (x 2) (y 0)
    have e₅ := edge_nonneg h₁ (x 2) (y 1)
    have v₀ := (edge_zero hh (x 0) (y 1)).mp (by linarith)
    have v₁ := (edge_zero hh (x 1) (y 0)).mp (by linarith)
    have v₂ := (edge_zero h₀ (x 0) (y 2)).mp (by linarith)
    have v₃ := (edge_zero h₀ (x 1) (y 2)).mp (by linarith)
    have v₄ := (edge_zero h₁ (x 2) (y 0)).mp (by linarith)
    have same : x 1 = x 0 :=
      (smul_right_injective E h₀.ne') (v₃.trans v₂.symm)
    rw [same] at v₁
    refine ⟨same, ?_, v₁.symm, v₀.symm, v₂.symm⟩
    apply smul_right_injective E h₁.ne'
    change (s₀/2) • x 2 = (s₀/2) • ((2*h/s₀) • x 0)
    rw [smul_smul, ident, v₄, v₁]
  · rintro ⟨a, b, c, d, e⟩
    rw [a, b, c, d, e]
    have r : ∀ (k : ℝ), 0 < k → edge k (x 0) (k • x 0) = 0 :=
      fun k hk => (edge_zero hk _ _).mpr rfl
    have s : edge (s₀/2) ((2*h/s₀) • x 0) (h • x 0) = 0 := by
      apply (edge_zero h₁ _ _).mpr
      rw [smul_smul, ident]
    rw [r _ hh, r _ h₀, s]
    ring

end Edges

/-- Convert the two-by-two determinant equation into the two mixed rows.
The positivity test selects the larger eigenvalue. -/
theorem of_determinant (hp : 0 < s₀) (hq : 0 < s₁) (hu : 0 < u)
    (hd : 0 < s₀-u-2/s₁)
    (det : (s₀-u-2/s₁)*(s₁-u-2/s₀) = (1+u)^2) :
    Balance s₀ s₁ ((s₀-u-2/s₁)/(1+u)) u := by
  let h := (s₀-u-2/s₁)/(1+u)
  have hh : 0 < h := by unfold h; positivity
  have hd₀ : h*(1+u) = s₀-u-2/s₁ := div_mul_cancel₀ _ (by positivity)
  have hd₁ : h*(s₁-u-2/s₀) = 1+u := by
    apply mul_right_cancel₀ (show 1+u ≠ 0 by positivity)
    rw [mul_right_comm, hd₀, det, pow_two]
  change Balance s₀ s₁ h u
  refine ⟨hp,hq,hh,hu,by linarith only [hd₀],?_⟩
  have other : s₁-u-2/s₀ = (1+u)/h := (eq_div_iff hh.ne').mpr ((mul_comm _ _).trans hd₁)
  rw [add_div] at other
  simp only [div_eq_mul_inv] at other ⊢
  linarith only [other]

section LastSlot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fourth slot has a strictly smaller endpoint allowance. -/
def lastSlot (s₀ s₁ h u : ℝ) (x y : E) : ℝ :=
  (s₀-u*(1+h)/2)*‖x‖^2 + (s₁-u*(1+1/h)/2)*‖y‖^2 - 4*⟪x, y⟫

/-- A rational replacement for the square-root product test. -/
theorem last_coeff (p : Balance s₀ s₁ h u) :
    0 < (s₁+2/s₀) - 3*(1/((s₀+2/s₁)/3)) := by
  have hp := p.first
  have hq := p.second
  have ht := p.product
  have hprod : 9 < (s₀+2/s₁)*(s₁+2/s₀) := by
    have identity :
        s₀*s₁*((s₀+2/s₁)*(s₁+2/s₀)-9) = (s₀*s₁-1)*(s₀*s₁-4) := by
      field_simp
      ring
    have pos : 0 < s₀*s₁*((s₀+2/s₁)*(s₁+2/s₀)-9) := by
      rw [identity]
      exact mul_pos (by linarith only [ht]) (sub_pos.mpr ht)
    exact sub_pos.mp (pos_of_mul_pos_right pos (by positivity))
  apply sub_pos.mpr
  have ha : 0 < s₀+2/s₁ := by positivity
  rw [show 3*(1/((s₀+2/s₁)/3)) = 9/(s₀+2/s₁) by field_simp; ring]
  exact (div_lt_iff₀ ha).mpr (by rwa [mul_comm] at hprod)

theorem last_identity (p : Balance s₀ s₁ h u) (x y : E) :
    2 * lastSlot s₀ s₁ h u x y =
      edge h x y + 3 * edge ((s₀+2/s₁)/3) x y +
      ((s₁+2/s₀) - 3*(1/((s₀+2/s₁)/3)))*‖y‖^2 := by
  unfold lastSlot edge
  linarith only [congrArg (fun t : ℝ => t*‖x‖^2) p.row₀,
    congrArg (fun t : ℝ => t*‖y‖^2) p.row₁]

theorem last_nonneg (p : Balance s₀ s₁ h u) (x y : E) :
    0 ≤ lastSlot s₀ s₁ h u x y := by
  have hp := p.first
  have hq := p.second
  have k : 0 < (s₀+2/s₁)/3 := by positivity
  linarith only [last_identity p x y, edge_nonneg p.ratio x y, edge_nonneg k x y,
    mul_nonneg (last_coeff p).le (sq_nonneg ‖y‖)]

theorem last_zero (p : Balance s₀ s₁ h u) (x y : E) :
    lastSlot s₀ s₁ h u x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro z
    have hp := p.first
    have hq := p.second
    have k : 0 < (s₀+2/s₁)/3 := by positivity
    have last := last_identity p x y
    have e := edge_nonneg p.ratio x y
    have f := edge_nonneg k x y
    have hy : ‖y‖^2 ≤ 0 := by
      by_contra! hn
      linarith only [z, last, e, f, mul_pos (last_coeff p) hn]
    have zero : y = 0 := by
      have t := le_antisymm hy (sq_nonneg ‖y‖)
      simpa using t
    have he : edge h x y = 0 := by
      linarith only [z, last, e, f, mul_nonneg (last_coeff p).le (sq_nonneg ‖y‖)]
    have hx := ((edge_zero p.ratio _ _).mp he).trans zero
    exact ⟨(smul_eq_zero.mp hx).resolve_left p.ratio.ne', zero⟩
  · rintro ⟨rfl,rfl⟩
    simp [lastSlot]

end LastSlot

section OnePlayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X Y C M N : ℝ}

/-- Data on one player. `X,Y` are the full squared norms of the mixed
vectors and `C` their scaled overlap. `M,N` are the squared norms of
the two maps to this player's endpoint. The four slots can be
represented by lengths (take `E = ℝ`) or by vectors. -/
structure Side (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y C M N : ℝ) where
  x : Fin 3 → E
  y : Fin 3 → E
  x₃ : E
  y₃ : E
  mass₀ : X = strong x + ‖x 2‖^2 + ‖x₃‖^2
  mass₁ : Y = strong y + ‖y 2‖^2 + ‖y₃‖^2
  estimate₀ : M ≤ 4*strong x + 2*‖x₃‖^2
  estimate₁ : N ≤ 4*strong y + 2*‖y₃‖^2
  overlap : C ≤ links x y + 2*⟪x₃, y₃⟫

/-- The one-player comparison keeps both nonnegative remainders. -/
theorem Side.remainder (d : Side E X Y C M N) (p : Balance s₀ s₁ h u) :
    active s₀ s₁ h u d.x d.y + lastSlot s₀ s₁ h u d.x₃ d.y₃ ≤
    s₀*X + s₁*Y - (2*C + u/4*((1+h)*M + (1+1/h)*N)) := by
  have hh := p.ratio
  have hu := p.total
  unfold active lastSlot
  linarith only [d.overlap, congrArg (fun z : ℝ => s₀*z) d.mass₀,
    congrArg (fun z : ℝ => s₁*z) d.mass₁,
    mul_le_mul_of_nonneg_left d.estimate₀ (show 0 ≤ u*(1+h) by positivity),
    mul_le_mul_of_nonneg_left d.estimate₁ (show 0 ≤ u*(1+1/h) by positivity)]

theorem Side.bound (d : Side E X Y C M N) (p : Balance s₀ s₁ h u) :
    2*C + u/4*((1+h)*M + (1+1/h)*N) ≤ s₀*X + s₁*Y := by
  exact sub_nonneg.mp ((add_nonneg (active_nonneg p _ _) (last_nonneg p _ _)).trans
    (d.remainder p))

theorem Side.equality (d : Side E X Y C M N) (p : Balance s₀ s₁ h u)
    (attain : 2*C + u/4*((1+h)*M + (1+1/h)*N) = s₀*X + s₁*Y) :
    (d.x₃ = 0 ∧ d.y₃ = 0) ∧
    (d.x 1 = d.x 0 ∧ d.x 2 = (2*h/s₀) • d.x 0 ∧
     d.y 0 = h • d.x 0 ∧ d.y 1 = h • d.x 0 ∧ d.y 2 = (2/s₁) • d.x 0) := by
  have le := d.remainder p
  rw [attain, sub_self] at le
  have both := le_antisymm le
    (add_nonneg (active_nonneg p _ _) (last_nonneg p _ _))
  have split := (add_eq_zero_iff_of_nonneg
    (active_nonneg p d.x d.y) (last_nonneg p d.x₃ d.y₃)).mp both
  exact ⟨(last_zero p _ _).mp split.2, (active_zero p _ _).mp split.1⟩

end OnePlayer

section Columns

variable {E F J : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F]
variable [NormedAddCommGroup J] [InnerProductSpace ℝ J]

/-- A contraction on one active edge. -/
theorem column_le (T : F → E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (x : E) (y : F) :
    ⟪x,T y⟫ ≤ ‖x‖ * ‖y‖ := by
  exact (le_trans (le_abs_self _) (abs_real_inner_le_norm x (T y))).trans
    (mul_le_mul_of_nonneg_left (hT y) (norm_nonneg _))

omit [InnerProductSpace ℝ E] in
/-- The last-slot contribution uses two stacks. Unitary row and
column sums give their squared norms with a factor two. -/
theorem stack_bound (x : E) (y : F) (U V : J)
    (hu : ‖U‖^2 = 2*‖x‖^2) (hv : ‖V‖^2 = 2*‖y‖^2) :
    ⟪U,V⟫ ≤ 2 * (‖x‖ * ‖y‖) := by
  have hn : (‖U‖*‖V‖)^2 = (2*(‖x‖*‖y‖))^2 := by
    rw [mul_pow, hu, hv]
    ring
  have le : ‖U‖*‖V‖ ≤ 2*(‖x‖*‖y‖) := by
    nlinarith only [hn, show 0 ≤ 2*(‖x‖*‖y‖) by positivity]
  exact (le_trans (le_abs_self _) (abs_real_inner_le_norm U V)).trans le

omit [InnerProductSpace ℝ E] in
/-- The two coefficients on the remaining slot are individual blocks
of a unitary. The full first two slots have coefficient two. -/
theorem slot_price {M : ℝ} (x : Fin 3 → E) (z : E) (v w : F)
    (cost : M = 4*(‖x 0‖^2+‖x 1‖^2) + ‖v‖^2 + ‖w‖^2)
    (hv : ‖v‖ ≤ ‖z‖) (hw : ‖w‖ ≤ ‖z‖) :
    M ≤ 4*(‖x 0‖^2+‖x 1‖^2) + 2*‖z‖^2 := by
  linarith only [cost, pow_le_pow_left₀ (norm_nonneg _) hv 2,
    pow_le_pow_left₀ (norm_nonneg _) hw 2]

/-- Pass from actual cyclic shifts and two opposite-side contractions
to the length comparison. The fourth-slot vectors U,V encode the two
stacks in the row-column estimate. -/
def from_columns {X Y C M N : ℝ} (x : Fin 3 → E) (y : Fin 3 → F)
    (x₃ : E) (y₃ : F) (U V : J) (T₀ T₁ : F → E)
    (m₀ : X = ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 + ‖x₃‖^2)
    (m₁ : Y = ‖y 0‖^2 + ‖y 1‖^2 + ‖y 2‖^2 + ‖y₃‖^2)
    (p₀ : M ≤ 4*(‖x 0‖^2+‖x 1‖^2) + 2*‖x₃‖^2)
    (p₁ : N ≤ 4*(‖y 0‖^2+‖y 1‖^2) + 2*‖y₃‖^2)
    (t₀ : ∀ w, ‖T₀ w‖ ≤ ‖w‖) (t₁ : ∀ w, ‖T₁ w‖ ≤ ‖w‖)
    (hu : ‖U‖^2 = 2*‖x₃‖^2) (hv : ‖V‖^2 = 2*‖y₃‖^2)
    (expansion : C =
      ⟪x 0,T₀ (y 1)⟫ + ⟪x 1,T₀ (y 2)⟫ + ⟪x 2,T₀ (y 0)⟫ +
      ⟪x 0,T₁ (y 2)⟫ + ⟪x 1,T₁ (y 0)⟫ + ⟪x 2,T₁ (y 1)⟫ + ⟪U,V⟫) :
    Side ℝ X Y C M N where
  x k := ‖x k‖
  y k := ‖y k‖
  x₃ := ‖x₃‖
  y₃ := ‖y₃‖
  mass₀ := by simpa only [strong, Real.norm_eq_abs, sq_abs] using m₀
  mass₁ := by simpa only [strong, Real.norm_eq_abs, sq_abs] using m₁
  estimate₀ := by simpa only [strong, Real.norm_eq_abs, sq_abs] using p₀
  estimate₁ := by simpa only [strong, Real.norm_eq_abs, sq_abs] using p₁
  overlap := by
    simp [links, RCLike.inner_apply]
    linarith only [expansion, stack_bound x₃ y₃ U V hu hv,
      column_le T₀ t₀ (x 0) (y 1), column_le T₀ t₀ (x 1) (y 2),
      column_le T₀ t₀ (x 2) (y 0), column_le T₁ t₁ (x 0) (y 2),
      column_le T₁ t₁ (x 1) (y 0), column_le T₁ t₁ (x 2) (y 1)]

end Columns

section Endpoints

variable {E F G : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {a b eA eB X Y C : ℝ}

/-- Row sums of four times the inverse of the two-by-two endpoint block.
The equations avoid inverting an operator on the ambient space. -/
structure Prices (eA eB a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  rowA : eA*a = 4+b
  rowB : eB*b = 4+a

theorem explicit_prices {eA eB : ℝ} (ha : 0 < eA) (hb : 0 < eB)
    (det : 1 < eA*eB) :
    Prices eA eB (4*(eB+1)/(eA*eB-1)) (4*(eA+1)/(eA*eB-1)) := by
  have hd := sub_pos.mpr det
  exact ⟨by positivity, by positivity, by field_simp; ring, by field_simp; ring⟩

/-- Completing the square at the two endpoints costs three edges. -/
theorem Prices.endpoint (p : Prices eA eB a b) (l r z w : E) :
    2*(⟪l,r⟫ + ⟪l,z⟫ + ⟪r,w⟫) ≤
    eA*‖l‖^2 + eB*‖r‖^2 + a/4*‖z‖^2 + b/4*‖w‖^2 := by
  have ha := p.left
  have hb := p.right
  have lz := edge_nonneg (show 0 < 4/a by positivity) l z
  have rw₀ := edge_nonneg (show 0 < 4/b by positivity) r w
  have lr := edge_nonneg (show 0 < b/a by positivity) l r
  have ea : eA = 4/a+b/a := by
    rw [← add_div]
    exact (eq_div_iff ha.ne').mpr p.rowA
  have eb : eB = 4/b+a/b := by
    rw [← add_div]
    exact (eq_div_iff hb.ne').mpr p.rowB
  rw [ea, eb]
  simp only [edge, one_div, inv_div] at lz rw₀ lr
  linarith only [lz, rw₀, lr]

def allowance (h : ℝ) (x y : E) : ℝ :=
  (1+h)*‖x‖^2 + (1+1/h)*‖y‖^2

theorem allowance_bound (hh : 0 < h) (x y : E) :
    ‖x+y‖^2 ≤ allowance h x y := by
  have le := edge_nonneg hh x y
  unfold edge at le
  rw [norm_add_sq_real, allowance]
  linarith only [le]

/-- Combine the two one-player estimates with their proper weights. -/
theorem combine {A B T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (left : C + (a+b)/4*A ≤ T) (right : C + (a+b)/4*B ≤ T) :
    C + a/4*A + b/4*B ≤ T := by
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_left left ha.le,
    mul_le_mul_of_nonneg_left right hb.le]

/-- Full Gram comparison after the two slot estimates. The components
A₀ and A₁ point to Alice's endpoint, B₀ and B₁ to Bob's. -/
theorem gram (prices : Prices eA eB a b) (p : Balance s₀ s₁ h (a+b))
    (l r A₀ A₁ B₀ B₁ : E)
    (alice : Side F X Y C (‖A₀‖^2) (‖A₁‖^2))
    (bob : Side G X Y C (‖B₀‖^2) (‖B₁‖^2)) :
    2*(⟪l,r⟫ + ⟪l,A₀+A₁⟫ + ⟪r,B₀+B₁⟫ + C) ≤
      eA*‖l‖^2 + eB*‖r‖^2 + s₀*X + s₁*Y := by
  have ma : 2*C + (a+b)/4*allowance h A₀ A₁ ≤ s₀*X + s₁*Y := alice.bound p
  have mb : 2*C + (a+b)/4*allowance h B₀ B₁ ≤ s₀*X + s₁*Y := bob.bound p
  have ca := mul_le_mul_of_nonneg_left (allowance_bound p.ratio A₀ A₁)
    (show 0 ≤ a/4 by exact div_nonneg prices.left.le (by norm_num))
  have cb := mul_le_mul_of_nonneg_left (allowance_bound p.ratio B₀ B₁)
    (show 0 ≤ b/4 by exact div_nonneg prices.right.le (by norm_num))
  linarith only [prices.endpoint l r (A₀+A₁) (B₀+B₁), ca, cb,
    combine prices.left prices.right ma mb]

end Endpoints

section Score

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Factorization of the four weighted accepted columns. The physical
columns are `l,r,x,y` and the corresponding free endpoint vectors
are `left,right`. The factor four is the inverse squared Bell
normalization. No game optimum is assumed in this definition. -/
structure Decoder (E F G : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (l r x y : H) where
  left : E
  right : E
  A₀ : E
  A₁ : E
  B₀ : E
  B₁ : E
  sizeA : ‖left‖^2 = ‖l‖^2
  sizeB : ‖right‖^2 = ‖r‖^2
  ends : ⟪left,right⟫ = 4*⟪l,r⟫
  linkA : ⟪left,A₀+A₁⟫ = 4*⟪l,x+y⟫
  linkB : ⟪right,B₀+B₁⟫ = 4*⟪r,x+y⟫
  alice : Side F (‖x‖^2) (‖y‖^2) (4*⟪x,y⟫) (‖A₀‖^2) (‖A₁‖^2)
  bob : Side G (‖x‖^2) (‖y‖^2) (4*⟪x,y⟫) (‖B₀‖^2) (‖B₁‖^2)

variable {E F G : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {a b eA eB : ℝ} {l r x y : H}

/-- Bound the squared norm of the sum of four accepted columns. -/
theorem Decoder.four (d : Decoder E F G l r x y)
    (ep : Prices eA eB a b) (p : Balance s₀ s₁ h (a+b)) :
    4*‖l+r+(x+y)‖^2 ≤ (eA+4)*‖l‖^2 + (eB+4)*‖r‖^2 +
      (s₀+4)*‖x‖^2 + (s₁+4)*‖y‖^2 := by
  have le := gram ep p d.left d.right d.A₀ d.A₁ d.B₀ d.B₁ d.alice d.bob
  rw [d.sizeA, d.sizeB, d.ends, d.linkA, d.linkB] at le
  rw [norm_add_sq_real, norm_add_sq_real l r, norm_add_sq_real x y, inner_add_left]
  linarith only [le]

/-- For a unit input state, each accepted column has the form
`v = p • P ψ` for the question probability `p` and the test projection
`P`. Then its contribution equals both sides of the corresponding
hypothesis below. -/
theorem Decoder.score (d : Decoder E F G l r x y)
    {pA pB q₀ q₁ w : ℝ} (hw : 0 < w)
    (ep : Prices (4*w/pA-4) (4*w/pB-4) a b)
    (p : Balance (4*w/q₀-4) (4*w/q₁-4) h (a+b))
    (ψ : H) (unit : ‖ψ‖ = 1)
    (hl : ⟪ψ,l⟫ = ‖l‖^2/pA) (hr : ⟪ψ,r⟫ = ‖r‖^2/pB)
    (hx : ⟪ψ,x⟫ = ‖x‖^2/q₀) (hy : ⟪ψ,y⟫ = ‖y‖^2/q₁) :
    ⟪ψ,l⟫ + ⟪ψ,r⟫ + ⟪ψ,x⟫ + ⟪ψ,y⟫ ≤ w := by
  have le := d.four ep p
  have c := sq_nonneg ‖w • ψ - (l+r+(x+y))‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hw, unit,
    real_inner_smul_left, inner_add_right, inner_add_right, inner_add_right] at c
  apply le_of_mul_le_mul_left _ hw
  rw [hl, hr, hx, hy]
  rw [hl, hr, hx, hy] at c
  simp only [div_eq_mul_inv] at le c ⊢
  linarith only [le, c]

end Score

section Lower

variable {eA eB a b : ℝ}

/-- The four amplitudes besides the fixed strong entries 1 and h. -/
structure Ray (eA eB s₀ s₁ h l r z t : ℝ) : Prop where
  rowA : eA*l = r+2*(1+h)
  rowB : eB*r = l+2*(1+h)
  strong₀ : s₀ = 2*(l+r)+h+t
  strong₁ : s₁*h = 2*(l+r)+1+z
  weak₀ : s₀*z = 2*h
  weak₁ : s₁*t = 2

/-- Explicit solution of the six compressed rows. The strong entries
belong to slots zero and one, and the weak entries to slot two. -/
theorem ray (ep : Prices eA eB a b) (p : Balance s₀ s₁ h (a+b)) :
    Ray eA eB s₀ s₁ h (a*(1+h)/2) (b*(1+h)/2) (2*h/s₀) (2/s₁) := by
  have hp := p.first
  have hq := p.second
  have hh := p.ratio
  constructor
  · linarith only [congrArg (fun t : ℝ => t*(1+h)) ep.rowA]
  · linarith only [congrArg (fun t : ℝ => t*(1+h)) ep.rowB]
  · linarith only [p.row₀]
  · calc
      s₁*h = (2/s₀ + 1/h + (a+b)*(1+1/h))*h := by rw [← p.row₁]
      _ = _ := by field_simp; ring
  · field_simp
  · field_simp

/-- Vanishing of the compressed Gram slack on the six-column ray. -/
theorem Ray.zero {l r z t : ℝ} (v : Ray eA eB s₀ s₁ h l r z t) :
    eA*(2*l^2) + eB*(2*r^2) + s₀*(2+z^2) + s₁*(2*h^2+t^2) =
      2*(2*l*r + 4*(l+r)*(1+h) + 2*(h+t+z*h)) := by
  linarith only [congrArg (fun k : ℝ => k*l) v.rowA,
    congrArg (fun k : ℝ => k*r) v.rowB, v.strong₀,
    congrArg (fun k : ℝ => k*h) v.strong₁,
    congrArg (fun k : ℝ => k*z) v.weak₀,
    congrArg (fun k : ℝ => k*t) v.weak₁]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The norm and overlap identities of the six columns give the desired
quotient on their sum. These identities are the data needed from the gates. -/
theorem Ray.quotient {l r z t : ℝ} (v : Ray eA eB s₀ s₁ h l r z t)
    (L R X Y : H) (nl : ‖L‖^2 = 2*l^2) (nr : ‖R‖^2 = 2*r^2)
    (nx : ‖X‖^2 = 2+z^2) (ny : ‖Y‖^2 = 2*h^2+t^2)
    (lr : 4*⟪L,R⟫ = 2*l*r)
    (mix : 4*⟪L+R,X+Y⟫ = 4*(l+r)*(1+h))
    (xy : 4*⟪X,Y⟫ = 2*(h+t+z*h)) :
    4*‖L+R+(X+Y)‖^2 =
      (eA+4)*‖L‖^2 + (eB+4)*‖R‖^2 + (s₀+4)*‖X‖^2 + (s₁+4)*‖Y‖^2 := by
  rw [norm_add_sq_real, norm_add_sq_real L R, norm_add_sq_real X Y, nl, nr, nx, ny]
  linarith only [lr, mix, xy, v.zero]

/-- One projection estimate. Take `P` to be the projection of the
unnormalized input `S` onto a test's acceptance space and `U` to be any
vector in that space. -/
theorem test_lower {p : ℝ} (hp : 0 < p) (w : ℝ) (S P U : H)
    (keep : ⟪P,U⟫ = ⟪S,U⟫) :
    2*w*⟪S,U⟫ - w^2*(‖U‖^2/p) ≤ p*‖P‖^2 := by
  have bound := edge_nonneg hp P (w • U)
  rw [edge, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, keep] at bound
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

/-- A matching quotient produces a score at least w on the normalized
sum of accepted columns. The output inequality is multiplied by the
squared norm of the sum so that no square roots are needed. -/
theorem score_lower {pA pB q₀ q₁ : ℝ}
    (hA : 0 < pA) (hB : 0 < pB) (h₀ : 0 < q₀) (h₁ : 0 < q₁)
    (w : ℝ) (S L R X Y PL PR PX PY : H)
    (sum : L+R+(X+Y) = S)
    (keepL : ⟪PL,L⟫ = ⟪S,L⟫) (keepR : ⟪PR,R⟫ = ⟪S,R⟫)
    (keepX : ⟪PX,X⟫ = ⟪S,X⟫) (keepY : ⟪PY,Y⟫ = ⟪S,Y⟫)
    (quot : 4*‖S‖^2 = ((4*w/pA-4)+4)*‖L‖^2 + ((4*w/pB-4)+4)*‖R‖^2 +
      ((4*w/q₀-4)+4)*‖X‖^2 + ((4*w/q₁-4)+4)*‖Y‖^2) :
    w*‖S‖^2 ≤ pA*‖PL‖^2 + pB*‖PR‖^2 + q₀*‖PX‖^2 + q₁*‖PY‖^2 := by
  have hs : ⟪S,L⟫ + ⟪S,R⟫ + (⟪S,X⟫ + ⟪S,Y⟫) = ‖S‖^2 := by
    simp only [← inner_add_right, sum, real_inner_self_eq_norm_sq]
  have le := add_le_add (add_le_add (test_lower hA w S PL L keepL)
    (test_lower hB w S PR R keepR)) (add_le_add (test_lower h₀ w S PX X keepX)
    (test_lower h₁ w S PY Y keepY))
  simp only [div_eq_mul_inv] at le quot
  linarith only [congrArg (fun z : ℝ => w*z) quot,
    congrArg (fun z : ℝ => w*z) hs, le]

end Lower

/-- The positive symmetric interval. Both endpoint prices use the
same coefficient. -/
theorem paired {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let γ := (2/t-1-t)/4
    Prices (1+4/γ) (1+4/γ) γ γ ∧ Balance (2/t) (2/t) 1 (γ+γ) := by
  let γ := (2/t-1-t)/4
  have hg : 0 < γ := by
    have h₂ : 2 < 2/t := (lt_div_iff₀ ht).mpr (by linarith only [ht'])
    unfold γ
    linarith only [h₂, ht']
  have eq : (1+4/γ)*γ = 4+γ := by field_simp; ring
  have hp : 0 < 2/t := by positivity
  have bal : 2/t = 2/(2/t)+1+(γ+γ)*(1+1) := by
    have inv : 2/(2/t) = t := by field_simp
    rw [inv]
    unfold γ
    ring
  refine ⟨⟨hg, hg, eq, eq⟩, hp, hp, by norm_num, add_pos hg hg, bal, ?_⟩
  simpa only [div_one] using bal

/-- At the largest cubic root, the endpoint and mixed prices coincide. -/
theorem cubic {s : ℝ} (p : Cloning.Root s) :
    let γ := 4/(s-1)
    Prices s s γ γ ∧ Balance s s 1 (γ+γ) := by
  let γ := 4/(s-1)
  have hs : 0 < s := by linarith only [p.lo]
  have hs' : 0 < s-1 := by linarith only [p.lo]
  have hg : 0 < γ := by unfold γ; positivity
  have eq : s*γ = 4+γ := by
    unfold γ
    field_simp
    ring
  have bal : s = 2/s+1+(γ+γ)*(1+1) := by
    have z := p.zero
    unfold Cloning.poly at z
    unfold γ
    field_simp
    linarith only [z]
  refine ⟨⟨hg, hg, eq, eq⟩, hs, hs, by norm_num, add_pos hg hg, bal, ?_⟩
  simpa only [div_one] using bal

section Tests

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Idempotence and symmetry of an acceptance projection give the
inner product identity required at its accepted column. -/
theorem projection (P : H →ₗ[ℝ] H) (fixed : ∀ x, P (P x) = P x)
    (symm : ∀ x y, ⟪x,P y⟫ = ⟪P x,y⟫) (ψ : H) : ⟪ψ,P ψ⟫ = ‖P ψ‖^2 := by
  have eq := symm ψ (P ψ)
  rw [fixed, real_inner_self_eq_norm_sq] at eq
  exact eq

theorem accepted {p : ℝ} (hp : 0 < p) {ψ L : H} (hl : ⟪ψ,L⟫ = ‖L‖^2) :
    ⟪ψ,p • L⟫ = ‖p • L‖^2/p := by
  rw [real_inner_smul_right, hl, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  field_simp
  ring

/-- Given the decomposition of the scaled columns of the four
projections on the input state, bound its winning probability. -/
theorem tests {w pA pB q₀ q₁ a b : ℝ} (hw : 0 < w)
    (hA : 0 < pA) (hB : 0 < pB) (h₀ : 0 < q₀) (h₁ : 0 < q₁)
    (ep : Prices (4*w/pA-4) (4*w/pB-4) a b)
    (p : Balance (4*w/q₀-4) (4*w/q₁-4) h (a+b))
    (ψ L R X Y : H) (unit : ‖ψ‖ = 1)
    (hL : ⟪ψ,L⟫ = ‖L‖^2) (hR : ⟪ψ,R⟫ = ‖R‖^2)
    (hX : ⟪ψ,X⟫ = ‖X‖^2) (hY : ⟪ψ,Y⟫ = ‖Y‖^2)
    (data : Decoder E F G (pA • L) (pB • R) (q₀ • X) (q₁ • Y)) :
    pA*‖L‖^2 + pB*‖R‖^2 + q₀*‖X‖^2 + q₁*‖Y‖^2 ≤ w := by
  have le := data.score hw ep p ψ unit (accepted hA hL) (accepted hB hR)
    (accepted h₀ hX) (accepted h₁ hY)
  simpa only [real_inner_smul_right, hL, hR, hX, hY] using le

/-- The uniform score for the specified decoder data. -/
theorem uniform {s : ℝ} (root : Cloning.Root s)
    (ψ L R X Y : H) (unit : ‖ψ‖ = 1)
    (hL : ⟪ψ,L⟫ = ‖L‖^2) (hR : ⟪ψ,R⟫ = ‖R‖^2)
    (hX : ⟪ψ,X⟫ = ‖X‖^2) (hY : ⟪ψ,Y⟫ = ‖Y‖^2)
    (data : Decoder E F G ((1/4 : ℝ) • L) ((1/4 : ℝ) • R)
      ((1/4 : ℝ) • X) ((1/4 : ℝ) • Y)) :
    (‖L‖^2 + ‖R‖^2 + ‖X‖^2 + ‖Y‖^2)/4 ≤ (4+s)/16 := by
  let w := (4+s)/16
  have hw : 0 < w := by unfold w; linarith only [root.lo]
  have hp : 0 < (1/4:ℝ) := by norm_num
  have hs : 4*w/(1/4)-4 = s := by unfold w; ring
  have ep : Prices (4*w/(1/4)-4) (4*w/(1/4)-4) (4/(s-1)) (4/(s-1)) := by
    rw [hs]
    exact (cubic root).1
  have p : Balance (4*w/(1/4)-4) (4*w/(1/4)-4) 1 (4/(s-1)+4/(s-1)) := by
    rw [hs]
    exact (cubic root).2
  have le := tests hw hp hp hp hp ep p ψ L R X Y unit hL hR hX hY data
  unfold w at le
  linarith only [le]

end Tests

end
end Cloning.WeightedCycle
