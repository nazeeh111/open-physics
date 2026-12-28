import Q733.NullityMinors
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Algebraic steps in the four-outcome argument. The inputs include the
cross equations and the polynomial identities for the relevant chart.
Enumeration of graph bases and construction of the witnesses are external.
-/

namespace Q733.OutcomeFour
noncomputable section
open Complex Finset Q733.SparseMinors
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

def phase (z : ℂ) : ℂ := conj z / z

theorem phase_unit (z : ℂ) (hz : z ≠ 0) : normSq (phase z) = 1 := by
  rw [phase, normSq_div, normSq_conj, div_self]
  exact mt normSq_eq_zero.mp hz

theorem phase_times_probability (z : ℂ) (hz : z ≠ 0) :
    phase z * (normSq z : ℂ) = (conj z)^2 := by
  rw [phase, ← mul_conj]
  field_simp
  ring

theorem two_entries (u v s : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : conj u * v + s * conj v * u = 0) :
    phase u + s * phase v = 0 := by
  unfold phase
  field_simp
  linear_combination h

/-- The relative phase on a pair with zero mean permits a rotation
whose first coordinate vanishes. The variable v absorbs the axis sign. -/
theorem rotate_pair (u v : ℂ) (hv : v ≠ 0) (h : conj u * v + u * conj v = 0) :
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ (c:ℂ) * u + I * s * v = 0 := by
  have hn : conj v ≠ 0 := by simpa using hv
  have real : conj (I * u / v) = I * u / v := by
    rw [map_div₀, map_mul, conj_I]
    apply (div_eq_div_iff hn hv).2
    linear_combination -I * h
  obtain ⟨r, hr⟩ := conj_eq_iff_real.mp real
  have he : I * u = (r:ℂ)*v := (div_eq_iff hv).mp hr
  let d := Real.sqrt (1 + r^2)
  have hp : 0 < 1 + r^2 := by linarith [sq_nonneg r]
  have hd : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hs : d^2 = 1 + r^2 := Real.sq_sqrt (le_of_lt hp)
  refine ⟨1/d, r/d, ?_, ?_⟩
  · field_simp
    linarith
  · push_cast
    have hz : (d:ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp
    linear_combination -I * he + u * I_sq

theorem same_or_opposite (s : ℝ) (hs : s^2 = 1) :
    s = 1 ∨ s = -1 := by
  have h : (s-1)*(s+1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h|h
  · left; linarith
  · right; linarith

theorem split_phases (u v : ℂ) (a b : ℝ)
    (ind : u * conj v ≠ conj u * v) (h : u*a + v*b = 0) :
    a = 0 ∧ b = 0 := by
  have h' := congrArg (fun x : ℂ => conj x) h
  simp only [map_add, map_mul, conj_ofReal, map_zero] at h'
  have p : (u*conj v - conj u*v) * (a:ℂ) = 0 := by
    linear_combination conj v * h - v * h'
  have q : (u*conj v - conj u*v) * (b:ℂ) = 0 := by
    linear_combination -conj u * h + u * h'
  have x := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr ind)
  have y := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr ind)
  exact ⟨ofReal_eq_zero.mp x, ofReal_eq_zero.mp y⟩

theorem binomial_magnitude (a : ℝ) (f g h : ℂ)
    (ha : 0 < a) (hf : normSq f = 1) (hg : normSq g = 1)
    (hh : normSq h = 1) (eq : (a:ℂ)^2 * f * g + h = 0) :
    a = 1 := by
  have p := congrArg normSq (eq_neg_of_add_eq_zero_left eq)
  rw [map_mul, map_mul, map_pow, normSq_ofReal, normSq_neg, hf, hg, hh,
      mul_one, mul_one] at p
  have q : a*a = 1 := (same_or_opposite (a*a) p).resolve_right
    (by nlinarith [sq_nonneg a])
  exact (same_or_opposite a (by linarith)).resolve_right (by linarith)

theorem spin_upper (c s : ℝ) (hc : 0.049839 < c) (hs : s ≤ 3*((1-3*c)/4)) :
    s < 638/1000 := by linarith

theorem spin_conflict (s : ℝ) (upper : s < 638/1000)
    (lower : 3*(4*(1/4)^2) ≤ s) : False := by linarith

section Lift
variable {G : Type*} [AddCommGroup G]

def mark (x : Fin 4 → ℂ) (e : Fin 4 → ℕ) : ℂ := ∏ i, x i ^ e i

def grade (b : Fin 4 → G) (e : Fin 4 → ℕ) : G := ∑ i, e i • b i

def step (i j : Fin 4) : ℕ := if j = i then 1 else 0

def lifted (x : Fin 4 → ℂ) (b : Fin 4 → G) (w : G → ℂ)
    (s : G) (e : Fin 4 → ℕ) : ℂ := mark x e * w (s + grade b e)

theorem mark_ne (x : Fin 4 → ℂ) (e : Fin 4 → ℕ)
    (hx : ∀ i, x i ≠ 0) : mark x e ≠ 0 := by
  exact prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))

theorem mark_step (x : Fin 4 → ℂ) (e : Fin 4 → ℕ) (i : Fin 4) :
    mark x (e + step i) = mark x e * x i := by
  have t (j : Fin 4) : x j ^ step i j = if j = i then x j else 1 := by
    by_cases h : j = i <;> simp [step,h]
  simp only [mark, Pi.add_apply, pow_add, t, prod_mul_distrib]
  simp

theorem grade_step (b : Fin 4 → G) (e : Fin 4 → ℕ) (i : Fin 4) :
    grade b (e + step i) = grade b e + b i := by
  have t (j : Fin 4) : step i j • b j = if j = i then b j else 0 := by
    by_cases h : j = i <;> simp [step,h]
  simp only [grade, Pi.add_apply, add_smul, t, sum_add_distrib]
  simp

theorem lift_cross (x c : Fin 4 → ℂ) (b : Fin 4 → G) (w : G → ℂ)
    (s : G) (e : Fin 4 → ℕ)
    (h : ∑ i, c i * x i * w (s + grade b e + b i) = 0) :
    ∑ i, c i * lifted x b w s (e + step i) = 0 := by
  rw [← mul_zero (mark x e), ← h, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [lifted, mark_step, grade_step, ← add_assoc]
  ring

theorem lift_square (x c : Fin 4 → ℂ) (b : Fin 4 → G) (w : G → ℂ)
    (s : G) (e : Fin 4 → ℕ) (hb : ∀ i, b i + b i = 0) :
    (∑ i, c i * lifted x b w s (e + step i + step i)) =
      (∑ i, c i * (x i)^2) * lifted x b w s e := by
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [lifted, mark_step, grade_step]
  rw [add_assoc (grade b e), hb, add_zero]
  ring

theorem force_square (x c : Fin 4 → ℂ) (b : Fin 4 → G) (w : G → ℂ)
    (s : G) (e : Fin 4 → ℕ) (hb : ∀ i, b i + b i = 0)
    (hx : ∀ i, x i ≠ 0) (hw : w (s + grade b e) ≠ 0)
    (h : ∑ i, c i * lifted x b w s (e + step i + step i) = 0) :
    ∑ i, c i * (x i)^2 = 0 := by
  rw [lift_square x c b w s e hb] at h
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (mark_ne x e hx) hw)

theorem zero_coordinate (x : Fin 4 → ℂ) (b : Fin 4 → G) (w : G → ℂ)
    (s : G) (e : Fin 4 → ℕ) (hx : ∀ i, x i ≠ 0)
    (h : lifted x b w s e = 0) : w (s + grade b e) = 0 :=
  (mul_eq_zero.mp h).resolve_left (mark_ne x e hx)

end Lift

section Certificates
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- An exact integer combination of rows can isolate a polynomial
multiple of a single minor, even if the matrix has a nontrivial kernel. -/
theorem witness [DecidableEq κ] (row : ι → κ → ℂ) (coeff : ι → ℤ) (v : κ → ℂ)
    (target : κ) (p : ℂ) (hp : p ≠ 0)
    (eq : ∀ i, ∑ j, row i j * v j = 0)
    (cert : ∀ j, ∑ i, (coeff i : ℂ) * row i j = if j = target then p else 0)
    : v target = 0 := by
  have h : (∑ j, (∑ i, (coeff i : ℂ) * row i j) * v j) = 0 := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, eq, mul_zero, sum_const_zero]
  simp only [cert, ite_mul, zero_mul] at h
  have t : p * v target = 0 := by simpa using h
  exact (mul_eq_zero.mp t).resolve_left hp

omit [Fintype ι] in
theorem endpoints (R : ι → Row) (a b j : ι)
    (hab : minor (R a) (R b) ≠ 0) (hj : R j 0 ≠ 0 ∨ R j 1 ≠ 0) :
    minor (R a) (R j) ≠ 0 ∨ minor (R b) (R j) ≠ 0 := by
  by_contra! h
  obtain ⟨u,v⟩ := Q733.NullityMinors.neighbors (R a) (R b) (R j) hab h.1 h.2
  exact hj.elim (fun q => q u) (fun q => q v)

omit [Fintype ι] in
theorem no_edges (R : ι → Row) (ok : ι → ι → Prop)
    (cover : ∀ i j, minor (R i) (R j) ≠ 0 → ok i j)
    (empty : ∀ i j, ¬ ok i j) : ¬ independent R := by
  intro h
  obtain ⟨i,j,edge⟩ := nonzero_minor R h
  exact empty i j (cover i j edge)

theorem wedge_row (R : ι → Row) (c : ι → ℂ) (j : ι)
    (h : ∀ b, ∑ i, c i * R i b = 0) :
    ∑ i, c i * minor (R i) (R j) = 0 := by
  simp only [minor, mul_sub, ← mul_assoc, sum_sub_distrib, ← Finset.sum_mul, h,
    zero_mul, sub_zero]

end Certificates

/-- A pair sum decomposing into site terms gives the coefficient 5 in
the polynomial equations. Work separately in each output coordinate. -/
theorem incident (w : Fin 7 → ℂ) (W : Fin 7 → Fin 7 → ℂ)
    (total : ∑ j, w j = 0) (diag : ∀ i, W i i = 0)
    (pair : ∀ i j, i ≠ j → W i j = w i + w j) (i : Fin 7) :
    ∑ j, W i j = 5 * w i := by
  have h (j : Fin 7) : W i j = w i + w j - (if j = i then 2*w i else 0) := by
    by_cases e : j=i
    · subst j
      rw [diag, if_pos rfl]
      ring
    · rw [pair i j (Ne.symm e), if_neg e, sub_zero]
  simp only [h, sum_sub_distrib, sum_add_distrib, total, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]
  ring

theorem pair_equations (w : Fin 7 → ℂ) (W : Fin 7 → Fin 7 → ℂ)
    (total : ∑ j, w j = 0) (diag : ∀ i, W i i = 0)
    (pair : ∀ i j, i ≠ j → W i j = w i + w j)
    (i j : Fin 7) (hne : i ≠ j) :
    5 * W i j - (∑ k, W i k) - (∑ k, W j k) = 0 := by
  rw [incident w W total diag pair, incident w W total diag pair, pair i j hne]
  ring

/-- An elementary determinant rule for losing a block. -/
theorem determinant_factor {m : ℕ} (w p D : ℂ)
    (hw : w ≠ 0) (e : D = w * p ^ m) (z : D = 0) : p = 0 := by
  rw [e] at z
  by_contra hp
  exact mul_ne_zero hw (pow_ne_zero m hp) z
end
end Q733.OutcomeFour
