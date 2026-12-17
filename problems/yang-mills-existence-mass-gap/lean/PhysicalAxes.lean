import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar, matrix kernel and finite iteration arguments in
"Physical fields and Wilson observations in a selected phase".
Analytic input estimates, the choice of law and the reconstruction
are not established in this file.
-/

namespace PhysicalAxes

/-- After the marked comparison has been proved at each fixed arity,
one can remove the cost of a tilt of any fixed positive mean. -/
theorem tilt (x s v : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) (hv : 0 < v)
    (h : ∀ n : ℕ, v*x^(2*n) ≤ s^(2*n)) : x ≤ s := by
  by_contra! hc
  have hp := hs.trans_lt hc
  have hlt : (s/x)^2 < 1 := by
    have hl : s/x < 1 := (div_lt_one hp).mpr hc
    have ha := div_nonneg hs hx
    nlinarith
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hv hlt
  rw [← pow_mul, div_pow, div_lt_iff₀ (by positivity)] at hn
  exact (not_lt_of_ge (h n)) hn

theorem angular_rescaling (R s x y : ℝ) :
    (R/s)^8*(x*y) = ((R/s)^4*x)*((R/s)^4*y) := by ring

theorem error_transfer (a b A B e e' : ℝ)
    (h1 : |a-b| ≤ e) (h2 : |A-B| ≤ e') :
    |(a-A)-(b-B)| ≤ e+e' := by
  rw [show a-A-(b-B) = (a-b)-(A-B) by ring]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Compare two physical phase normalizations through the same frame. -/
theorem common_phase (a b m e : ℝ) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hs : e ≤ 1/2) (ha : (1-e)*m ≤ a) (hb : b ≤ (1+e)*m) :
    b ≤ (1+4*e)*a := by
  have h1 : 0 ≤ 2*e*(1-2*e) := mul_nonneg (by positivity) (by linarith)
  have h2 := mul_nonneg h1 hm
  have h3 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+4*e)
  linarith only [h2,h3,hb]

/-- Increment from the next Laplacian power of a radial function. -/
theorem laplace_step (j c : ℝ) :
    4*(j+2)*(j+1)*c = (2*(j+2))*(2*(j+2)-2)*c := by ring

theorem symbol_normalization :
    (4*3*2*1:ℝ)*2^4 / (8*4^4*24*120) = 1/15360 := by norm_num

theorem rest_derivative :
    (8*7*6*5:ℝ)/384 = 1+(6:ℝ)/2+3/8 := by norm_num

theorem electric_magnetic (x y a d t : ℝ) :
    3*x + x/2 + a*t/2 + 5*(d*t-y)/2 =
        7*x/2 + a*t/2 + 5*(d*t-y)/2 := by ring

theorem mixed_block (x y z t : ℝ) :
    3*x + y/2 + z*t/2 + 5*(z*t-x)/2 =
        (x+y)/2 + 3*z*t := by ring

abbrev Block := Fin 3 → Fin 3 → ℝ
def tr (a : Block) : ℝ := a 0 0 + a 1 1 + a 2 2
def unit (i j : Fin 3) : ℝ := if i = j then 1 else 0
def diagAction (a d : Block) (i j : Fin 3) : ℝ :=
  7*a i j + tr a * unit i j + 5*(tr d * unit i j - d i j)
def mixAction (c : Block) (i j : Fin 3) : ℝ :=
  c i j + c j i + 6*tr c * unit i j

theorem tr_diag (a d : Block) :
    tr (diagAction a d) = 10*(tr a+tr d) := by
  simp only [tr, diagAction, unit, if_true]
  ring

theorem tr_mix (c : Block) :
    tr (mixAction c) = 20*tr c := by
  simp only [tr, mixAction, unit, if_true]
  ring

/-- Exact kernel on symmetric block matrices at rest. The actions
have been multiplied by two. The three omitted coordinates are
the antisymmetric part of the off-diagonal block, and the fourth
is the opposite scalar direction in the two diagonal blocks. -/
theorem rest_kernel (a d c : Block) :
    ((∀ i j, diagAction a d i j = 0) ∧
     (∀ i j, diagAction d a i j = 0) ∧
     (∀ i j, mixAction c i j = 0)) ↔
    ((∃ t : ℝ, (∀ i j, a i j = t*unit i j) ∧
        (∀ i j, d i j = -t*unit i j)) ∧
     (∀ i j, c i j = -c j i)) := by
  constructor
  · rintro ⟨ha,hd,hc⟩
    have hz : tr a + tr d = 0 := by
      have h := tr_diag a d
      rw [show tr (diagAction a d) = 0 by simp [tr,ha]] at h
      linarith
    have ht : tr c = 0 := by
      have h := tr_mix c
      rw [show tr (mixAction c) = 0 by simp [tr,hc]] at h
      linarith
    refine ⟨⟨tr a/3, ?_, ?_⟩, ?_⟩
    · intro i j
      have h1 := ha i j
      have h2 := hd i j
      unfold diagAction at h1 h2
      linarith only [h1,h2,congrArg (fun t : ℝ => t*unit i j) hz]
    · intro i j
      have h1 := ha i j
      have h2 := hd i j
      unfold diagAction at h1 h2
      linarith only [h1,h2,congrArg (fun t : ℝ => t*unit i j) hz]
    · intro i j
      have h1 := hc i j
      rw [mixAction, ht] at h1
      linarith
  · rintro ⟨⟨t, ha, hd⟩, hc⟩
    have hz : tr c = 0 := by
      unfold tr
      linarith only [hc 0 0,hc 1 1,hc 2 2]
    refine ⟨?_,?_,?_⟩
    · intro i j
      simp only [diagAction,tr,ha,hd,unit, if_true]
      ring
    · intro i j
      simp only [diagAction,tr,ha,hd,unit, if_true]
      ring
    · intro i j
      rw [mixAction,hz,hc i j]
      ring

theorem rest_rank : (2:ℕ) + 5 + 10 = 17 ∧ 17 + 4 = 21 := by norm_num

theorem boundary_symmetric (u : ℝ) :
    (4*u^2)^2 / 15360 = u^4/960 := by ring

theorem null_trace (u : ℝ) : 3*(u^4/960) = u^4/320 := by ring

theorem strip_leading (a b : ℝ) :
    4*(b^7-a^7)/(7*320) = (b^7-a^7)/560 := by ring

theorem chebyshev_growth (v : ℕ → ℝ) (h0 : v 0 ≤ 1) (h1 : v 1 ≤ 3)
    (h : ∀ n, v (n+2) ≤ 6*v (n+1)+v n) (n : ℕ) : v n ≤ 7^n := by
  suffices v n ≤ 7^n ∧ v (n+1) ≤ 7^(n+1) from this.1
  induction n with
  | zero =>
      rw [pow_zero]
      exact ⟨h0, by norm_num; linarith⟩
  | succ k ih =>
      refine ⟨ih.2, (h k).trans ?_⟩
      have h2 := ih.2
      rw [pow_succ] at h2
      rw [pow_succ, pow_succ]
      linarith only [ih.1, h2, show 0 ≤ (7:ℝ)^k by positivity]

theorem alias_bound (y l z m : ℝ) (hm : 1 ≤ |m|) (hl : 0 < l)
    (h : y-z = m*l) : l ≤ |y-z| := by
  rw [h,abs_mul,abs_of_pos hl]
  simpa using mul_le_mul_of_nonneg_right hm hl.le

theorem spectral_mass (s r h : ℝ) (hs : h ≤ s-r) (h0 : 0 ≤ s+r) :
    h*(s+r) ≤ s^2-r^2 := by
  linarith only [mul_le_mul_of_nonneg_right hs h0]

theorem removed_shell (s r c : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hc : s^2-r^2 ≤ c) : s^3-r^3 ≤ 3*s*c := by
  have ht : 0 ≤ s := hr.trans hrs
  have hp := mul_le_mul_of_nonneg_left hc ht
  have hq := mul_nonneg (sub_nonneg.mpr hrs)
    (show 0 ≤ 2*s^2 + 2*s*r - r^2 by nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_right hrs hr])
  linarith only [hp,hq]

#print axioms tilt
#print axioms angular_rescaling
#print axioms error_transfer
#print axioms common_phase
#print axioms laplace_step
#print axioms symbol_normalization
#print axioms rest_derivative
#print axioms electric_magnetic
#print axioms mixed_block
#print axioms tr_diag
#print axioms tr_mix
#print axioms rest_kernel
#print axioms rest_rank
#print axioms boundary_symmetric
#print axioms null_trace
#print axioms strip_leading
#print axioms chebyshev_growth
#print axioms alias_bound
#print axioms spectral_mass
#print axioms removed_shell

end PhysicalAxes
