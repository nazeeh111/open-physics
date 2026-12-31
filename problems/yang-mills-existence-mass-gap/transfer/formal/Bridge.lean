import Transfer
import Ratios
import Mathlib.Tactic.FieldSimp

/-! From a sequence of approximate scalar observations to every complex
matrix and the graph spectrum. No uniform bound in the approximation
index is required. The approximation and dynamical estimate are hypotheses. -/
namespace YangMills.Bridge
noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap
open YangMills.Transfer YangMills.Ratios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "R⟪" x ", " y "⟫" => Complex.re (@inner ℂ _ _ x y)

def pair (W : Heat E) (h : ℝ) (x y : E) :=
  R⟪x, (1 - W.S h : E →L[ℂ] E) y⟫

def diagonal (W : Heat E) (v : E) (s h : ℝ) (n : ℕ) :=
  R⟪v, W.S (s+n*h) v⟫

theorem pair_pos (W : Heat E) (x : E) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ pair W h x x := by
  unfold pair
  rw [sub_apply,one_apply,inner_sub_right,Complex.sub_re,
      show R⟪x,x⟫ = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x]
  have h1 : R⟪x, W.S h x⟫ ≤ ‖x‖ * ‖W.S h x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [pow_two]
  exact sub_nonneg.mpr (h1.trans (mul_le_mul_of_nonneg_left (W.contract h hh x) (norm_nonneg x)))

theorem pair_time (W : Heat E) (v : E) {s h a b : ℝ} (n : ℕ)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=s+n*h) :
    pair W h (W.S a v) (W.S b v) = Dec (diagonal W v s h) n := by
  have hs : ∀ x y, ⟪W.S a x,y⟫_ℂ = ⟪x,W.S a y⟫_ℂ :=
    isSelfAdjoint_iff_isSymmetric.mp (W.self a ha)
  unfold pair Dec diagonal
  rw [hs,sub_apply,one_apply,map_sub,inner_sub_right,Complex.sub_re]
  rw [← mul_apply, ← W.add a b ha hb, ← mul_apply (W.S h) (W.S b),
      ← W.add h b hh hb, ← mul_apply, ← W.add a (h+b) ha (add_nonneg hh hb)]
  rw [he, Nat.cast_add, Nat.cast_one, show a+(h+b)=s+((n:ℝ)+1)*h by linarith]

theorem pair_cs (W : Heat E) (x y : E) {h : ℝ} (hh : 0 ≤ h) :
    (pair W h x y)^2 ≤ pair W h x x * pair W h y y := by
  have hs : IsSelfAdjoint (1 - W.S h : E →L[ℂ] E) :=
    (IsSelfAdjoint.one _).sub (W.self h hh)
  have flip : pair W h y x = pair W h x y := by
    unfold pair
    let U := (1-W.S h : E →L[ℂ] E)
    have hn : R⟪y,U x⟫ = R⟪U x,y⟫ := inner_re_symm (𝕜:=ℂ) _ _
    have hm : ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ := isSelfAdjoint_iff_isSymmetric.mp hs x y
    exact hn.trans (congrArg Complex.re hm)
  have quad (t : ℝ) : 0 ≤ t^2*pair W h x x + 2*t*pair W h x y + pair W h y y := by
    have hp := pair_pos W ((t : ℂ) • x + y) hh
    have re (z : ℂ) : ((t : ℂ) * z).re = t*z.re := by simp [Complex.mul_re]
    unfold pair at hp flip ⊢
    simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
        inner_smul_right, Complex.conj_ofReal,Complex.add_re,re,flip] at hp
    linarith only [hp]
  rcases (pair_pos W x hh).eq_or_lt with ha | ha
  · rw [← ha,zero_mul]
    by_cases hz : pair W h x y = 0
    · simp [hz]
    have hf := quad (-(pair W h y y + 1)/(2*pair W h x y))
    rw [← ha,mul_zero,zero_add] at hf
    have eq : 2 * (-(pair W h y y + 1)/(2*pair W h x y)) * pair W h x y =
        -(pair W h y y + 1) := by field_simp; ring
    linarith only [hf,eq]
  · have hf := quad (-pair W h x y / pair W h x x)
    have aux (a b c : ℝ) (hp : 0 < a) :
        (-b/a)^2*a + 2*(-b/a)*b + c = c - b^2/a := by
      field_simp; ring
    rw [aux _ _ _ ha] at hf
    exact ((div_le_iff₀ ha).mp (sub_nonneg.mp hf)).trans_eq (mul_comm _ _)

theorem differences (W : Heat E) (v : E) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    LogConvex (Dec (diagonal W v s h)) := by
  constructor
  · intro n
    let t := (s+(n:ℝ)*h)/2
    have ht : 0 ≤ t := by unfold t; positivity
    rw [← pair_time W v n hh ht ht (add_halves _)]
    exact pair_pos W _ hh
  · intro n
    let t := (s+(n:ℝ)*h)/2
    have ht : 0 ≤ t := by unfold t; positivity
    have hu := add_nonneg ht hh
    have h1 : t+(t+h)=s+((n+1:ℕ):ℝ)*h := by unfold t; push_cast; ring
    have h2 : t+h+(t+h)=s+((n+2:ℕ):ℝ)*h := by unfold t; push_cast; ring
    rw [← pair_time W v (n+1) hh ht hu h1, ← pair_time W v n hh ht ht (add_halves _),
        ← pair_time W v (n+2) hh hu hu h2]
    exact pair_cs W _ _ hh

theorem polynomial (W : Heat E) (v : E) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (r : ℝ) :
    R⟪W.S (s/2) v, gapPolynomial (W.S h) r (W.S (s/2) v)⟫ =
       Raw (diagonal W v s h) r 0 := by
  let f : Fin 1 → E := fun _ => v
  have a := testMatrix_apply (B:=W.S (s/2)) (T:=W.S h) (r:=r) f 0 0
  rw [← show testMatrix (W.S (s/2)) (W.S h) r f 0 0 =
      ⟪W.S (s/2) v, gapPolynomial (W.S h) r (W.S (s/2) v)⟫_ℂ from a]
  simp only [testMatrix, W.raw_eq _ hs hh,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,C,Raw,diagonal, f, Nat.cast_zero, zero_add,
    Nat.cast_one,Nat.cast_ofNat,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.add_im,zero_mul,sub_zero,add_zero]

/-- The diagonal tests need only be known on a dense set. -/
theorem sign (W : Heat E) {D : Set E} (hd : Dense D) {s h r : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h)
    (input : ∀ v ∈ D, Dec (diagonal W v s h) 1 ≤ r * Dec (diagonal W v s h) 0) :
    ThreeTime W Set.univ s h r := by
  let B := W.S (s/2)
  let T := W.S h
  have hp : ∀ v, 0 ≤ R⟪B v, gapPolynomial T r (B v)⟫ := by
    intro v
    have hi : DenseRange (fun x : D => (x:E)) := by
      intro x
      simpa only [Subtype.range_coe] using hd x
    refine hi.induction_on (p:=fun z => 0 ≤ R⟪B z, gapPolynomial T r (B z)⟫) v ?_ ?_
    · exact isClosed_le continuous_const (Complex.continuous_re.comp
        (B.continuous.inner ((gapPolynomial T r).continuous.comp B.continuous)))
    · intro x
      rw [show B = W.S (s/2) by rfl, show T = W.S h by rfl,
          polynomial W _ hs hh, sign_iff]
      exact input x.val x.property
  rw [threeTime_iff_tests W _ hs hh]
  intro n f _
  have ht := gapPolynomial_selfAdjoint (W.self h hh) r
  have ha (x y : E) :
      ⟪gapPolynomial (W.S h) r x,y⟫_ℂ = ⟪x,gapPolynomial (W.S h) r y⟫_ℂ :=
    isSelfAdjoint_iff_isSymmetric.mp ht x y
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [testMatrix_apply,testMatrix_apply,Complex.star_def,inner_conj_symm,ha]
  · intro c
    rw [testMatrix_quadratic, Complex.nonneg_iff]
    constructor
    · have h' := hp (∑ i, c i • f i)
      simpa only [map_sum,map_smul,B,T] using h'
    · symm
      rw [← Complex.conj_eq_iff_im,inner_conj_symm,ha]

/-- A fixed error tolerance is imposed only on two consecutive differences.
The auxiliary bound C may depend on this tolerance and both placements. -/
theorem approx {a b r : ℝ} (hr : 0 < r)
    (work : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ → ℝ, ∃ C : ℝ,
       LogConvex d ∧ (∀ k, d k ≤ r^k*C) ∧ d 0 ≤ a+ε ∧ b ≤ d 1+ε) :
    b ≤ r*a := by
  by_contra! hn
  let ε := (b-r*a)/(2*(1+r))
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨d,C,hd,growth,h0,h1⟩ := work ε he
  have hi := ratio_of_bound hd hr growth
  have heq : ε*(2*(1+r))=b-r*a := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left h0 hr.le]

/-- A full-support phase average, no common approximation speed and no
single-atom assumption. The sign on all complex finite families follows. -/
theorem from_approx {Z : Type*} [TopologicalSpace Z] (L : Average Z) (z : Z)
    (W : Heat E) {D : Set E} (hd : Dense D) {s h r : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hr : 0 < r)
    (d : E → ℕ → Z → ℝ)
    (matchAt : ∀ v ∈ D, ∀ k, d v k z = Dec (diagonal W v s h) k)
    (ct : ∀ v ∈ D, ∀ k, Continuous (d v k))
    (shape : ∀ v ∈ D, ∀ y, LogConvex (fun k => d v k y))
    (work : ∀ v ∈ D, ∀ j, ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℝ, ∃ C : ℝ,
        LogConvex u ∧ (∀ k, u k ≤ r^k*C) ∧ u 0 ≤ L.val (d v j)+ε ∧
           L.val (d v (j+1)) ≤ u 1+ε) :
    ThreeTime W Set.univ s h r := by
  apply sign W hd hs hh.le
  intro v hv
  have step (j : ℕ) := approx hr (work v hv j)
  have bound (n : ℕ) : L.val (d v n) ≤ r^n * L.val (d v 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_left ih hr.le)
  rw [← matchAt v hv,← matchAt v hv]
  exact phase_bound L (d v) (ct v hv) (shape v hv) hr bound z

end
end YangMills.Bridge

#print axioms YangMills.Bridge.differences
#print axioms YangMills.Bridge.sign
#print axioms YangMills.Bridge.approx
#print axioms YangMills.Bridge.from_approx
