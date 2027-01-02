import Chord

/-!
# Normalized endpoint decay

The two branches record which end is nearer the test. A zero test
factor is allowed throughout the multiplicative statement, even though
Lean's real logarithm is totalized at zero.
-/

noncomputable section
open Real Finset
namespace Alignment

def density (t q : ℝ) : ℝ := 1-t^2+q

def Endpoint (T r t q g w : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ (1-t)^2 ≤ q ∧ 0 ≤ g ∧
  ((w = clip T t ∧ g^2 = 1-(1-t^2)*(1-r)-q*r*(1-r)) ∨
   (w = 0 ∧ g^2 = 1-(1-t^2)*r-q*r*(1-r)))

variable {T r t q g w : ℝ}

theorem log_from_square {a b : ℝ} (ha : 0 < a) (h : a^2 ≤ 1-b/2) :
    log a ≤ -b/4 := by
  have x := log_le_sub_one_of_pos (pow_pos ha 2)
  rw [log_pow,Nat.cast_ofNat] at x
  linarith only [x,h]

theorem basic_decay (hr : 0 ≤ r) (hu : r ≤ 1/2) (h : Endpoint T r t q g w) :
    g^2 ≤ 1-density t q*r/2 := by
  obtain ⟨a,b,c,_,v⟩ := h
  have d : 0 ≤ 1-t^2 := by nlinarith only [a,b]
  have e := mul_nonneg d hr
  have e' := mul_nonneg d (show 0 ≤ 1-2*r by linarith only [hu])
  have f := mul_nonneg (mul_nonneg ((sq_nonneg (1-t)).trans c) hr)
    (sub_nonneg.mpr hu)
  unfold density
  rcases v with ⟨_,v⟩|⟨_,v⟩
  · linarith only [v,e,e',f]
  · linarith only [v,e,f]

theorem ratio_decay (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (ht : 0 ≤ t) (hd : (1-t)^2 ≤ q) (hg : 0 < g)
    {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) (ht' : (1-r)*t+r ≤ a)
    (he : g^2 = 1-(1-t^2)*(1-r)-q*r*(1-r)) :
    log g ≤ log a - (q-(1-t)^2)*r/4 := by
  have t0 := add_nonneg (mul_nonneg (by linarith only [hu] : 0 ≤ 1-r) ht) hr
  have hq := mul_nonneg (sub_nonneg.mpr hd) hr
  have hv : g^2 ≤ a^2 - (q-(1-t)^2)*r*(1-r) := by
    have s := pow_le_pow_left₀ t0 ht' 2
    linarith only [he,s]
  have u : (g/a)^2 ≤ 1-((q-(1-t)^2)*r)/2 := by
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos ha 2)).mpr
    have w := mul_nonneg hq (show 0 ≤ 1-a^2 by nlinarith only [ha,hb])
    have v := mul_nonneg hq (sub_nonneg.mpr hu)
    linarith only [hv,w,v]
  have z := log_from_square (div_pos hg ha) u
  rw [log_div hg.ne' ha.ne'] at z
  linarith only [z]

theorem clipped_decay (hT : 1 ≤ T) (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (a : 0 ≤ t) (b : t ≤ 1) (c : (1-t)^2 ≤ q) (hg : 0 < g)
    (e : g^2 = 1-(1-t^2)*(1-r)-q*r*(1-r)) :
    log g ≤ -(density t q*r)/4-clip T t * (1-2*log (1+r*exp T)/T) := by
  have T0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have r1 : r < 1 := by linarith only [hu]
  obtain ⟨v0,v1,vt,tv⟩ := clip_bounds hT a b
  have x := add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr r1) (exp_pos (-clip T t))) hr
  have y : (1-r)*exp (-clip T t)+r ≤ 1 := by
    have w := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr v0))
      (sub_nonneg.mpr r1.le)
    linarith only [w]
  have l := ratio_decay hr hu a c hg x y
    (add_le_add_right (mul_le_mul_of_nonneg_left vt (sub_nonneg.mpr r1.le)) r) e
  have h := chord T0 hr r1 v0 v1
  have l₀ := log_growth T hr r1.le
  have l₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ T0).mpr l₀) v0
  have l₂ := mul_le_mul_of_nonneg_right tv hr
  have l₃ := mul_nonneg v0 hr
  let L := log (1+r*exp T)
  have w₁ : (clip T t/T)*L = clip T t*(L/T) := by ring
  have w₂ : clip T t*(1-2*L/T) = clip T t-2*(clip T t*(L/T)) := by ring
  unfold L at w₁ w₂
  unfold density
  linarith only [l,h,l₁,l₂,l₃,w₁,w₂]

/-- All singleton tests, with zero handled before taking logarithms. -/
theorem root_decay (hT : 1 ≤ T) (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (h : Endpoint T r t q g w) :
    g ≤ exp (-(density t q*r)/4-w*taper T r) := by
  have p := basic_decay hr hu h
  obtain ⟨a,b,c,d,e⟩ := h
  rcases eq_or_lt_of_le d with z|hg
  · exact z.ge.trans (exp_pos _).le
  rw [← log_le_iff_le_exp hg]
  have v := log_from_square hg p
  rcases e with ⟨rfl,e⟩|⟨rfl,e⟩
  · unfold taper
    rcases le_total 0 (1-2*log (1+r*exp T)/T) with u|u
    · rw [max_eq_right u]
      exact clipped_decay hT hr hu a b c hg e
    · rw [max_eq_left u,mul_zero,sub_zero]
      exact v
  · rw [zero_mul,sub_zero]
    exact v

/-- The input V may be any lower bound on the total clipped loss at
the nearer endpoint. In particular one may use the smaller end total. -/
theorem finite_decay {n : ℕ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (t q g w : ℕ → ℝ) (h : ∀ i < n, Endpoint T r (t i) (q i) (g i) (w i))
    {V : ℝ} (hv : V ≤ ∑ i ∈ range n, w i) :
    ∏ i ∈ range n, g i ≤ exp (-((∑ i ∈ range n, density (t i) (q i))*r)/4 - V*taper T r) := by
  have m := prod_le_prod (s := range n) (f := g)
    (g := fun i => exp (-(density (t i) (q i)*r)/4-w i*taper T r))
    (fun i hi => (h i (mem_range.mp hi)).2.2.2.1)
    (fun i hi => root_decay hT hr hu (h i (mem_range.mp hi)))
  refine m.trans ?_
  rw [← Real.exp_sum,Real.exp_le_exp]
  simp_rw [div_eq_mul_inv]
  rw [sum_sub_distrib,← sum_mul, sum_neg_distrib, ← sum_mul, ← sum_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hv (le_max_left _ _)) _

end Alignment
