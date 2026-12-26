import PQSP.Multiplicity

/-! Two types at D = 6, using magnitudes normalized separately. -/
noncomputable section
namespace PQSP.Six

structure Location (A : ℝ → ℝ) : Prop where
  bound : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ A x ∧ A x ≤ 1
  peak : ∃ x : ℝ, |x| ≤ 1 ∧ A x = 1
  chord : ∀ x y : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    u * A y - (1-u) * A x ≤ A ((1-u)*x + u*y)

def distance (z : ℂ) (m : ℝ) (x : ℝ) : ℝ := ‖(x:ℂ)-z‖/m

lemma location (z : ℂ) : ∃ m : ℝ, 0 < m ∧ Location (distance z m) := by
  have hc : Continuous (fun t : ℝ => ‖(t:ℂ)-z‖) := by fun_prop
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : -(1:ℝ) ≤ 1)) hc.continuousOn
  let m := ‖(x:ℂ)-z‖
  have hm : 0 < m := by
    by_contra! hn
    have h0 : ‖((0:ℝ):ℂ)-z‖ ≤ m := h (by norm_num)
    have h1 : ‖((1:ℝ):ℂ)-z‖ ≤ m := h (by norm_num)
    have hz := norm_le_zero_iff.mp (h0.trans hn)
    have ho := norm_le_zero_iff.mp (h1.trans hn)
    simp at hz
    simp [hz] at ho
  refine ⟨m,hm,fun t ht => ?_,⟨x,abs_le.mpr hx,div_self hm.ne'⟩,?_⟩
  · exact ⟨div_nonneg (norm_nonneg _) hm.le,(div_le_one hm).mpr (h (abs_le.mp ht))⟩
  intro t s u hu hv
  have hr : 0 ≤ 1-u := sub_nonneg.mpr hv
  have eq : (((1-u)*t+u*s : ℝ):ℂ)-z = (u:ℂ) * ((s:ℂ)-z) +
      ((1-u:ℝ):ℂ) * ((t:ℂ)-z) := by push_cast; ring
  unfold distance
  rw [eq, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ hm.le
  have tri := norm_sub_norm_le ((u:ℂ)*((s:ℂ)-z)) (-(((1-u:ℝ):ℂ)*((t:ℂ)-z)))
  simpa only [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hu,abs_of_nonneg hr,sub_neg_eq_add] using tri

variable {A B : ℝ → ℝ} {V : ℝ}

lemma one_five (a : Location A) (b : Location B)
    (sup : ∀ x, |x| ≤ 1 → A x * B x^5 ≤ V) : 1/32 ≤ V := by
  obtain ⟨s,hs,hb⟩ := b.peak
  obtain ⟨t,ht,ha⟩ := a.peak
  by_contra! h
  have u := sup s hs
  have v := sup t ht
  rw [hb] at u
  rw [ha] at v
  have l : A s ≤ 1/32 := by norm_num at u; linarith
  have m : B t ≤ 1/2 := by
    by_contra! e
    have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) e.le 5
    linarith
  let p := (1-1/7)*s+(1/7)*t
  have hp : |p| ≤ 1 := by
    unfold p
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hs, abs_le.mp ht])
  have l1 : 13/112 ≤ A p := by
    have H := a.chord s t (1/7) (by norm_num) (by norm_num)
    unfold p
    rw [ha] at H
    linarith
  have l2 : 11/14 ≤ B p := by
    have H := b.chord t s (6/7) (by norm_num) (by norm_num)
    rw [hb, show (1-6/7)*t+6/7*s = p by unfold p; ring] at H
    linarith
  have w := mul_le_mul l1 (pow_le_pow_left₀ (by norm_num) l2 5) (by norm_num) (a.bound p hp).1
  linarith [sup p hp]

lemma three_three (a : Location A) (b : Location B)
    (sup : ∀ x, |x| ≤ 1 → A x^3 * B x^3 ≤ V) : (1/8)^3 ≤ V := by
  obtain ⟨s,hs,hb⟩ := b.peak
  obtain ⟨t,ht,ha⟩ := a.peak
  suffices ∃ p, |p| ≤ 1 ∧ 1/8 ≤ A p * B p by
    obtain ⟨p,hp,e⟩ := this
    have E := pow_le_pow_left₀ (by norm_num) e 3
    rw [mul_pow] at E
    exact E.trans (sup p hp)
  by_cases h : 1/8 ≤ A s
  · exact ⟨s,hs,by simpa [hb] using h⟩
  by_cases g : 1/8 ≤ B t
  · exact ⟨t,ht,by simpa [ha] using g⟩
  have f := a.chord s t (1/2) (by norm_num) (by norm_num)
  have j := b.chord t s (1/2) (by norm_num) (by norm_num)
  rw [ha] at f
  rw [hb,show (1-1/2)*t+(1/2)*s = (1-1/2)*s+(1/2)*t by ring] at j
  refine ⟨(1-1/2)*s+(1/2)*t, abs_le.mpr ?_, ?_⟩
  · constructor <;> linarith [abs_le.mp hs,abs_le.mp ht]
  · nlinarith
theorem two_type_bound (a : Location A) (b : Location B)
    (r : ℕ) (hr : r ≤ 3) (sup : ∀ x, |x| ≤ 1 → A x^r * B x^(6-r) ≤ V) :
    ∃ p q : ℕ, p ≤ 3 ∧ q ≤ 3 ∧ p + q = r ∧
      ∀ x y, |x| ≤ 1 → |y| ≤ 1 →
      (A x^p * B x^(3-p)) * (A y^q * B y^(3-q)) ≤ 8*V := by
  interval_cases r
  · refine ⟨0,0,by decide,by decide,rfl,?_⟩
    intro x y hx hy
    obtain ⟨t,ht,ht'⟩ := b.peak
    have h := sup t ht
    simp [ht'] at h
    simp only [pow_zero,one_mul,Nat.sub_zero]
    have s := b.bound x hx
    have u := b.bound y hy
    have h1 : B x ^ 3 ≤ 1 := pow_le_one₀ s.1 s.2
    have h2 : B y ^ 3 ≤ 1 := pow_le_one₀ u.1 u.2
    linarith [mul_le_mul h1 h2 (pow_nonneg u.1 _) zero_le_one]
  · have hs : ∀ x, |x| ≤ 1 → A x * B x^5 ≤ V := by simpa using sup
    have hv := one_five a b hs
    have hv0 : 0 ≤ V := by linarith
    refine ⟨1,0,by decide,by decide,rfl,?_⟩
    intro x y hx hy
    change (A x ^ 1 * B x ^ 2) * (A y ^ 0 * B y ^ 3) ≤ 8*V
    rw [pow_one,pow_zero,one_mul]
    have u := a.bound x hx
    have v := b.bound x hx
    have w := b.bound y hy
    have H : (A x * B x ^ 2)^5 ≤ V^2 := by
      calc
        _ = A x^3 * (A x * B x^5)^2 := by ring
        _ ≤ 1 * V^2 := mul_le_mul (pow_le_one₀ u.1 u.2)
          (pow_le_pow_left₀ (mul_nonneg u.1 (pow_nonneg v.1 _)) (hs x hx) _)
          (sq_nonneg _) zero_le_one
        _ = V^2 := one_mul _
    have H2 : V^2 ≤ (8*V)^5 := by
      have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hv 3)
        (sq_nonneg V)
      linarith
    have H3 : A x * B x^2 ≤ 8*V := by
      by_contra! c
      exact (not_lt_of_ge (H.trans H2)) (pow_lt_pow_left₀ c (by positivity) (by decide))
    exact (mul_le_of_le_one_right (mul_nonneg u.1 (sq_nonneg _))
      (pow_le_one₀ w.1 w.2)).trans H3
  · refine ⟨1,1,by decide,by decide,rfl,?_⟩
    intro x y hx hy
    have bnd (t : ℝ) (ht : |t| ≤ 1) : (A t * B t^2)^2 ≤ V := by
      have h := sup t ht
      convert h using 1
      ring
    change A x^1 * B x^2 * (A y^1 * B y^2) ≤ 8*V
    rw [pow_one,pow_one]
    nlinarith [bnd x hx,bnd y hy,sq_nonneg (A x*B x^2-A y*B y^2),
      sq_nonneg (A x * B x^2)]
  · have he := three_three (V := V) a b (by simpa using sup)
    have v0 : 0 ≤ V := by linarith
    have v1 : 1 ≤ 512*V := by linarith
    refine ⟨1,2,by decide,by decide,rfl,?_⟩
    intro x y hx hy
    have r (t : ℝ) (ht : |t| ≤ 1) : (A t * B t)^3 ≤ V := by
      rw [mul_pow]; simpa using sup t ht
    have h0 (t : ℝ) (ht : |t| ≤ 1) : 0 ≤ A t * B t :=
      mul_nonneg (a.bound t ht).1 (b.bound t ht).1
    have h1 : A x * B x^2 ≤ A x * B x := by
      nlinarith [mul_le_of_le_one_right (h0 x hx) (b.bound x hx).2]
    have h2 : A y^2 * B y ≤ A y * B y := by
      nlinarith [mul_le_of_le_one_right (h0 y hy) (a.bound y hy).2]
    change A x^1 * B x^2 * (A y^2 * B y^1) ≤ 8*V
    rw [pow_one,pow_one]
    have H := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) (b.bound y hy).1) (h0 x hx)
    refine H.trans ?_
    have ht : ((A x*B x)*(A y*B y))^3 ≤ (8*V)^3 := by
      rw [mul_pow]
      exact (mul_le_mul (r x hx) (r y hy) (pow_nonneg (h0 y hy) _) v0).trans
        (by linarith [mul_le_mul_of_nonneg_right v1 (sq_nonneg V)])
    by_contra! hg
    exact (not_lt_of_ge ht) (pow_lt_pow_left₀ hg (by positivity) (by decide))

end PQSP.Six
