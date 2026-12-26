import PQSP.Multiplicity

/-! A finite obstruction to extending the two-location extremum. -/
noncomputable section
namespace PQSP.Six
open Polynomial Finset

def site : Fin 6 → ℤ := ![-95527,-47900,-29130,29130,47900,95527]
def sample (x : ℤ) (s : Finset (Fin 6)) : ℤ :=
  ∏ i ∈ s, |x - site i|

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem table : ∀ s : Finset (Fin 6), s.card = 3 →
    ∃ x ∈ ({-100000,-46000,-41000,41000,46000,100000} : Finset ℤ),
    ∃ y ∈ ({-100000,100000} : Finset ℤ),
        52 * 100000^6 < 100 * (sample x s * sample y sᶜ) ∨
        52 * 100000^6 < 100 * (sample y s * sample x sᶜ) := by
  decide +kernel

def point (i : Fin 6) : ℝ := (site i : ℝ) / 100000
def core (x : ℝ) : ℝ := ∏ i, |x-point i|

variable {ι : Type*}

def linearPart (z : ι → ℝ) (s : Finset ι) : ℂ[X] :=
  ∏ i ∈ s, (X - C (z i : ℂ))

lemma degree (z : ι → ℝ) (s : Finset ι) :
    (linearPart z s).natDegree = s.card := by
  unfold linearPart
  rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  simp

lemma divides {z : ι → ℝ} (hz : Function.Injective z)
    {f : ℂ[X]} {s : Finset ι} (hf : ∀ i ∈ s, f.eval (z i:ℂ) = 0) :
    linearPart z s ∣ f := by
  have inj : Function.Injective (fun i => (z i : ℂ)) :=
    Complex.ofReal_injective.comp hz
  apply Finset.prod_dvd_of_coprime
  · exact fun _ _ _ _ h => pairwise_coprime_X_sub_C inj h
  · exact fun i hi => dvd_iff_isRoot.mpr (hf i hi)

lemma fully_split {z : ι → ℝ} {s : Finset ι} {f : ℂ[X]}
    (hf : f ≠ 0) (hs : linearPart z s ∣ f) (hd : f.natDegree = s.card) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x : ℝ, ‖f.eval (x:ℂ)‖ = b * ∏ i ∈ s, |x - z i| := by
  obtain ⟨q,hq⟩ := hs
  rw [hq] at hf hd
  rw [natDegree_mul (mul_ne_zero_iff.mp hf).1 (mul_ne_zero_iff.mp hf).2,
      degree] at hd
  have hz : q.natDegree = 0 := by omega
  refine ⟨‖q.coeff 0‖, norm_nonneg _, ?_⟩
  intro x
  have he : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hz
  rw [hq, eval_mul, he, eval_C, norm_mul, mul_comm]
  simp [linearPart, eval_prod, norm_prod, ← Complex.ofReal_sub, Complex.norm_real]

def v (t : ℝ) :=
  (t - (95527/100000:ℝ)^2)*(t - (47900/100000:ℝ)^2)*
    (t - (29130/100000:ℝ)^2)

lemma core_eq (x : ℝ) : core x = |v (x^2)| := by
  simp only [core, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  simp only [← abs_mul]
  congr 1
  change (x- ((-95527 : ℤ) : ℝ) / 100000) *
    ((x - ((-47900 : ℤ) : ℝ) / 100000) *
    ((x - ((-29130 : ℤ) : ℝ) / 100000) *
    ((x - ((29130 : ℤ) : ℝ) / 100000) *
    ((x - ((47900 : ℤ) : ℝ) / 100000) *
     (x - ((95527 : ℤ) : ℝ) / 100000))))) = v (x^2)
  norm_num [v]
  ring

lemma cubic_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : |v t| ≤ 63/1000 := by
  have h1 := mul_nonneg ht (sq_nonneg (t - 2/3))
  have h2 := sq_nonneg (t - 2/3 + 11483904745405103/600000000000000000)
  have h3 := sq_nonneg (t - 2/3)
  have h4 := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (t - 2268374629/20000000000))
  unfold v
  apply abs_le.mpr
  · constructor
    · nlinarith only [h1,h2,h3]
    · nlinarith only [hu,h4]

lemma small {x : ℝ} (h : |x| ≤ 1) : core x ≤ 63/1000 := by
  rw [core_eq]
  apply cubic_bound (sq_nonneg _)
  nlinarith [sq_abs x, abs_nonneg x]

lemma convert_sample (A : Finset (Fin 6)) (x : ℤ) :
    (sample x A:ℝ) = 100000^A.card * ∏ i ∈ A, |(x:ℝ)/100000 - point i| := by
  unfold sample point
  push_cast
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← sub_div, abs_div]
  norm_num
  ring

def allowed (x : ℤ) := x ∈ ({-100000,-46000,-41000,41000,46000,100000} : Finset ℤ)
lemma inside {x : ℤ} (h : allowed x) : |(x:ℝ)/100000| ≤ 1 := by
  simp only [allowed, mem_insert, mem_singleton] at h
  rcases h with h | h | h | h | h | h <;> subst x <;> norm_num [abs_le]

lemma sample_bound {s : Finset (Fin 6)} (hs : s.card = 3) :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧
      52/100 < (∏ i ∈ s, |x - point i|) * (∏ i ∈ sᶜ, |y - point i|) := by
  have hc : sᶜ.card = 3 := by simp [card_compl,hs]
  obtain ⟨x,hx,y,hy,h⟩ := table s hs
  have hy' : allowed y := by
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> simp [allowed]
  have claim (p q : ℤ)
      (hh : 52 * 100000^6 < 100 * (sample p s * sample q sᶜ)) :
      (52:ℝ)/100 < (∏ i ∈ s, |(p:ℝ)/100000 - point i|) *
        (∏ i ∈ sᶜ, |(q:ℝ)/100000 - point i|) := by
    have H : (52:ℝ) * 100000^6 < 100 * ((sample p s : ℝ) * (sample q sᶜ : ℝ)) :=
      by exact_mod_cast hh
    rw [convert_sample,convert_sample,hs,hc] at H
    linarith
  rcases h with h|h
  · exact ⟨_,_,inside hx,inside hy',claim x y h⟩
  · exact ⟨_,_,inside hy',inside hx,claim y x h⟩

lemma distinct : Function.Injective point := by
  have s : Function.Injective site := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [site]
  intro i j h
  unfold point at h
  apply s
  have t : (site i:ℝ) = (site j:ℝ) := by linarith
  exact_mod_cast t
lemma root_split (F G : ℂ[X]) (hF : F.natDegree ≤ 3) (hG : G.natDegree ≤ 3)
    {a : ℝ} (ha : 0 < a) (h : ∀ x : ℝ, core x = a * (‖F.eval (x:ℂ)‖ * ‖G.eval (x:ℂ)‖)) :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ 52/100 < a * (‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖) := by
  classical
  have hn : core 0 ≠ 0 := by norm_num [core_eq,v]
  have hf : F ≠ 0 := by intro e; apply hn; simp [h 0,e]
  have hg : G ≠ 0 := by intro e; apply hn; simp [h 0,e]
  let s := univ.filter (fun i => F.eval (point i:ℂ) = 0)
  have hdiv : linearPart point s ∣ F := by
    apply divides distinct
    exact fun _ hi => (mem_filter.mp hi).2
  have hcdiv : linearPart point sᶜ ∣ G := by
    apply divides distinct
    intro i hi
    have hne : F.eval (point i:ℂ) ≠ 0 := fun e =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, e⟩)
    have he : core (point i) = 0 := by
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [h, mul_eq_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero] at he
    exact (he.resolve_left ha.ne').resolve_left hne
  have h1 := natDegree_le_of_dvd hdiv hf
  have h2 := natDegree_le_of_dvd hcdiv hg
  rw [degree] at h1
  rw [degree,card_compl,Fintype.card_fin] at h2
  have hs : s.card = 3 := by omega
  obtain ⟨b,_,hb⟩ := fully_split hf hdiv (by omega)
  obtain ⟨c,_,hc⟩ := fully_split hg hcdiv (by rw [card_compl,Fintype.card_fin]; omega)
  have hd : a*b*c = 1 := by
    have eq := h 0
    rw [hb,hc,mul_mul_mul_comm b,prod_mul_prod_compl] at eq
    apply mul_right_cancel₀ hn
    simp only [one_mul, mul_assoc]
    simpa only [core, mul_assoc] using eq.symm
  obtain ⟨x,y,hx,hy,hxy⟩ := sample_bound hs
  refine ⟨x,y,hx,hy,?_⟩
  rw [hb,hc,mul_mul_mul_comm b, ← mul_assoc a (b*c), ← mul_assoc a b, hd, one_mul]
  exact hxy

def monicCore : ℝ[X] := ∏ i, (X - C (point i))
def normalized (a : ℝ) : ℝ[X] := (C a⁻¹ * monicCore)^2

lemma value (a x : ℝ) : (normalized a).eval x = (core x / a)^2 := by
  simp only [normalized, monicCore, eval_pow, eval_mul, eval_prod,eval_sub,eval_X,eval_C,core]
  rw [div_eq_inv_mul, mul_pow,mul_pow,← prod_pow,← prod_pow]
  simp only [sq_abs]

/-- The normalized degree-twelve example, including arbitrary complex factors. -/
theorem obstruction :
    ∃ a : ℝ, 0 < a ∧ (normalized a).natDegree = 12 ∧
      (∀ x : ℝ, 0 ≤ (normalized a).eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → (normalized a).eval x ≤ 1) ∧
      (∃ x : ℝ, |x| ≤ 1 ∧ (normalized a).eval x = 1) ∧
      ∀ F G : ℂ[X], F.natDegree ≤ 3 → G.natDegree ≤ 3 →
      (∀ x : ℝ, (normalized a).eval x = ‖F.eval (x:ℂ)‖^2 * ‖G.eval (x:ℂ)‖^2) →
      ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ 8 < ‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖ := by
  have con : Continuous core := by
    unfold core
    fun_prop
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : -(1:ℝ) ≤ 1)) con.continuousOn
  let a := core x
  have ha : 0 < a := lt_of_lt_of_le (b := core 0)
    (by norm_num [core_eq,v]) (hmax (by norm_num))
  have h0 (t : ℝ) : 0 ≤ core t := by rw [core_eq]; positivity
  have hu : a ≤ 63/1000 := small (abs_le.mpr hx)
  refine ⟨a,ha,?_,fun t => ?_,?_,⟨x,abs_le.mpr hx,?_⟩,?_⟩
  · rw [normalized,natDegree_pow,natDegree_C_mul (inv_ne_zero ha.ne'),monicCore,
      natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
    norm_num
  · rw [value]; exact sq_nonneg _
  · intro t ht
    have hp : core t/a ≤ 1 := (div_le_one ha).mpr (hmax (abs_le.mp ht))
    rw [value]
    exact pow_le_one₀ (div_nonneg (h0 t) ha.le) hp
  · rw [value,show core x = a from rfl,div_self ha.ne',one_pow]
  · intro F G hF hG hFG
    have eq (t : ℝ) : core t = a*(‖F.eval (t:ℂ)‖ * ‖G.eval (t:ℂ)‖) := by
      have e := hFG t
      rw [value,← mul_pow] at e
      have hn := div_nonneg (h0 t) ha.le
      have hp := mul_nonneg (norm_nonneg (F.eval (t:ℂ))) (norm_nonneg (G.eval (t:ℂ)))
      rw [mul_comm a, ← div_eq_iff ha.ne']
      nlinarith
    obtain ⟨u,v,hu',hv,hb⟩ := root_split F G hF hG ha eq
    exact ⟨u,v,hu',hv,lt_of_mul_lt_mul_left (by linarith) ha.le⟩

end PQSP.Six
