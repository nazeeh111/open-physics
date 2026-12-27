import Tradeoffs.Complex

/-! Exact two-thread optimum of the squared sine response. -/
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate

namespace Tradeoffs

def sineSquare (q : ℕ) : ℝ[X] := (1-(cheb q)^2)^2

private lemma part_coeff (p : ℂ[X]) (φ : ℂ → ℝ) (zero : φ 0 = 0) (j : ℕ) :
    (part p φ).coeff j = φ (p.coeff j) := by
  rw [part, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j ∈ range (p.natDegree + 1)
  · simp [h]
  · have h' : p.natDegree < j := by
      simp only [mem_range] at h
      omega
    simp [h, coeff_eq_zero_of_natDegree_lt h', zero]

private lemma mag_top {q : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ q) :
    (magnitude p).coeff (q+q) = ‖p.coeff q‖^2 := by
  have r := (part_degree p Complex.re).trans hd
  have i := (part_degree p Complex.im).trans hd
  rw [magnitude, sq, sq, coeff_add,
      coeff_mul_add_eq_of_natDegree_le r r, coeff_mul_add_eq_of_natDegree_le i i,
      part_coeff p Complex.re rfl, part_coeff p Complex.im rfl,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private def aligned (p : ℂ[X]) (q : ℕ) : ℝ[X] :=
  part (C (conj (p.coeff q)) * p) Complex.re

private lemma aligned_degree {q : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ q) :
    (aligned p q).natDegree ≤ q :=
  (part_degree _ _).trans ((natDegree_C_mul_le _ _).trans hd)

private lemma aligned_top (p : ℂ[X]) (q : ℕ) :
    (aligned p q).coeff q = ‖p.coeff q‖^2 := by
  rw [aligned, part_coeff _ Complex.re rfl, coeff_C_mul,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma aligned_bound (p : ℂ[X]) (q : ℕ) (x : ℝ) :
    |(aligned p q).eval x| ≤ ‖p.coeff q‖ * ‖p.eval (x:ℂ)‖ := by
  have pr (g : ℂ[X]) : (part g Complex.re).eval x = (g.eval (x:ℂ)).re := by
    rw [part, eval_finset_sum, eval_eq_sum_range (p:=g)]
    simp [Complex.re_sum, ← Complex.ofReal_pow]
  rw [aligned, pr, eval_mul, eval_C]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]

private lemma mag_grid {q : ℕ} (hq : 0 < q) {p t : ℂ[X]}
    (he : ∀ x : ℝ, (sineSquare q).eval x = ‖p.eval (x:ℂ)‖^2 * ‖t.eval (x:ℂ)‖^2)
    (i : ℕ) : ‖p.eval (node q i:ℂ)‖ = 0 ∨ ‖t.eval (node q i:ℂ)‖ = 0 := by
  have h := he (node q i)
  rw [sineSquare, eval_pow, eval_sub, eval_one, eval_pow, node_val hq,
      ← pow_mul, mul_comm i, pow_mul] at h
  norm_num at h
  simpa only [norm_eq_zero] using h

private lemma sine_top {q : ℕ} (hq : 0 < q) :
    (sineSquare q).coeff ((q+q)+(q+q)) = ((2:ℝ)^(q-1))^2 * ((2:ℝ)^(q-1))^2 := by
  have hd := (cheb_top q).1
  have hm : ((1:ℝ[X])-cheb q*cheb q).natDegree ≤ q+q :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (Nat.add_le_add hd hd)))
  have h1 : (1 : ℝ[X]).coeff (q+q) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by simp; omega)
  rw [sineSquare, sq, sq, coeff_mul_add_eq_of_natDegree_le hm hm, coeff_sub, h1,
      coeff_mul_add_eq_of_natDegree_le hd hd, (cheb_top q).2]
  ring

private lemma sine_product_top {q : ℕ} (hq : 0 < q) {p t : ℂ[X]}
    (hp : p.natDegree ≤ q) (ht : t.natDegree ≤ q)
    (he : ∀ x : ℝ, (sineSquare q).eval x = ‖p.eval (x:ℂ)‖^2 * ‖t.eval (x:ℂ)‖^2) :
    ‖p.coeff q‖ * ‖t.coeff q‖ = ((2:ℝ)^(q-1))^2 := by
  have heq : magnitude p * magnitude t = sineSquare q := by
    apply Polynomial.funext
    intro x
    rw [eval_mul, mag_eval, mag_eval, he]
  have dm (f : ℂ[X]) (hf : f.natDegree ≤ q) : (magnitude f).natDegree ≤ q+q := by
    rw [← two_mul]
    exact (mag_degree _).trans (Nat.mul_le_mul_left 2 hf)
  have hc := congrArg (fun f : ℝ[X] => f.coeff ((q+q)+(q+q))) heq
  dsimp only at hc
  rw [coeff_mul_add_eq_of_natDegree_le (dm p hp) (dm t ht), mag_top hp, mag_top ht,
      sine_top hq, ← mul_pow, ← sq] at hc
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hc

private lemma grid_price {q : ℕ} (hq : 0 < q) {p t : ℂ[X]}
    (hp : p.natDegree ≤ q) (ht : t.natDegree ≤ q)
    (he : ∀ x : ℝ, (sineSquare q).eval x = ‖p.eval (x:ℂ)‖^2 * ‖t.eval (x:ℂ)‖^2)
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (pa : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x:ℂ)‖ ≤ A)
    (tb : ∀ x : ℝ, |x| ≤ 1 → ‖t.eval (x:ℂ)‖ ≤ B) :
    4 ≤ A*B := by
  let a := ‖p.coeff q‖
  let b := ‖t.coeff q‖
  let z := (2:ℝ)^(q-1)
  have top : a*b = z^2 := sine_product_top hq hp ht he
  have hz : 0 < z := by unfold z; positivity
  have hp0 : 0 ≤ a := norm_nonneg _
  have ht0 : 0 ≤ b := norm_nonneg _
  have hab : 0 < a*b := by rw [top]; positivity
  let D := C (b*B) * aligned p q + C (a*A) * aligned t q
  have degree : D.natDegree ≤ q :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (aligned_degree hp))
      ((natDegree_C_mul_le _ _).trans (aligned_degree ht)))
  have grid (i : ℕ) (_hi : i ≤ q) : |D.eval (node q i)| ≤ (a*b)*(A*B) := by
    have hx : |node q i| ≤ 1 := Real.abs_cos_le_one _
    have xp := aligned_bound p q (node q i)
    have xt := aligned_bound t q (node q i)
    dsimp only [D]
    rw [eval_add, eval_mul, eval_C, eval_mul, eval_C]
    apply (abs_add_le _ _).trans
    rw [abs_mul (b*B) _, abs_mul (a*A) _, abs_of_nonneg (show 0 ≤ b*B by positivity),
      abs_of_nonneg (show 0 ≤ a*A by positivity)]
    have h := add_le_add (mul_le_mul_of_nonneg_left xp (show 0 ≤ b*B by positivity))
      (mul_le_mul_of_nonneg_left xt (show 0 ≤ a*A by positivity))
    refine h.trans ?_
    change b*B * (a * _) + a*A * (b * _) ≤ _
    rcases mag_grid hq he i with e|e
    · rw [e, mul_zero, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (tb _ hx) ht0) (show 0 ≤ a*A by positivity)).trans_eq (by ring)
    · rw [e, mul_zero, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pa _ hx) hp0) (show 0 ≤ b*B by positivity)).trans_eq (by ring)
  have bound := (le_abs_self _).trans (node_coeff_bound hq D degree grid)
  dsimp only [D] at bound
  rw [coeff_add, coeff_C_mul, coeff_C_mul, aligned_top, aligned_top] at bound
  have lin : a*B + b*A ≤ A*B*z := by
    apply (mul_le_mul_left hab).mp
    calc
      _ = b*B*a^2 + a*A*b^2 := by ring
      _ ≤ (a*b)*(A*B)*z := bound
      _ = _ := by ring
  have quad := pow_le_pow_left₀ (by positivity) lin 2
  have h4 : 4*(A*B*z^2) ≤ (A*B)*(A*B*z^2) := by
    calc
      _ = (a*B+b*A)^2 - (a*B-b*A)^2 := by rw [← top]; ring
      _ ≤ (A*B*z)^2 := (sub_le_self _ (sq_nonneg _)).trans quad
      _ = _ := by ring
  exact (mul_le_mul_right (show 0 < A*B*z^2 by positivity)).mp h4

/-- Prices from positive upper bounds on the two amplitude norms. -/
def sinePrices (q : ℕ) : Set ℝ := {r | ∃ (p t : ℂ[X]) (A B : ℝ),
    p.natDegree ≤ q ∧ t.natDegree ≤ q ∧
    (∀ x : ℝ, (sineSquare q).eval x = ‖p.eval (x:ℂ)‖^2 * ‖t.eval (x:ℂ)‖^2) ∧
    0 < A ∧ 0 < B ∧
    (∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x:ℂ)‖ ≤ A) ∧
    (∀ x : ℝ, |x| ≤ 1 → ‖t.eval (x:ℂ)‖ ≤ B) ∧ A*B = r}

/-- The balanced price for the normalized square (1−T_q²)² is exactly four. -/
theorem sine_optimum {q : ℕ} (hq : 0 < q) : IsLeast (sinePrices q) 4 := by
  constructor
  · let P := (cheb q).map Complex.ofRealHom
    have deg : P.natDegree ≤ q := natDegree_map_le.trans (cheb_top q).1
    have ev (x : ℝ) : P.eval (x : ℂ) = (((cheb q).eval x : ℝ) : ℂ) := by
      change ((cheb q).map Complex.ofRealHom).eval (Complex.ofRealHom x) =
        Complex.ofRealHom ((cheb q).eval x)
      rw [eval_map, eval₂_at_apply]
    have evp (x : ℝ) : ‖((1:ℂ[X])+P).eval (x:ℂ)‖ = |1+(cheb q).eval x| := by
      rw [eval_add, eval_one, ev, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs]
    have evm (x : ℝ) : ‖((1:ℂ[X])-P).eval (x:ℂ)‖ = |1-(cheb q).eval x| := by
      rw [eval_sub, eval_one, ev, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
    refine ⟨1+P,1-P,2,2,(natDegree_add_le _ _).trans (max_le (by simp) deg),
      (natDegree_sub_le _ _).trans (max_le (by simp) deg),?_,by norm_num,by norm_num,
      ?_,?_,by norm_num⟩
    · intro x
      rw [sineSquare, eval_pow, eval_sub, eval_pow, eval_one, evp, evm, sq_abs, sq_abs]
      ring
    · intro x hx
      rw [evp]
      exact (abs_add_le _ _).trans (by linarith [bounded q x hx, (show |(1:ℝ)| = 1 by norm_num)])
    · intro x hx
      rw [evm]
      exact (abs_sub _ _).trans (by linarith [bounded q x hx, (show |(1:ℝ)| = 1 by norm_num)])
  · rintro _ ⟨p,t,A,B,hp,ht,he,ha,hb,pa,tb,rfl⟩
    exact grid_price hq hp ht he ha hb pa tb


/-- The response has degree exactly 4q and attains its uniform upper bound. -/
theorem sine_normalized {q : ℕ} (hq : 0 < q) :
    (sineSquare q).natDegree = 4*q ∧
    (∀ x, 0 ≤ (sineSquare q).eval x) ∧
    (∀ x : ℝ, |x| ≤ 1 → (sineSquare q).eval x ≤ 1) ∧
    ∃ x : ℝ, |x| ≤ 1 ∧ (sineSquare q).eval x = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := (cheb_top q).1
    have hh : (1-(cheb q)^2).natDegree ≤ q+q := by
      apply (natDegree_sub_le _ _).trans
      rw [sq]
      exact max_le (by simp) (natDegree_mul_le.trans (Nat.add_le_add hd hd))
    refine le_antisymm ?_ ?_
    · rw [sineSquare, sq]
      exact natDegree_mul_le.trans ((Nat.add_le_add hh hh).trans (by omega))
    · by_contra! bad
      have zero := coeff_eq_zero_of_natDegree_lt
        (show (sineSquare q).natDegree < (q+q)+(q+q) by omega)
      rw [sine_top hq] at zero
      exact (by positivity : (0:ℝ) < (2^(q-1))^2 * (2^(q-1))^2).ne' zero
  · intro x
    rw [sineSquare, eval_pow]
    exact sq_nonneg _
  · intro x hx
    rw [sineSquare, eval_pow, eval_sub, eval_one, eval_pow]
    have h : ((cheb q).eval x)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀
        (abs_nonneg _) (bounded q x hx) 2
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h)
      (sub_le_self _ (sq_nonneg _)) 2).trans (by norm_num)
  · let θ := (Real.pi/2)/(q:ℝ)
    have hz : (cheb q).eval (Real.cos θ) = 0 := by
      rw [ceval, show (q:ℝ)*θ = Real.pi/2 by unfold θ; field_simp; ring, Real.cos_pi_div_two]
    refine ⟨Real.cos θ, Real.abs_cos_le_one _, ?_⟩
    rw [sineSquare, eval_pow, eval_sub, eval_pow, hz]
    norm_num

def sineU (q : ℕ) : ℝ[X] := Chebyshev.U ℝ ((q:ℤ)-1)

private lemma sineU_step (n : ℕ) :
    sineU (n+1) = X*sineU n + cheb n := by
  have h := Chebyshev.U_eq_X_mul_U_add_T ℝ ((n:ℤ)-1)
  simpa [sineU,cheb] using h

private lemma sineT_step (n : ℕ) :
    cheb (n+1) = X*cheb n - (1-X^2)*sineU n := by
  have h := Chebyshev.T_eq_X_mul_T_sub_pol_U ℝ ((n:ℤ)-1)
  rw [show (n:ℤ)-1+2 = n+1 by omega, sub_add_cancel] at h
  simpa [cheb, sineU] using h

private lemma sineU_bound (q : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |(sineU q).eval x| ≤ (q:ℝ) := by
  induction q with
  | zero => simp [sineU, Chebyshev.U_neg_one]
  | succ n ih =>
    rw [sineU_step, eval_add, eval_mul, eval_X, Nat.cast_succ]
    refine (abs_add_le _ _).trans (add_le_add ?_ (bounded n x hx))
    rw [abs_mul]
    exact (mul_le_mul hx ih (abs_nonneg _) zero_le_one).trans (by simp)

private lemma sineU_degree (n : ℕ) : (sineU (n+1)).natDegree ≤ n := by
  induction n with
  | zero => simp [sineU]
  | succ n ih =>
    rw [sineU_step (n+1)]
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans
      (by rw [natDegree_X]; omega)) (cheb_top _).1

private lemma pythagoras (q : ℕ) :
    (cheb q)^2 + (1-X^2)*(sineU q)^2 = 1 := by
  induction q with
  | zero => simp [sineU, cheb, Chebyshev.U_neg_one]
  | succ n ih =>
    rw [sineU_step, sineT_step]
    calc
      _ = (cheb n)^2 + (1-X^2)*(sineU n)^2 := by ring
      _ = 1 := ih

/-- The explicit factors (1±X)U_{q−1} achieve the indicated endpoint
norms. Their grouping in sorted order is a separate claim. -/
theorem sine_split {q : ℕ} (hq : 0 < q) :
    let f : ℝ[X] := (1+X)*sineU q
    let g : ℝ[X] := (1-X)*sineU q
    f.natDegree ≤ q ∧ g.natDegree ≤ q ∧ (f*g)^2 = sineSquare q ∧
    (∀ x : ℝ, |x| ≤ 1 → |f.eval x| ≤ 2*q ∧ |g.eval x| ≤ 2*q) ∧
    |f.eval 1| * |g.eval (-1)| = 4*(q:ℝ)^2 := by
  dsimp only
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have d := sineU_degree n
  have a : ((1:ℝ[X])+X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  have b : ((1:ℝ[X])-X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨natDegree_mul_le.trans ((Nat.add_le_add a d).trans (by omega)),
      natDegree_mul_le.trans ((Nat.add_le_add b d).trans (by omega)),?_,?_,?_⟩
  · have h := pythagoras (n+1)
    rw [sineSquare, show 1-(cheb (n+1))^2 = (1-X^2)*(sineU (n+1))^2 from
      sub_eq_of_eq_add' h.symm]
    ring
  · intro x hx
    rw [eval_mul, eval_add, eval_one, eval_X, eval_mul, eval_sub, eval_one, eval_X,
      abs_mul, abs_mul]
    have d' := sineU_bound (n+1) x hx
    exact ⟨mul_le_mul ((abs_add_le _ _).trans (by norm_num; linarith)) d'
               (abs_nonneg _) (by norm_num),
           mul_le_mul ((abs_sub _ _).trans (by norm_num; linarith)) d'
               (abs_nonneg _) (by norm_num)⟩
  · rw [eval_mul, eval_add, eval_one, eval_X, eval_mul, eval_sub, eval_one, eval_X,
        sineU, Nat.cast_succ, add_sub_cancel_right, Chebyshev.U_eval_one,
        Chebyshev.U_eval_neg_one]
    push_cast
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1+1),
      abs_of_pos (show (0:ℝ) < (n:ℝ)+1 by positivity)]
    rw [← Int.cast_abs, Int.abs_negOnePow]
    norm_num
    ring

end Tradeoffs
