import Tradeoffs.Transfers
import Mathlib.Data.Finset.Lattice.Fold

/-! Pair envelopes and robust integer slopes in the endpoint estimate. -/

noncomputable section
open Finset
namespace Tradeoffs

variable {k : ℕ}

private theorem off_sum (i : Fin k) (c : ℝ) :
    (∑ j : Fin k, if j = i then 0 else c) = ((k:ℝ) - 1) * c := by
  calc
    _ = ∑ j : Fin k, (c - if j = i then c else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases h : j = i <;> simp [h]
    _ = _ := by simp [sum_sub_distrib]; ring

/-- The envelope in the paper multiplied by the number of bins. -/
def skewRow (A : Fin k → Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j, (A i j - A j i) / 2

theorem skew_total (A : Fin k → Fin k → ℝ) :
    (∑ i, skewRow A i) = 0 := by
  have eq : (∑ i, ∑ j, A i j) = ∑ i, ∑ j, A j i := sum_comm
  simp only [skewRow, div_eq_mul_inv, ← sum_mul, sum_sub_distrib]
  rw [eq,sub_self,zero_mul]

/-- Two probe penalties always pay for the common depth. -/
theorem pair_penalty {s a b X Y B : ℝ}
    (h : X + Y ≤ 2 * B - 2 * min a b) :
    X - 2 * max (s-a) 0 + (Y - 2 * max (s-b) 0) ≤ 2 * (B-s) := by
  have ha := le_max_left (s-a) (0:ℝ)
  have hb := le_max_left (s-b) (0:ℝ)
  have an := le_max_right (s-a) (0:ℝ)
  have bn := le_max_right (s-b) (0:ℝ)
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab] at h
    linarith
  · rw [min_eq_right hab] at h
    linarith

/-- Centered per-bin bound from simultaneous pair estimates. -/
theorem profile_room (A : Fin k → Fin k → ℝ) (z : Fin k → ℝ) (F s B : ℝ)
    (hz : ∑ i, z i = 0)
    (hzA : ∀ i j, i ≠ j → z i - z j ≤ A i j + F)
    (hp : ∀ i j, i ≠ j → A i j + A j i ≤ 2 * (B-s)) (i : Fin k) :
    (k:ℝ) * z i ≤ skewRow A i + ((k:ℝ)-1) * (B-(s-F)) := by
  have row : ∀ j : Fin k, z i - z j ≤ (A i j - A j i) / 2 +
      (if j = i then 0 else B-(s-F)) := by
    intro j
    by_cases h : j = i
    · simp [h]
    rw [if_neg h]
    linarith only [hzA i j (Ne.symm h),hp i j (Ne.symm h)]
  have t := sum_le_sum (s := univ) fun j _ => row j
  rw [sum_sub_distrib,sum_const,hz,sub_zero,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_add_distrib,off_sum] at t
  exact t

private theorem row_step (A C : Fin k → Fin k → ℝ) (g : ℝ)
    (h : ∀ i j, i ≠ j → C i j - A i j ≤ C j i - A j i + 2*g) (i : Fin k) :
    skewRow C i - skewRow A i ≤ ((k:ℝ)-1)*g := by
  rw [skewRow,skewRow,← sum_sub_distrib,← off_sum i g]
  apply sum_le_sum
  intro j _
  by_cases hi : j = i
  · simp [hi]
  rw [if_neg hi]
  linarith only [h i j (Ne.symm hi)]

/-- A nonincreasing matrix with Lipschitz constant two gives an
envelope with Lipschitz constant (k-1)/k after dividing by k. -/
theorem profile_step (A C : Fin k → Fin k → ℝ) (g : ℝ)
    (h : ∀ i j, i ≠ j → A i j - 2*g ≤ C i j ∧ C i j ≤ A i j) (i : Fin k) :
    |skewRow C i - skewRow A i| ≤ ((k:ℝ)-1)*g := by
  rw [abs_le]
  constructor
  · have r := row_step C A g (fun i j ij => by
      linarith only [(h i j ij).1,(h j i (Ne.symm ij)).2]) i
    linarith only [r]
  · exact row_step A C g (fun i j ij => by
      linarith only [(h i j ij).2,(h j i (Ne.symm ij)).1]) i

/-- Constant tests on the opposite side survive an individual transfer.
Their sum vanishes when the end slopes vanish. -/
theorem opposite_terms (u : ℕ → ℝ) (m : ℕ) (h : u 0 = u m) (c : ℝ) :
    (∑ j ∈ range m, (u j - u (j+1))*c) = 0 := by
  have e : (∑ j ∈ range m, (u j - u (j+1))) = u 0 - u m := by
    clear h
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  rw [← sum_mul,e,h,sub_self,zero_mul]

/-- Existence of feedback slopes with the stronger margin needed to
absorb both interpolation and the actual change at the endpoint. -/
theorem slope_choice (d E : Fin k → ℝ) (g H : ℝ) (hg : 0 < g) (hH : 4*g ≤ H)
    (ds : ∑ i, d i = 0) (es : ∑ i, E i = 0)
    (db : ∀ i, |d i| ≤ g) (eb : ∀ i, |E i| ≤ H) :
    ∃ u : Fin k → ℤ, realizable 6 u ∧ (∑ i, u i) = 0 ∧
      (∀ i, |u i| ≤ 6) ∧
      ∀ i, |E i + d i - g * u i| ≤ H-3*g := by
  have pos : 0 < H := by linarith
  let w := fun i => d i/g + 4*E i/H
  have zero : (∑ i, w i) = 0 := by
    unfold w
    simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum,ds,es,mul_zero,zero_mul,add_zero]
  obtain ⟨u,hs,he⟩ := round_balanced w zero
  have bound (i : Fin k) : |u i| ≤ 6 := by
    have four : |4 * E i / H| ≤ 4 := by
      rw [abs_div,abs_mul,abs_of_pos pos,abs_of_pos (by norm_num : (0:ℝ) < 4),
        div_le_iff₀ pos]
      exact mul_le_mul_of_nonneg_left (eb i) (by norm_num)
    have one : |d i / g| ≤ 1 := by
      rw [abs_div,abs_of_pos hg,div_le_iff₀ hg,one_mul]
      exact db i
    have lim : |w i| ≤ 5 :=
      (abs_add_le _ _).trans (by linarith only [one,four])
    have hw := abs_le.mp lim
    have herr := abs_lt.mp (he i)
    have lt : |(u i : ℝ)| < 6 := by
      rw [abs_lt]
      constructor <;> linarith
    have z : |u i| < 6 := by exact_mod_cast lt
    exact z.le
  refine ⟨u,decompose_transfer _ u hs (by simpa using bound),hs,bound,?_⟩
  intro i
  have gH : 0 ≤ 1 - 4*g/H := by
    rw [sub_nonneg,div_le_iff₀ pos,one_mul]
    exact hH
  have eq : E i + d i - g * (u i:ℝ) =
      (1-4*g/H)*E i + g*(w i-u i) := by
    unfold w
    field_simp
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg gH,abs_of_pos hg]
  calc
    _ ≤ (1-4*g/H)*H + g*1 := add_le_add
      (mul_le_mul_of_nonneg_left (eb i) gH)
      (mul_le_mul_of_nonneg_left (he i).le hg.le)
    _ = H-3*g := by field_simp; ring

/-- The error of the actual affine step with an endpoint jump b.
The bound also allows for the weaker numerical rounding margin. -/
theorem slope_interior {E d g H u t v b C : ℝ} (hg : 0 < g)
    (h0 : 0 ≤ t) (h1 : t ≤ g)
    (he : |E| ≤ H) (hd : |E + d - g*u| ≤ H - 5*g/2)
    (hl : |v| ≤ t) (hr : |d-v| ≤ g-t) (hb : |b| ≤ C) :
    |E + v - t*u + b| ≤ H - t/2 + C := by
  have ht : 0 ≤ g-t := sub_nonneg.mpr h1
  have eq : g * (E + v - t*u) =
      (g-t)*E + t*(E+d-g*u) + ((g-t)*v - t*(d-v)) := by ring
  refine (abs_add_le _ _).trans (add_le_add ?_ hb)
  apply le_of_mul_le_mul_left _ hg
  rw [show g * |E + v - t*u| = |g * (E + v - t*u)| by rw [abs_mul,abs_of_pos hg],eq]
  refine (abs_add_le _ _).trans ?_
  have e1 := abs_add_le ((g-t)*E) (t*(E+d-g*u))
  have e2 := abs_sub ((g-t)*v) (t*(d-v))
  rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg h0] at e1 e2
  refine (add_le_add e1 e2).trans ?_
  have a := mul_le_mul_of_nonneg_left he ht
  have c := mul_le_mul_of_nonneg_left hd h0
  have p := mul_le_mul_of_nonneg_left hl ht
  have q := mul_le_mul_of_nonneg_left hr h0
  nlinarith only [a,c,p,q,sq_nonneg t]

theorem slope_next {E d g H u b : ℝ} (hg : 0 ≤ g)
    (hd : |E + d - g*u| ≤ H - 5*g/2) (hb : |b| ≤ g) :
    |E + d - g*u + b| ≤ H :=
  (abs_add_le _ _).trans ((add_le_add hd hb).trans (by linarith))

/-- Skipping a gap grows one plus the total depth geometrically. -/
theorem skip_growth (s : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h0 : 0 ≤ s 0) (h : ∀ j, c*(1+s j) ≤ s (j+1)-s j) (m : ℕ) :
    (1+c)^m ≤ 1+s m := by
  induction m with
  | zero => rw [pow_zero]; linarith
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+c)).trans
      (by linarith only [h m])

section Probes

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Pairwise maximum with one side chosen for the depth penalty. -/
def probeCap (z : X → Fin k → ℝ) (F τ : X → ℝ) (s : ℝ) (i j : Fin k) : ℝ :=
  univ.sup' univ_nonempty (fun x => z x i - z x j - F x - 2*max (s-τ x) 0)

private theorem probe_value (z : X → Fin k → ℝ) (F τ : X → ℝ) (s : ℝ)
    (i j : Fin k) (x : X) :
    z x i - z x j - F x - 2*max (s-τ x) 0 ≤ probeCap z F τ s i j :=
  le_sup' (fun y => z y i - z y j - F y - 2*max (s-τ y) 0) (mem_univ x)

/-- The common-depth saving survives selection of different maximizing
probes. B includes the additive error in half the pair estimate. -/
theorem probe_room (z : X → Fin k → ℝ) (F τ : X → ℝ) (B : ℝ)
    (hz : ∀ x, ∑ i, z x i = 0)
    (hp : ∀ (i j : Fin k), i ≠ j → ∀ x y,
      (z x i - z x j) - (z y i - z y j) ≤
        2*B + F x + F y - 2*min (τ x) (τ y)) (x : X) (i : Fin k) :
    (k:ℝ)*z x i ≤ skewRow (probeCap z F τ (τ x)) i + ((k:ℝ)-1)*(B-(τ x-F x)) := by
  apply profile_room _ _ _ _ _ (hz x)
  · intro p q _
    have a := probe_value z F τ (τ x) p q x
    rw [sub_self,max_self] at a
    linarith only [a]
  · intro p q pq
    rw [← le_sub_iff_add_le]
    apply sup'_le
    intro u _
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply sup'_le
    intro v _
    rw [le_sub_iff_add_le,add_comm]
    apply pair_penalty
    linarith only [hp p q pq u v]

/-- The row of actual maxima has the required two-sided slope bound. -/
theorem probe_step (z : X → Fin k → ℝ) (F τ : X → ℝ) (s g : ℝ) (hg : 0 ≤ g)
    (i : Fin k) :
    |skewRow (probeCap z F τ (s+g)) i - skewRow (probeCap z F τ s) i| ≤
      ((k:ℝ)-1)*g := by
  apply profile_step
  intro p q _
  constructor
  · rw [sub_le_iff_le_add]
    apply sup'_le
    intro x _
    have a : max (s+g-τ x) 0 ≤ max (s-τ x) 0 + g := by
      apply max_le
      · linarith only [le_max_left (s-τ x) (0:ℝ)]
      · linarith only [hg,le_max_right (s-τ x) (0:ℝ)]
    linarith only [a,probe_value z F τ (s+g) p q x]
  · apply sup'_le
    intro x _
    have a : max (s-τ x) 0 ≤ max (s+g-τ x) 0 := by
      exact max_le_max (by linarith only [hg]) le_rfl
    linarith only [a,probe_value z F τ s p q x]

end Probes

end Tradeoffs
