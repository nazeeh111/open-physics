import PQSP.Profile

/-! Algebra of charge transfers and independent rounding of prefix cosets.
The analytic estimates for logarithmic potentials are separate. -/

noncomputable section
namespace PQSP.Contacts
open Finset

section energy
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
variable (symm : ∀ x y, B x y = B y x)
include symm

/-- The quadratic form includes any diagonal penalty. -/
theorem expand (x v : V) (t : ℝ) :
    B (x + t • v) (x + t • v) =
      B x x + 2*t*B x v + t^2*B v v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, symm v x]
  ring

/-- No decrease in either of the two integer directions bounds the
difference of the contact derivatives. -/
theorem transfer (x u v : V)
    (h : ∀ t : ℝ, |t| = 2 →
      B x x ≤ B (x + t • (u - v)) (x + t • (u - v))) :
    |B x u - B x v| ≤ B (u - v) (u - v) := by
  have l := h 2 (by norm_num)
  have r := h (-2) (by norm_num)
  rw [expand B symm, map_sub (B x)] at l r
  exact abs_le.mpr (by constructor <;> linarith)

/-- On a free class every real move is admissible. -/
theorem free (x u v : V)
    (h : ∀ t : ℝ, B x x ≤ B (x + t • (u - v)) (x + t • (u - v))) :
    B x u = B x v := by
  let d := B x (u-v)
  let q := B (u-v) (u-v)
  let a := |q|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 2*a-q > 0 := by dsimp [a]; linarith [le_abs_self q, abs_nonneg q]
  have aux := h (-d/a)
  rw [expand B symm] at aux
  have hs : 0 ≤ 2*(-d/a)*d + (-d/a)^2*q := by
    dsimp [d, q] at *
    linarith
  have he : (2*(-d/a)*d + (-d/a)^2*q)*a^2 = -(d^2)*(2*a-q) := by
    field_simp
    ring
  have dz : d = 0 := by
    by_contra hne
    have hh := mul_nonneg hs (sq_nonneg a)
    rw [he, neg_mul] at hh
    exact (not_lt_of_ge hh) (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hne) hz))
  exact sub_eq_zero.mp ((map_sub (B x) u v).symm.trans dz)

/-- A base sign σ can be flipped, sending the compensating load to u.
The derivative convention here is minus the logarithmic potential. -/
theorem flip (x b u : V) (σ : ℝ) (hs : σ^2 = 1)
    (h : B x x ≤ B (x + (-2*σ) • (b-u)) (x + (-2*σ) • (b-u))) :
    σ * (B x b - B x u) ≤ B (b-u) (b-u) := by
  rw [expand B symm, map_sub (B x), mul_pow, hs] at h
  linarith
end energy

section rounding
variable {ι : Type*} [DecidableEq ι]

/-- Every coset modulo two contains representatives of both weak
signs in the open interval (-2,2). -/
lemma coset (x : ℝ) :
    (∃ k : ℤ, 0 ≤ x + 2*k ∧ x + 2*k < 2) ∧
    (∃ k : ℤ, -2 < x + 2*k ∧ x + 2*k ≤ 0) := by
  constructor
  · refine ⟨-⌊x/2⌋, ?_⟩
    push_cast
    constructor <;> linarith [Int.floor_le (x/2), Int.lt_floor_add_one (x/2)]
  · refine ⟨⌊-x/2⌋, ?_⟩
    constructor <;> linarith [Int.floor_le (-x/2), Int.lt_floor_add_one (-x/2)]

def err (m : ℕ → ℝ) (u : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((u i : ℝ) - m i)

def moment (m : ℕ → ℝ) (u : ℕ → ℤ) (c : ℕ → ι)
    (w : ℕ → ℝ) (a : ι) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if c i = a then err m u (i+1)*w i else 0

theorem prefixes (m : ℕ → ℝ) (p : ℕ → ℤ) (c : ℕ → ι)
    (w : ℕ → ℝ) (L : ι → ℝ) (hL : ∀ a, 0 ≤ L a)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L (c i)) (n : ℕ) :
    ∃ k : ℕ → ℤ, let u := fun i => p i + 2*k i
      ∀ j ≤ n, |err m u j| < 2 ∧ ∀ a, |moment m u c w a j| ≤ 2*L a := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro u j hj
    have h : j = 0 := by omega
    simp [h, err, moment, hL]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    let v := fun i => p i + 2*k i
    let x := err m v n + p n - m n
    let y := moment m v c w (c n) n
    have hy : |y| ≤ 2*L (c n) := (hk n le_rfl).2 (c n)
    have pick : ∃ z : ℤ, |x+2*z| < 2 ∧ |y+(x+2*z)*w n| ≤ 2*L (c n) := by
      obtain ⟨hw₀,hw₁⟩ := hw n
      rcases abs_le.mp hy with ⟨hy₀,hy₁⟩
      by_cases h : y ≤ 0
      · obtain ⟨z,h₀,h₁⟩ := (coset x).1
        refine ⟨z, by rwa [abs_of_nonneg h₀], abs_le.mpr ⟨?_,?_⟩⟩
        · exact hy₀.trans (le_add_of_nonneg_right (mul_nonneg h₀ hw₀))
        · linarith [mul_le_mul_of_nonneg_right h₁.le hw₀]
      · obtain ⟨z,h₀,h₁⟩ := (coset x).2
        refine ⟨z, by rw [abs_of_nonpos h₁]; linarith, abs_le.mpr ⟨?_,?_⟩⟩
        · linarith [mul_le_mul_of_nonneg_right h₀.le hw₀]
        · linarith [mul_nonpos_of_nonpos_of_nonneg h₁ hw₀]
    obtain ⟨z,hz,hm⟩ := pick
    let l : ℕ → ℤ := fun i => if i = n then z else k i
    let u := fun i => p i + 2*l i
    have eq (j : ℕ) (hj : j ≤ n) : err m u j = err m v j := by
      apply sum_congr rfl
      intro i hi
      have h : i < n := lt_of_lt_of_le (mem_range.mp hi) hj
      simp [u,v,l,h.ne]
    have eqm (a : ι) (j : ℕ) (hj : j ≤ n) :
        moment m u c w a j = moment m v c w a j := by
      apply sum_congr rfl
      intro i hi
      rw [eq (i+1) (lt_of_lt_of_le (mem_range.mp hi) hj)]
    have endval : err m u (n+1) = x + 2*z := by
      rw [err, sum_range_succ, ← err, eq n le_rfl]
      simp [x,u,l]
      ring
    refine ⟨l, ?_⟩
    intro _ j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · refine ⟨by rw [show err m (fun i => p i + 2*l i) (n+1) = _ from endval]; exact hz, ?_⟩
      intro a
      change |moment m u c w a (n+1)| ≤ _
      rw [moment, sum_range_succ, ← moment, eqm a n le_rfl, endval]
      by_cases ha : c n = a
      · subst a
        rw [if_pos rfl]
        exact hm
      · rw [if_neg ha, add_zero]
        exact (hk n le_rfl).2 a
    · have h : j ≤ n := Nat.le_of_lt_succ hlt
      change |err m u j| < 2 ∧ ∀ a, |moment m u c w a j| ≤ _
      rw [eq j h]
      exact ⟨(hk j h).1, fun a => (eqm a j h).symm ▸ (hk j h).2 a⟩

/-- The exact total follows from the strict prefix bound and the
given parity. No integrality is required of the individual targets. -/
theorem round (m : ℕ → ℝ) (p : ℕ → ℤ) (c : ℕ → ι)
    (w : ℕ → ℝ) (L : ι → ℝ) (hL : ∀ a, 0 ≤ L a)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ L (c i)) (n : ℕ)
    (ht : ∃ z : ℤ, err m p n = 2*z) :
    ∃ k : ℕ → ℤ, let u := fun i => p i + 2*k i
      err m u n = 0 ∧ (∀ j ≤ n, |err m u j| < 2 ∧
        ∀ a, |moment m u c w a j| ≤ 2*L a) ∧
        ∀ i < n, |(u i : ℝ) - m i| < 4 := by
  obtain ⟨k,hk⟩ := prefixes m p c w L hL hw n
  let u := fun i => p i + 2*k i
  refine ⟨k, ?_⟩
  change err m u n = 0 ∧ _
  refine ⟨?_,hk,?_⟩
  · obtain ⟨z,hz⟩ := ht
    have h : err m u n = 2*((z + ∑ i ∈ range n, k i : ℤ) : ℝ) := by
      push_cast
      rw [mul_add, ← hz, mul_sum, err, err, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp [u]
      ring
    have h' : |err m u n| < 2 := (hk n le_rfl).1
    rw [h] at h' ⊢
    rcases abs_lt.mp h' with ⟨h₀,h₁⟩
    have hz₀ : -1 < z + ∑ i ∈ range n, k i := by exact_mod_cast (show (-1:ℝ) < ((z + ∑ i ∈ range n, k i : ℤ):ℝ) by linarith)
    have hz₁ : z + ∑ i ∈ range n, k i < 1 := by exact_mod_cast (show ((z + ∑ i ∈ range n, k i : ℤ):ℝ) < 1 by linarith)
    rw [show z + ∑ i ∈ range n, k i = 0 by omega]
    norm_num
  · intro i hi
    have h₀ : |err m u i| < 2 := (hk i hi.le).1
    have h₁ : |err m u (i+1)| < 2 := (hk (i+1) hi).1
    rw [err, sum_range_succ, ← err] at h₁
    change |(u i : ℝ) - m i| < 4
    rw [abs_lt] at h₀ h₁ ⊢
    constructor <;> linarith

end rounding
end PQSP.Contacts
