import CQC.RigidControl

/-! Recover the weighted variance by summing the three pair estimates.
The weights are the squared column lengths, including zero columns. -/
noncomputable section
namespace CQC.Cover.Columns
set_option maxHeartbeats 1600000

def spread (T : M3) (a : Fin 3 → ℝ) : ℝ :=
  (∑ i, mass T i * a i^2) - (∑ i, mass T i * a i)^2

def cost (T : M3) (a : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  mass T i * mass T j * (a i - a j)^2

theorem expand (T : M3) (a : Fin 3 → ℝ) (hn : ∑ i, mass T i = 1) :
    spread T a = cost T a 0 1 + cost T a 0 2 + cost T a 1 2 := by
  rw [spread,← one_mul (∑ i, mass T i * a i^2),← hn]
  simp only [Fin.sum_univ_three,cost]
  ring

theorem mass_one {T : M3} (hn : ∑ i, mass T i = 1) (j : Fin 3) : mass T j ≤ 1 := by
  rw [← hn]
  exact Finset.single_le_sum (f := mass T) (fun i _ => mass_nonneg T i) (Finset.mem_univ j)

variable {a : Fin 3 → ℝ} {V T : M3} {e d q h : ℝ} {i j k : Fin 3}

theorem to_cost (hn : ∑ i, mass T i = 1)
    (hq : 0 ≤ q) {w : ℝ} (hc : |a i-a j| * q * size T i ≤ w) :
    q^2 * cost T a i j ≤ w^2 := by
  have g := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (abs_nonneg _) hq) (size_nonneg T i)) hc 2
  rw [mul_pow,mul_pow,sq_abs] at g
  have m := (mul_le_of_le_one_right (mass_nonneg T i) (mass_one hn j)).trans (mass_le T i)
  unfold cost
  linarith only [g,mul_le_mul_of_nonneg_left m (mul_nonneg (sq_nonneg q) (sq_nonneg (a i-a j)))]

theorem two (hv : Flat V q h) (hc : EntryBounds a V T e d)
    (hn : ∑ i, mass T i = 1) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    q^2 * cost T a i j ≤ (6*e + 9*(q*d))^2 := by
  rcases pair hv hc ij ik jk with z|z
  · exact to_cost hn hv.q0 z
  rw [abs_sub_comm] at z
  rw [show cost T a i j = cost T a j i by unfold cost;ring]
  exact to_cost hn hv.q0 z

theorem three (hv : Flat V q h) (hc : EntryBounds a V T e d)
    (hn : ∑ i, mass T i = 1) :
    q^2 * spread T a ≤ 3 * (6*e + 9*(q*d))^2 := by
  have h₁ := two (i := 0) (j := 1) (k := 2) hv hc hn (by decide) (by decide) (by decide)
  have h₂ := two (i := 0) (j := 2) (k := 1) hv hc hn (by decide) (by decide) (by decide)
  have h₃ := two (i := 1) (j := 2) (k := 0) hv hc hn (by decide) (by decide) (by decide)
  rw [expand T a hn]
  linarith only [h₁,h₂,h₃]

end CQC.Cover.Columns
#print axioms CQC.Cover.Columns.expand
#print axioms CQC.Cover.Columns.mass_one
#print axioms CQC.Cover.Columns.to_cost
#print axioms CQC.Cover.Columns.two
#print axioms CQC.Cover.Columns.three
