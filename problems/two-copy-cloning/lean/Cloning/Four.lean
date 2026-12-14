import Cloning.Probability
import Mathlib.Tactic.NoncommRing

/-! # Comparison of four accepting projectors

The argument is the weighted comparison of Naig and Fenner. We work
directly with a density matrix, including the case of a mixed state. -/

namespace Cloning.Game
open Matrix
noncomputable section
variable {I : Type*} [Fintype I]

def avg (d M : Mat I) := (M * d).trace.re

lemma avg_add (d P Q : Mat I) : avg d (P + Q) = avg d P + avg d Q := by
  simp [avg, Matrix.add_mul]

lemma avg_sub (d P Q : Mat I) : avg d (P - Q) = avg d P - avg d Q := by
  simp [avg, Matrix.sub_mul]

lemma avg_scale (d P : Mat I) (a : ℝ) : avg d (a • P) = a * avg d P := by
  rw [avg, avg, Matrix.smul_mul, trace_smul, Complex.real_smul]
  simp

lemma positive_avg {d : Mat I} (hd : density d) (L : Mat I) :
    0 ≤ avg d (L * L.conjTranspose) := by
  have h := trace_nonnegative hd L.conjTranspose
  rw [conjTranspose_conjTranspose, Matrix.trace_mul_cycle] at h
  exact h

lemma variance [DecidableEq I] {d : Mat I} (hd : density d) {M : Mat I} (hm : M.conjTranspose = M) :
    avg d M ^ 2 ≤ avg d (M * M) := by
  have a := positive_avg hd (M - avg d M • (1 : Mat I))
  have hd1 : avg d 1 = 1 := by simp [avg, hd.2]
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hm, conjTranspose_one] at a
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, avg_scale, avg_sub, hd1] at a
  linarith only [a]

def cross (d P Q : Mat I) := avg d (P * Q + Q * P)

theorem compression_bound {d P Q A B : Mat I}
    (hd : density d) (hp : projection P) (hq : projection Q) (hb : projection B)
    (pa : P * A = P) (ap : A * P = P) (bq : B * Q = Q) (qb : Q * B = Q)
    {x y : ℝ} (hy : 0 < y) (h : A * B * A = (x*y) • A) :
    cross d P Q ≤ x * avg d P + y * avg d Q := by
  have hs : P * B * P = (x*y) • P := by
    calc
      _ = P * (A * B * A) * P := by
        rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, pa, Matrix.mul_assoc _ A, ap]
      _ = _ := by rw [h, Matrix.mul_smul, pa, Matrix.smul_mul, hp.2]
  have eq : (P * B - y • Q) * (P * B - y • Q).conjTranspose =
      (x*y) • P - y • (P * Q + Q * P) + y • y • Q := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, star_trivial, hp.1,
      hq.1, hb.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hq.2]
    rw [← Matrix.mul_assoc (P*B), Matrix.mul_assoc P B B, hb.2, hs, Matrix.mul_assoc P,
      bq, ← Matrix.mul_assoc Q, qb, smul_add]
    abel
  have h0 := positive_avg hd (P * B - y • Q)
  rw [eq, avg_add, avg_sub, avg_scale, avg_scale, avg_scale, avg_scale] at h0
  apply le_of_mul_le_mul_left _ hy
  unfold cross
  linarith only [h0]

def leftWeight : ℝ := (1 + Real.sqrt 65) / 16
def rightWeight : ℝ := (Real.sqrt 65 - 1) / 16

theorem weights :
    0 < leftWeight ∧ 0 < rightWeight ∧ leftWeight * rightWeight = 1/4 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65)
  have hr := Real.sqrt_nonneg (65:ℝ)
  unfold leftWeight rightWeight
  exact ⟨by positivity, by nlinarith, by linarith⟩

def originalUpper : ℝ := (11 + Real.sqrt 65)/32

theorem four_comparison [DecidableEq I] {d P Q R S : Mat I} (hd : density d)
    (hp : projection P) (hq : projection Q) (hr : projection R) (hs : projection S)
    (pq : cross d P Q ≤ leftWeight * avg d P + rightWeight * avg d Q)
    (pr : cross d P R ≤ leftWeight * avg d P + rightWeight * avg d R)
    (ps : cross d P S ≤ 1/4 * avg d P + 1/4 * avg d S)
    (qr : cross d Q R ≤ 1/2 * avg d Q + 1/2 * avg d R)
    (qs : cross d Q S ≤ rightWeight * avg d Q + leftWeight * avg d S)
    (rs : cross d R S ≤ rightWeight * avg d R + leftWeight * avg d S) :
    (1/4 : ℝ) * (avg d P + avg d Q + avg d R + avg d S) ≤ originalUpper := by
  let M := P + Q + R + S
  have symm : M.conjTranspose = M := by
    simp only [M, conjTranspose_add, hp.1, hq.1, hr.1, hs.1]
  have eq : M*M = M + (P*Q+Q*P) + (P*R+R*P) + (P*S+S*P) +
      (Q*R+R*Q) + (Q*S+S*Q) + (R*S+S*R) := by
    unfold M
    simp only [Matrix.add_mul,Matrix.mul_add,hp.2,hq.2,hr.2,hs.2]
    abel
  have h1 := variance hd symm
  rw [eq] at h1
  have h2 : avg d M = avg d P + avg d Q + avg d R + avg d S := by
    simp only [M, avg_add]
  have h3 : avg d M ^ 2 ≤ 4*originalUpper * avg d M := by
    simp only [avg_add, h2] at h1
    unfold leftWeight rightWeight cross at *
    simp only [avg_add] at pq pr ps qr qs rs
    rw [h2]
    unfold originalUpper
    linarith only [h1,pq,pr,ps,qr,qs,rs]
  rw [← h2]
  by_contra! bad
  have hu : 0 < originalUpper := by unfold originalUpper; positivity
  have z := mul_pos (show 0 < avg d M - 4*originalUpper by linarith)
    (show 0 < avg d M by linarith)
  linarith only [h3,z]

end
end Cloning.Game
