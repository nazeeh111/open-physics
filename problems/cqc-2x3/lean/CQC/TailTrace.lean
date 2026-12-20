import CQC.Holevo

/-! A dual potential for the spectral trace bound. The change of
orthonormal basis enters by its doubly stochastic table of squared overlaps. -/

noncomputable section
namespace CQC.Tail
open Finset CQC.Entropy
open scoped InnerProductSpace

def pot (p t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => pot p t i + p i * (t i - t (i+1))

theorem between {p t : ℕ → ℝ} (hp : Antitone p) (ht : Antitone t)
    {i j : ℕ} (h : i ≤ j) :
    p j * (t i-t j) ≤ pot p t j - pot p t i ∧
    pot p t j - pot p t i ≤ p i * (t i-t j) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h h' =>
    have u := Nat.le_succ j
    have low := mul_le_mul_of_nonneg_right (hp u) (sub_nonneg.mpr (ht (h.trans u)))
    have high := mul_le_mul_of_nonneg_right (hp h) (sub_nonneg.mpr (ht u))
    rw [pot]
    constructor
    · linarith only [h'.1,low]
    · linarith only [h'.2,high]

theorem point_dual {p t : ℕ → ℝ} (hp : Antitone p) (ht : Antitone t)
    (i j : ℕ) :
    p i*t j ≤ p i*t i + pot p t i - pot p t j := by
  rcases le_total i j with h|h
  · linarith only [(between hp ht h).2]
  · linarith only [(between hp ht h).1]

variable {n : ℕ}

def hold (p : Fin (n+1) → ℝ) (i : ℕ) := p ⟨min i n,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem hold_at (p : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    hold p i.val = p i := by
  have e : min i.val n = i.val := min_eq_left (Nat.le_of_lt_succ i.isLt)
  unfold hold
  exact congrArg p (Fin.ext e)

theorem hold_anti {p : Fin (n+1) → ℝ} (hp : Antitone p) : Antitone (hold p) := by
  intro i j h
  apply hp
  exact min_le_min_right n h

theorem rearrange {p t : Fin (n+1) → ℝ} (hp : Antitone p) (ht : Antitone t)
    {w : Fin (n+1) → Fin (n+1) → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1) :
    ∑ j, (∑ i, p i * w i j) * t j ≤ ∑ i, p i * t i := by
  let b := fun i : Fin (n+1) => pot (hold p) (hold t) i.val
  have h : ∀ i j, p i * w i j * t j ≤
      (p i*t i + b i)*w i j - b j*w i j := by
    intro i j
    have d := point_dual (hold_anti hp) (hold_anti ht) i.val j.val
    rw [hold_at,hold_at,hold_at] at d
    change p i*t j ≤ p i*t i + b i - b j at d
    linarith only [mul_le_mul_of_nonneg_right d (hw i j)]
  simp only [sum_mul]
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))).trans_eq ?_
  simp only [sum_sub_distrib,← mul_sum,hr,mul_one]
  rw [sum_comm (f:=fun i j => b j*w i j)]
  simp only [← mul_sum,hc,mul_one,sum_add_distrib,add_sub_cancel_right]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem trace_bound (U V : OrthonormalBasis (Fin (n+1)) ℂ E)
    {p t : Fin (n+1) → ℝ} (hp : Antitone p) (ht : Antitone t) :
    ∑ j, born V U p j * t j ≤ ∑ i, p i * t i := by
  apply rearrange hp ht (w:=fun i j => ‖⟪V j,U i⟫_ℂ‖^2)
  · exact fun _ _ => sq_nonneg _
  · intro i
    simp only [V.sum_sq_norm_inner,U.orthonormal.1,one_pow]
  · intro j
    simp only [norm_inner_symm (V j), U.sum_sq_norm_inner,V.orthonormal.1,one_pow]

end CQC.Tail
