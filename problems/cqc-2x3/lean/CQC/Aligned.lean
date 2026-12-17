import CQC.RecoveryEnsemble
import Mathlib.Tactic.LinearCombination

/-! A loss bound by row minors. The two subnormalized states need
nonnegative real root pairings with the average in the measurement
basis. In particular this includes real nonnegative roots. -/

noncomputable section
namespace CQC.Entropy.Recovery
open Finset
open scoped InnerProductSpace ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem measured_aligned (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m)
    (hpair : ∀ i j, 0 ≤ pair (root Q U l i j) (root Q V m i j)) :
    let p := born Q U l
    let q := born Q V m
    let r := fun i => ratio (p i) (q i)
    (∑ i, ∑ j, ‖root Q U l i j - (r i : ℂ)*root Q V m i j‖^2) ≤
      quantumD U V l m - classicalD p q := by
  intro p q r
  have hr (i : I) : 0 ≤ r i := Real.sqrt_nonneg _
  let f := fun i j => ‖root Q U l i j - (r i : ℂ)*root Q V m i j‖^2
  have swap (i j : I) :
      ‖root Q U l i j - (r j : ℂ)*root Q V m i j‖^2 = f j i := by
    unfold f
    rw [← RCLike.norm_conj (root Q U l i j - (r j : ℂ)*root Q V m i j),
      map_sub,map_mul,Complex.conj_ofReal,root_conj,root_conj]
  refine le_trans ?_ (measurement_pairs Q U V hl hm hs)
  have hsplit : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, (f i j+f j i)/2 := by
    simp only [sum_add_distrib, ← sum_div]
    linarith only [sum_comm (s := (univ : Finset I)) (t := (univ : Finset I)) (f := f)]
  refine hsplit.le.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  rw [← swap i j]
  change (‖root Q U l i j - (r i : ℂ)*root Q V m i j‖^2 + _) / 2 ≤
    ‖root Q U l i j‖^2 + (r i^2+r j^2)/2*‖root Q V m i j‖^2 -
      2*mean (r i) (r j)*pair (root Q U l i j) (root Q V m i j)
  rw [pair_sq,pair_sq]
  linarith only [mul_le_mul_of_nonneg_right (mean_bounds (hr i) (hr j)).2 (hpair i j)]

private theorem four_terms (a b c d : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    2*s*‖a*b-c*d‖ ≤ s^2*(‖a‖^2+‖c‖^2)+‖b‖^2+‖d‖^2 := by
  have h := norm_sub_le (a*b) (c*d)
  rw [norm_mul, norm_mul] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs),
    sq_nonneg (s*‖a‖-‖b‖),sq_nonneg (s*‖c‖-‖d‖)]

theorem minor_cost (a b c d : Fin 2 → ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hrank : c 0*d 1=c 1*d 0) :
    2*s*‖a 0*b 1-a 1*b 0‖ ≤ s^2*((∑ j, ‖a j‖^2)+(∑ j, ‖d j‖^2)) +
      (∑ j, ‖a j-c j‖^2)+(∑ j, ‖b j-d j‖^2) := by
  have h : a 0*b 1-a 1*b 0 =
      (a 0*(b 1-d 1)-a 1*(b 0-d 0))+(d 1*(a 0-c 0)-d 0*(a 1-c 1)) := by
    linear_combination hrank
  rw [h]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 2*s)).trans ?_
  simp only [Fin.sum_univ_two]
  linarith only [four_terms (a 0) (b 1-d 1) (a 1) (b 0-d 0) hs,
    four_terms (d 1) (a 0-c 0) (d 0) (a 1-c 1) hs]

theorem minor_sum {a b c d : Fin 2 → Fin 2 → ℂ}
    (h : (∑ i, ∑ j, ‖a i j‖^2)+(∑ i, ∑ j, ‖d i j‖^2)=1)
    (hrank : ∀ i, c i 0*d i 1=c i 1*d i 0) :
    (∑ i, ‖a i 0*b i 1-a i 1*b i 0‖)^2 ≤
      (∑ i, ∑ j, ‖a i j-c i j‖^2)+(∑ i, ∑ j, ‖b i j-d i j‖^2) := by
  let s := ∑ i, ‖a i 0*b i 1-a i 1*b i 0‖
  have h0 : 0 ≤ s := sum_nonneg fun i _ => norm_nonneg _
  have h1 := sum_le_sum (s := univ) fun i _ => minor_cost (a i) (b i) (c i) (d i) h0 (hrank i)
  simp only [sum_add_distrib, ← mul_sum, h, mul_one] at h1
  unfold s at h1
  linarith only [h1]

theorem holevo_minors (Q : OrthonormalBasis (Fin 2) ℂ E)
    (V : OrthonormalBasis B ℂ E)
    (U : Fin 2 → OrthonormalBasis A ℂ E) {l : Fin 2 → A → ℝ} (hl : ∀ j a, 0 ≤ l j a)
    (ht : (∑ j, ∑ a, l j a)=1)
    (hV : born Q V (avgDiag V (fun j => U j) l) = secondMarg (table Q (fun j => U j) l))
    (hpair : ∀ j i k, 0 ≤ pair (root Q (U j) (l j) i k)
      (root Q V (avgDiag V (fun j => U j) l) i k)) :
    let m := avgDiag V (fun j => U j) l
    let p := table Q (fun j => U j) l
    let w := fun j => root Q (U j) (l j)
    mutualBits p + (∑ i, ‖w 0 i 0*w 1 i 1-w 0 i 1*w 1 i 0‖)^2 / Real.log 2
      ≤ bits m - conditionalBits l := by
  intro m p w
  have hm : ∀ b, 0 ≤ m b := fun b => sum_nonneg fun j _ => born_nonneg V _ (hl j) b
  let r := fun j i => ratio (p j i) (born Q V m i)
  let v := fun j i k => (r j i : ℂ) * root Q V m i k
  have hv (i : Fin 2) : ∑ k, ‖v 1 i k‖^2 = p 1 i := by
    simp only [v,norm_mul,mul_pow,← mul_sum,root_row Q V hm,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact ratio_mass (born_nonneg Q (U 1) (hl 1) i)
      (measured_support Q hm (avg_support V (fun j => U j) hl 1) i)
  have hnorm : (∑ i, ∑ k, ‖w 0 i k‖^2)+(∑ i, ∑ k, ‖v 1 i k‖^2)=1 := by
    simp only [hv, w, root_row Q (U 0) (hl 0)]
    change (∑ i, p 0 i) + (∑ i, p 1 i) = _
    rw [← Fin.sum_univ_two (fun j => ∑ i, p j i)]
    simp only [p,table,born_sum Q (U _).orthonormal,ht]
  have hrank (i : Fin 2) : v 0 i 0*v 1 i 1 = v 0 i 1*v 1 i 0 := by unfold v; ring
  have hminor := minor_sum (a:=w 0) (b:=w 1) (c:=v 0) (d:=v 1) hnorm hrank
  have hcost := sum_le_sum (s := (univ : Finset (Fin 2))) fun j _ =>
    measured_aligned Q (U j) V (hl j) hm (avg_support V (fun i => U i) hl j) (hpair j)
  have hbound := hcost.trans (ensemble_loss Q V U l hV).le
  rw [Fin.sum_univ_two] at hbound
  rw [add_comm, ← le_sub_iff_add_le,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  exact hminor.trans hbound

end CQC.Entropy.Recovery
