import CQC.Holevo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Mutual information is convex under mixing of channels with a common
input distribution. This proof permits zero weights, empty outcomes and
arbitrary finite index sets. -/
noncomputable section
namespace CQC.Trine.Mix
open Finset Real CQC.Entropy
set_option maxHeartbeats 2500000

def rel (u v : ℝ) := u*(log u-log v)

theorem tangent {u v r : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hr : 0 < r) :
    u*(log r+1)-v*r ≤ rel u v := by
  rcases hu.eq_or_lt with h|h
  · subst u
    simpa [rel] using mul_nonneg hv hr.le
  have hp := h.trans_le hv
  have p := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp hr) h)
  rw [Real.log_div (mul_pos hp hr).ne' h.ne', Real.log_mul hp.ne' hr.ne'] at p
  have q := mul_le_mul_of_nonneg_left p h.le
  rw [mul_sub u (v*r/u),mul_div_cancel₀ _ h.ne'] at q
  unfold rel
  linarith only [q]

variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]

theorem log_sum {w u v : K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, u k ≤ v k) :
    rel (∑ k, w k*u k) (∑ k, w k*v k) ≤ ∑ k, w k*rel (u k) (v k) := by
  have nn : ∀ k ∈ univ, 0 ≤ w k*u k := fun k _ => mul_nonneg (hw k) (hu k)
  rcases (sum_nonneg nn).eq_or_lt with h|h
  · have e := (sum_eq_zero_iff_of_nonneg nn).mp h.symm
    rw [← h,rel,zero_mul]
    exact sum_nonneg (fun k hk => by rw [rel,← mul_assoc,e k hk,zero_mul])
  let p := ∑ k, w k*u k
  let q := ∑ k, w k*v k
  have hq : 0 < q := h.trans_le (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hv k) (hw k))
  let r := p/q
  have hr : 0 < r := div_pos h hq
  have a : ∑ k, w k*(u k*(log r+1)-v k*r) ≤ ∑ k, w k*rel (u k) (v k) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (tangent (hu k) (hv k) hr) (hw k)
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at a
  change p*(log r+1)-q*r ≤ _ at a
  change rel p q ≤ _
  rw [show q*r=p from mul_div_cancel₀ _ hq.ne',show log r=log p-log q from
    Real.log_div h.ne' hq.ne'] at a
  rw [show rel p q = p*(log p-log q+1)-p by rw [rel]; ring]
  exact a

theorem info (P : I → J → ℝ) :
    information P = entropy (secondMarg P)+∑ i, ∑ j, rel (P i j) (firstMarg P i) := by
  simp only [information,entropy,rel,mul_sub,sum_sub_distrib,← sum_mul,
    firstMarg,sum_neg_distrib]
  ring

/-- The second variable is common to the mixture. -/
theorem common {w : K → ℝ} (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k=1)
    (P : K → I → J → ℝ) (hn : ∀ k i j, 0 ≤ P k i j)
    (d : J → ℝ) (hd : ∀ k, secondMarg (P k)=d) :
    information (fun i j => ∑ k, w k*P k i j) ≤ ∑ k, w k*information (P k) := by
  let T := fun i j => ∑ k, w k*P k i j
  have h₁ (i : I) : firstMarg T i = ∑ k, w k*firstMarg (P k) i := by
    unfold T firstMarg
    rw [sum_comm]
    simp only [mul_sum]
  have h₂ : secondMarg T = d := by
    funext j
    change (∑ i, ∑ k, w k*P k i j)=d j
    rw [sum_comm]
    simp only [← mul_sum]
    change (∑ k, w k*secondMarg (P k) j)=d j
    simp only [hd,← sum_mul,hs,one_mul]
  change information T ≤ _
  simp only [info,h₂,hd,mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
  apply add_le_add le_rfl
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset I))]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset J))]
  apply sum_le_sum
  intro j _
  rw [h₁]
  exact log_sum hw (fun k => hn k i j)
    (fun k => single_le_sum (fun l _ => hn k i l) (mem_univ j))

#print axioms tangent
#print axioms log_sum
#print axioms info
#print axioms common
end CQC.Trine.Mix
