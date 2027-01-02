import Aligned
import Attainment
import Votes

/-!
# Exact optimum and stability under errors in packet loads
-/

noncomputable section
open Finset
namespace Alignment

def loss (k : ℕ) (f g : ℕ → ℝ) : ℝ :=
  min (total k f) (total k g) - overlap k f g

def feasible (k : ℕ) (S : ℝ) : Set ℝ :=
  {v | ∃ f g, Ordered k f ∧ Ordered k g ∧ min (total k f) (total k g) ≤ S ∧
        loss k f g = v}

variable {k : ℕ} {S T R : ℝ} {f g : ℕ → ℝ}

theorem optimum (hk : 0 < k) (hS : 0 ≤ S) :
    IsGreatest (feasible k S) (E k S) := by
  constructor
  · obtain ⟨p,q,hp,hq,ep,eq,e⟩ := attained hk hS
    refine ⟨p,q,hp,hq,?_,?_⟩
    · rw [ep,eq,min_self]
    · rw [loss,ep,eq,min_self,e]
  · intro v hv
    obtain ⟨p,q,hp,hq,h,vh⟩ := hv
    rw [← vh]
    exact aligned_budget hk hp hq h

theorem E_shift (hk : 0 < k) (hT : 0 ≤ T) {c : ℝ}
    (hc : 0 ≤ c) (h : T*R ≤ T*S+c) :
    T * E k R ≤ T * E k S + c := by
  rcases le_total R S with a|a
  · exact (mul_le_mul_of_nonneg_left (E_mono hk a) hT).trans (le_add_of_nonneg_right hc)
  · linarith only [h,mul_le_mul_of_nonneg_left (E_step hk a) hT]

/-- The hypotheses compare the actual packet loads X and Y to
ordered normalized lists f and g. The error e can vary by packet.
The total may be rounded by b, and the budget by c. -/
theorem transfer (hk : 0 < k) (hf : Ordered k f) (hg : Ordered k g)
    (hT : 0 ≤ T) (X Y e : ℕ → ℝ) {b c : ℝ}
    (hX : ∀ i < k, T*f i-e i ≤ X i) (hY : ∀ i < k, T*g i-e i ≤ Y i)
    (ht : min (total k X) (total k Y) ≤ T*min (total k f) (total k g) + b)
    (hc : 0 ≤ c) (hS : T*min (total k f) (total k g) ≤ T*S+c) :
    loss k X Y ≤ T*E k S + (∑ i ∈ range k, e i) + b + c := by
  have v : ∑ i ∈ range k, (T*min (f i) (g i)-e i) ≤ overlap k X Y := by
    refine sum_le_sum ?_
    intro i hi
    exact le_min
      ((sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hT) _).trans
        (hX i (mem_range.mp hi)))
      ((sub_le_sub_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hT) _).trans
        (hY i (mem_range.mp hi)))
  rw [sum_sub_distrib,← mul_sum] at v
  change T*overlap k f g - _ ≤ _ at v
  have a := (mul_le_mul_of_nonneg_left (aligned hk hf hg) hT).trans (E_shift hk hT hc hS)
  unfold loss
  linarith only [a,v,ht]

theorem roundoff (hk : 0 < k) (hf : Ordered k f) (hg : Ordered k g)
    (hT : 0 ≤ T) (X Y : ℕ → ℝ) {e c : ℝ}
    (hX : ∀ i < k, T*f i-e ≤ X i) (hY : ∀ i < k, T*g i-e ≤ Y i)
    (ht : min (total k X) (total k Y) = T*min (total k f) (total k g))
    (hc : 0 ≤ c) (hS : min (total k X) (total k Y) ≤ T*S+c) :
    loss k X Y ≤ T*E k S + k*e + c := by
  rw [ht] at hS
  have h := transfer hk hf hg hT X Y (fun _ => e) hX hY
    (b := 0) (by rw [add_zero,ht]) hc hS
  simpa only [sum_const,card_range,nsmul_eq_mul,add_zero] using h

theorem divide_ordered (hT : 0 < T) (h : ∀ i < k, 0 ≤ f i)
    (ho : ∀ i j, i ≤ j → j < k → f j ≤ f i)
    (hs : Span k T f) : Ordered k (fun i => f i / T) := by
  refine ⟨fun i hi => div_nonneg (h i hi) hT.le,?_⟩
  intro i j ij hj
  refine ⟨div_le_div_of_nonneg_right (ho i j ij hj) hT.le,?_⟩
  rw [← sub_div]
  exact (div_le_one hT).mpr (hs i (ij.trans_lt hj) j hj)

theorem total_scaled (k : ℕ) (hT : 0 < T) (f : ℕ → ℝ) :
    T*total k (fun i => f i/T) = total k f := by
  unfold total
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ hT.ne'

theorem scaled (hk : 0 < k) (hT : 0 < T)
    (h₁ : ∀ i < k, 0 ≤ f i) (h₂ : ∀ i < k, 0 ≤ g i)
    (o₁ : ∀ i j, i ≤ j → j < k → f j ≤ f i)
    (o₂ : ∀ i j, i ≤ j → j < k → g j ≤ g i)
    (s₁ : Span k T f) (s₂ : Span k T g) :
    loss k f g ≤ T * E k (min (total k f) (total k g)/T) := by
  have a := divide_ordered hT h₁ o₁ s₁
  have b := divide_ordered hT h₂ o₂ s₂
  have hx : ∀ i < k, T*(f i/T)-0 ≤ f i := by
    intro i _
    rw [sub_zero,mul_div_cancel₀ _ hT.ne']
  have hy : ∀ i < k, T*(g i/T)-0 ≤ g i := by
    intro i _
    rw [sub_zero,mul_div_cancel₀ _ hT.ne']
  have v := roundoff hk a b hT.le f g hx hy
    (by rw [mul_min_of_nonneg _ _ hT.le,total_scaled k hT,total_scaled k hT])
    (le_refl 0) (S := min (total k f) (total k g)/T)
    (by rw [add_zero,mul_div_cancel₀ _ hT.ne'])
  simpa only [mul_zero,add_zero] using v

end Alignment
